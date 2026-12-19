#!/usr/bin/env python3
"""Rebuild the degree-seven proof from Lean source in an empty directory."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
STATEMENT = "friendly_partitions_degree_seven"
AXIOMS = "[propext, Classical.choice, Quot.sound]"
LABELS = {
    "GuardFull": ["OMA.solution"],
    "Assembly": ["PrefixEstimates." + name for name in
                 "high light assembled peak negative scalar support envelope region".split()]
                + ["OMA.solution", "TransferProof.graphTransfer"],
    "Theorem": [STATEMENT],
}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sources():
    """Check provenance. Lean itself, not the recorded log, establishes the proof."""
    prior = json.loads((ROOT / "verification/run.json").read_text())["modules"]
    files = {p.stem: p for p in (ROOT / "lean").glob("*.lean")}
    require(set(files) == set(prior) and len(files) == 15, "Unexpected proof source list")
    for name, path in files.items():
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        require(digest == prior[name]["sha256"], f"Source differs from recorded run: {name}")
    files["Theorem"] = ROOT / "Theorem.lean"
    deps = {}
    for name, path in files.items():
        text = path.read_text(encoding="utf-8")
        imports = re.findall(r"^import (\S+)", text, re.MULTILINE)
        deps[name] = {n for n in imports if not n.startswith("Mathlib.")}
        require(deps[name] <= files.keys(), f"Unexpected dependency in {name}")
        if name in prior:
            require(deps[name] == set(prior[name]["dependencies"]), f"Imports differ in {name}")
        require(not re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom)\b", text),
                f"Unexpected declaration or tactic in {name}")
    return files, deps


def check_output(module, output):
    require(not re.search(r"error:|sorryAx|declaration uses", output), f"Diagnostic in {module}")
    expected = LABELS.get(module, [])
    guards = 0 if module == "Theorem" else len(expected)
    require(output.count("OMA guard: ok") == guards, f"Unexpected guard count in {module}")
    for thm in expected:
        require(f"'{thm}' depends on axioms: {AXIOMS}" in " ".join(output.split()),
                f"Missing or unexpected axiom report for {thm}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, help="simultaneous Lean processes")
    parser.add_argument("--check-sources", action="store_true",
                        help="compare files and historical logs only, without running Lean")
    args = parser.parse_args()
    require(args.jobs >= 1, "Use a positive number of jobs")
    files, deps = sources()
    if args.check_sources:
        for name in LABELS:
            check_output(name, (ROOT / "verification" / (name + ".log")).read_text())
        print("Source and recorded-log checks passed. Lean was not run.")
        return
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require("version 4.33.1," in version, f"Expected Lean 4.33.1, found {version}")
    print(version, flush=True)
    started = time.monotonic()
    parent = ROOT / "build"
    parent.mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="replay-", dir=parent))
    print(f"Build directory: {work}", flush=True)
    for path in files.values():
        shutil.copyfile(path, work / path.name)
    search = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work)] + search))

    def compile_one(name):
        t = time.monotonic()
        log = work / (name + ".log")
        cmd = ["lean", "-j1", "-M7800", "-s131072", "-DautoImplicit=false",
               "-DrelaxedAutoImplicit=false", "-o", name + ".olean", name + ".lean"]
        print(f"Checking {name}", flush=True)
        with log.open("wb") as output:
            result = subprocess.run(cmd, cwd=work, env=env, stdout=output, stderr=subprocess.STDOUT)
        require(result.returncode == 0, f"{name} failed. See {log}")
        check_output(name, log.read_text(encoding="utf-8"))
        print(f"Passed {name} in {time.monotonic()-t:.1f} s", flush=True)

    # Start the longest numerical check as soon as SevenData is ready.
    # Earlier checks can still use idle workers while waiting for SevenData.
    todo = ["SevenRoot", "SevenBase", "SevenTables", "SevenData", "SevenCheck4",
            "SevenCheck0", "SevenCheck1", "SevenCheck2", "SevenCheck3", "GuardFull",
            "TransferLocal", "Basis", "LocalGraph", "Envelope", "Assembly", "Theorem"]
    require(set(todo) == files.keys(), "Unexpected module list")
    finished, running = set(), {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while todo or running:
            for name in todo.copy():
                if len(running) >= args.jobs:
                    break
                if deps[name] <= finished:
                    running[pool.submit(compile_one, name)] = name
                    todo.remove(name)
            require(running, "Dependency cycle")
            for task in wait(running, return_when=FIRST_COMPLETED)[0]:
                task.result()
                finished.add(running.pop(task))
    require(finished == files.keys(), "Incomplete proof")
    print((work / "Theorem.log").read_text().strip())
    print(f"Verified all {len(finished)} modules in {time.monotonic()-started:.1f} s")


if __name__ == "__main__":
    main()
