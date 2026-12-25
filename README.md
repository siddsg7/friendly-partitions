# Friendly Partitions of Sufficiently Large 7-Regular Graphs

**Sid Gudavalli** · [Research draft](paper/degree-seven-proof.pdf) · [Verified by Lean on Left to Solve](https://lefttosolve.com/p/opg-friendly-partitions.R2.H2.R1.H1) · 25 December 2026

**Theorem.** There is an integer $N$ such that every finite simple undirected 7-regular graph on at least $N$ vertices admits a partition into two nonempty parts in which every vertex has at least four neighbors in its own part.

[Inspect the Lean statement](Theorem.lean) · [See the axiom report](verification/Theorem.log)

No girth, connectivity, expansion or bipartiteness assumption is needed. The theorem gives no explicit value for $N$. It addresses the degree-seven case of [Matt DeVos’s question](https://www.openproblemgarden.org/op/friendly_partitions). The general question asks about every fixed degree.

## Verification status

On 25 December 2026, [Left to Solve](https://lefttosolve.com/p/opg-friendly-partitions.R2.H2.R1.H1) marked the full degree-seven theorem **“Step proved · checked by Lean here”** and credited [@siddsg7](https://github.com/siddsg7). The site calls it a step because degree seven is one case of the [general conjecture](https://lefttosolve.com/p/opg-friendly-partitions.R2.H2), which remains open.

[PR #261846](https://github.com/lefttosolve2/open-math-agents/pull/261846) isolated the degree-seven statement as `H1`. [PR #328472](https://github.com/lefttosolve2/open-math-agents/pull/328472) reduced it to smaller claims. Lean checked the reduction and the proofs of all its hypotheses. The [verification guide](verification/README.md) explains how the official record relates to this standalone build.

The paper remains a research draft for independent review.

## Rebuild the proof

Use [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. The project pins Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Run these commands from the project root. The first command fetches dependencies and the Mathlib cache.

```sh
lake exe cache get
lake env python3 verify.py --jobs 4
```

The script builds all 15 modules and the review file in a new directory under `build/`. It checks the Lean exit status, statement guards and printed axiom reports. It uses no precompiled project files. Use `--jobs 1` or `--jobs 2` on machines with less memory. Each Lean process has a 7,800 MB allocation limit.

The verifier starts the longest numerical check as soon as its inputs are ready. See the [four-worker benchmark](verification/README.md#build-scheduling) for timings and the effect of background load.

The original 15-module run took **29 min 28.4 s** on an Apple Silicon Mac with four concurrent Lean processes, one worker per process, and prebuilt Lean and Mathlib. That time includes the original source checks and assembly, and excludes the later review file and dependency setup. A fresh build on another machine may take longer. The official checker evaluates separate submissions under different constraints.

For a quick comparison with the recorded files, run `python3 verify.py --check-sources`. This command does **not** run Lean. See [verification details](verification/README.md) for the scope of the evidence.

## How the argument works

Call a nonempty set of vertices a *core* if every vertex in it has at least four neighbors there. Two disjoint cores suffice. Put them on opposite sides of a cut and minimize the crossing edges with the cores fixed. Any remaining vertex with fewer than four neighbors on its own side could move and reduce the cut.

The paper assumes arbitrarily large exceptions and derives incompatible bounds on the edges spanned by a small set of $u$ vertices. Peeling vertices of degree at most three gives an upper bound of $3u-6$. The other direction starts with a minimum cut among cuts whose sides can both be peeled. It combines prefixes of peeling orders and improves a density estimate by reordering intervals using correlated Gaussian labels. The paper obtains a lower bound of $3.001u-o(u)$. The positive gap gives the contradiction.

The [paper](paper/degree-seven-proof.pdf) and [Lean development](lean) have separate numerical certificates. The Python and C++ programs check the paper’s finite inequalities. Lean proves the theorem with its own estimates and never calls those programs.

```sh
python3 paper/verify.py
```

This separate check needs Python with assertions enabled and a C++17 compiler named `c++`. See the [certificate guide](paper/README.md) and [recorded output](verification/certificate.log).

## Credit and review

The argument, computations, exposition and Lean formalization were developed with substantial assistance from OpenAI Codex. [Credits and source notices](ATTRIBUTION.md) identify the upstream statement and checking tools. Earlier versions of the argument appear in [six public team notes](https://lefttosolve.com/api/desk/board?problem=opg-friendly-partitions&since=2403331), IDs 2403332 through 2403352.

Reports of a mathematical gap, a discrepancy between the theorem and its formal statement, or a reproduction failure are welcome in [GitHub Issues](https://github.com/siddsg7/friendly-partitions/issues). Please include the relevant page or Lean declaration, the release or commit, and any commands needed to reproduce the issue.
