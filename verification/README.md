# Checking the claim

## Official verification

On 25 December 2026, Left to Solve recorded [`opg-friendly-partitions.R2.H2.R1.H1`](https://lefttosolve.com/p/opg-friendly-partitions.R2.H2.R1.H1) as proved by [@siddsg7](https://github.com/siddsg7). Compare the [official definition of `H1`](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-friendly-partitions.R2.H2.R1.lean#L21-L24) with the statement below. It quantifies over all sufficiently large finite simple 7-regular graphs.

The [degree-seven reduction](https://github.com/lefttosolve2/open-math-agents/pull/328472) proves the theorem from smaller claims. Left to Solve checked the submissions separately and closed the reduction when all the claims were proved. The last was [Falling 2](https://github.com/lefttosolve2/open-math-agents/pull/359174), which passed its [Lean check](https://github.com/lefttosolve2/open-math-agents/actions/runs/51726081824).

## Standalone proof

This repository builds the same theorem from 15 modules using Lean 4.33.1. The logs and source hashes here describe the local build. The official submissions use a different file layout.

Start at [Theorem.lean](../Theorem.lean). Its conclusion spells out the comparison between neighbors on the same side and neighbors on the opposite side. Because every degree is seven, these two counts add to seven, and the comparison is equivalent to having at least four neighbors on the same side.

1. [SevenRoot](../lean/SevenRoot.lean#L45-L63) defines the partition and the degree-seven target. The reduction names are long because they encode the path from the parent problem. The file includes just the needed definitions. The general conjecture is never assumed.
2. [Assembly](../lean/Assembly.lean#L1420-L1436) combines the cut obstruction with the uniform estimate. The resulting theorem is `PrefixEstimates.assembled`. The statement guard checks it against `OMA.R_opg_friendly_partitions_R2_H2_R1.H1`.
3. [LocalGraph](../lean/LocalGraph.lean), [Basis](../lean/Basis.lean), [Envelope](../lean/Envelope.lean) and [TransferLocal](../lean/TransferLocal.lean) supply the structural and analytic lemmas assembled there.
4. [SevenBase](../lean/SevenBase.lean), [SevenTables](../lean/SevenTables.lean) and [SevenData](../lean/SevenData.lean) prepare the finite estimates. The five SevenCheck modules feed [GuardFull](../lean/GuardFull.lean). Some values are proposed by `eval%`. The Lean proofs must still justify the checks on those values. The source uses no `native_decide`.

## What the files record

- [run.json](run.json) records module dependencies, timings, hashes and guard labels from the original local run. The list of separate site submission files has been omitted because this build compiles the combined source modules directly.
- [GuardFull.log](GuardFull.log) and [Assembly.log](Assembly.log) are the original output of the numerical and final checks. [Theorem.log](Theorem.log) comes from a separate check of the expanded statement against the compiled assembly.
- [certificate.log](certificate.log) records the independent arithmetic program for the paper. Its 42,993 comparisons refer to the paper's discretization.
- The rebuild script checks the historical source hashes before recompiling. For experimentation in a modified checkout, the digest comparison will intentionally fail. The expected output for the last declaration is shown below.

```text
'friendly_partitions_degree_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An axiom report only addresses the formal statement that was proved. Readers should also verify the meaning of the definition and the quantifiers in the expanded statement. The paper remains open for independent review.

## Build scheduling

`SevenCheck3` and `SevenCheck4` both depend on `SevenData`. When only one worker is free, [the verifier](../verify.py) now starts the longer check, `SevenCheck4`, first. Other workers can still start any ready module. The Lean sources, dependency checks, statement guards and axiom checks are unchanged.

### Four-worker benchmark

On December 19, 2026, three clean builds ran consecutively on the same Apple Silicon Mac. Each used Lean 4.33.1, the pinned prebuilt dependencies, four Lean processes with one worker each, and a fresh build directory. All three checked the 15 proof modules and `Theorem.lean` and passed all 12 statement guards. The final theorem reported the three axioms shown above.

| Run | Priority | Wait after SevenData for SevenCheck4 | Total |
|---|---|---:|---:|
| 1 | SevenCheck4 first, heavier background load | <0.01 s | 27m 41.2s |
| 2 | [Original order](https://github.com/siddsg7/friendly-partitions/blob/v1.0.0/verify.py) | 236.24 s | 23m 17.5s |
| 3 | SevenCheck4 first | <0.01 s | 18m 46.8s |

Runs 2 and 3 reached the end of `SevenData` within three seconds of each other. Run 3 finished 4m 30.7s earlier overall. Individual module times also varied with machine load. To estimate the contribution of scheduling alone, replay the four-worker queue using one run’s module durations for both orders. Start the first ready modules in the priority list until all workers are busy, then advance to the next completion and repeat. The estimated savings are 236.3 seconds using run 2 durations and 216.1 seconds using run 3 durations.

[Module timings](schedule.csv) list start and finish offsets from process launch. The verifier reports durations and totals to the nearest tenth of a second, excluding dependency setup. To repeat the measurement, follow the [build instructions](../README.md#rebuild-the-proof) on each revision with `--jobs 4`. The official Left to Solve checker evaluates separate files and uses its own scheduling.
