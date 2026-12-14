# Checking the claim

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

An axiom report only addresses the formal statement that was proved. Readers should also verify the meaning of the definition and the quantifiers in the expanded statement. No official verdict or independent peer review is claimed.
