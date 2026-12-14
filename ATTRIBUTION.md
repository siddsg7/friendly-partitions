# Credits and source notices

Sid Gudavalli ([@siddsg7](https://github.com/siddsg7)) developed this project with substantial assistance from OpenAI Codex in mathematical research, programming, writing and formalization.

The mathematical problem is [Friendly partitions](https://www.openproblemgarden.org/op/friendly_partitions), posed on the Open Problem Garden by Matt DeVos. Related work includes [Ban and Linial](https://arxiv.org/abs/1307.5246) and [Lin and Zeng](https://arxiv.org/abs/2610.19014).

## Left to Solve

The following material is adapted from [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents).

- [The catalog definition](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/opg-friendly-partitions.lean) is credited to @LAPRAI. In `lean/SevenRoot.lean` the imports are narrowed and the friendly-partition predicate is retained. The all-degrees placeholder is omitted.
- [The earlier R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-friendly-partitions.R2.lean) is credited to @bigdegenenergy. The degree-seven target comes from [the further reduction](https://github.com/lefttosolve2/open-math-agents/pull/261846) by @siddsg7. The target is included directly in `lean/SevenRoot.lean`.
- [The statement guard](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/oma_guard.lean) is incorporated in `lean/GuardFull.lean` with its initial import supplied by the module environment. The original guard has SHA-256 `026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f`.

The upstream [Apache License 2.0](third_party/left-to-solve/LICENSE) and [NOTICE](third_party/left-to-solve/NOTICE) are included for that material. The upstream notice describes the upstream repository. This release grants no additional license for the original manuscript or other original materials.
