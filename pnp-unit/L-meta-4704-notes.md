# L-meta-4704 proof investigation

Status: **open, no proof submitted**. The main theorem contains `sorry`. The incidence-counting helper in `L_meta_4704.lean`, adapted from the existing reduction, was checked by Lean in Actions run 46130686905. The observations below are a plan, not a completed proof.

Let `q = x1`, `N = x2`, `S = x3`, and `C = x4`. The goal is `N * q ≤ 100 * C.size`. Each of the N lines has q+1 points, so the incidence set has `N * (q+1)` elements.

## Existing checked reduction

Upstream `lean/PEqualNP/Outside/R_meta_4704_1.lean` proves the target conditional on three uniform estimates. Partition incidences by whether each of two `ReadK.lineSingle` tests is true:

1. Line-side test true: at most `38 * C.size`.
2. Point-side test true: at most `38 * C.size`.
3. Both tests false: at most `24 * C.size`.

The union bound gives at most `100 * C.size`, enough for the goal. The reduction assumes all three estimates universally, not just for this particular circuit. It does not itself prove the original unconditional statement.

## Potential supporting results

- Upstream `Outside/L_meta_7019.lean` proves a 38-times-size bound for the line-side test.
- Upstream `Outside/L_meta_7021.lean` proves the corresponding 38-times-size bound for the point-side test.
- Their statements use a relation `I : Fin N → Fin N → Prop` and `circuitFun` on Boolean functions, rather than the target's `S : Fin N → Finset (Fin N)` and `C.eval` on `incidenceInput`. Applying them would require proving equivalence of these representations, their cardinalities, and the respective soundness conditions. Their assumption `100 < q` follows from `200 ≤ q`.
- `Outside/L_meta_3696.lean` gives a 24-times-size bound for a related accepted-incidence set only under the extra condition `C.size ≤ 4512`. This does not establish the general third estimate. Other potentially relevant files include `L_meta_3694.lean` and `L_meta_7203.lean`; additional assumptions must be checked rather than silently assumed.

The desk offered only `Mathlib` and `PEqualNP.Defs` as imports. Before relying on other `Outside` modules, verify the project's current submission rules; it may be necessary to adapt their proof code rather than import them.

## Unresolved work

Establish the representation bridges and, crucially, the general both-tests-false bound (or find a different route). None has been formalized or verified in this investigation. The desk describes this task as 4–8 hours despite its warmup classification.
