# Correspondence for cited results

| Source | Lean export | Proven scope and conventions |
| --- | --- | --- |
| Pegden and Smart, *Convergence of the Abelian sandpile*, Proposition 2.4, p. 6 | `RandomSandpile.peano_matrix_trace_ae` | Every dimension `d : ℕ`; on the open unit ball, almost every point has a symmetric Peano matrix whose trace equals the weak density. |
| Pegden and Smart, Proposition 2.5, p. 6, boundary-relative correction | `RandomSandpile.pegden_smart_prop25_boundary_relative` | Every positive dimension. The threshold is `u(x) > sup_{∂B₁} u`, replacing the printed `u(x) > 0`; continuity on the closed ball specifies boundary values. The legacy input `PegdenSmartProp25Stmt` retains its `d ≥ 2` restriction. |

The printed threshold in Proposition 2.5 fails for `u(x) = −1 − |x|²` and `s = −2d`:
the ball and boundary suprema are −1 and −2, while the positive set is empty.
