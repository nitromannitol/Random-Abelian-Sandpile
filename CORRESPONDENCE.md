# Correspondence

## Open-boundary odometer

| Source | Lean export | Proven scope and conventions |
| --- | --- | --- |
| Proposition 3.1 (`prop:least_action`) | `RandomSandpile.least_action_openOdometer` | For a finite connected domain in dimension at least two, `openOdometer η A` is the greatest legal toppling and the least stabilizing toppling with zero boundary. It is the unique zero-boundary toppling with both properties. |
| Proposition 3.2 (`Abelian`) | `RandomSandpile.abelian_decomposition_openOdometer` | The first summand is `openOdometer η A`. The boundary summand is legal and stabilizing for the pile after applying that odometer, with boundary values `f`. |

## Cited results

| Source | Lean export | Proven scope and conventions |
| --- | --- | --- |
| Pegden and Smart, *Convergence of the Abelian sandpile*, Proposition 2.4, p. 6 | `RandomSandpile.peano_matrix_trace_ae` | Every dimension `d : ℕ`; on the open unit ball, almost every point has a symmetric Peano matrix whose trace equals the weak density. |
| Pegden and Smart, Proposition 2.5, p. 6, boundary-relative correction | `RandomSandpile.pegden_smart_prop25_boundary_relative` | Every positive dimension. The threshold is `u(x) > sup_{∂B₁} u`, replacing the printed `u(x) > 0`; continuity on the closed ball specifies boundary values. The legacy input `PegdenSmartProp25Stmt` retains its `d ≥ 2` restriction. |
| Fey, Levine and Peres, *Growth rates and explosions in sandpiles*, Theorem 1.1, p. 4 | `RandomSandpile.feyLevinePeres_radius_of_stabilization` | For every printed constant background height and positive error parameter, the terminal parallel odometer is stable and its positive support lies in the stated coordinate cube for all sufficiently large chip numbers. |
| Ishii, *On the equivalence of two notions of weak solutions, viscosity solutions and distribution solutions*, Theorem 1 | `RandomSandpile.neg_integral_mul_le_integral_mul_laplacian` | For the Laplacian in every positive dimension, a viscosity subsolution with continuous forcing on an open set satisfies the distributional inequality on every nonnegative smooth test function compactly supported in the set. |

The printed threshold in Proposition 2.5 fails for `u(x) = −1 − |x|²` and `s = −2d`:
the ball and boundary suprema are −1 and −2, while the positive set is empty.
