module

public import RandomSandpile.Proofs.PegdenSmartProp24

@[expose] public section

/-! # Boundary-relative Pegden–Smart Proposition 2.5

The positive-measure conclusion follows from the dimension-general Peano differentiability theorem
and the boundary-relative contact estimate.
-/

open MeasureTheory Filter Topology Asymptotics
open scoped InnerProductSpace Laplacian

namespace RandomSandpile

/-- In every positive dimension, a weak Poisson solution whose supremum on the unit ball exceeds
its boundary supremum has a positive-measure set of points above the boundary supremum with a
negative definite second-order Peano coefficient. Boundary values are taken continuously on the
closed ball. -/
theorem pegden_smart_prop25_boundary_relative (d : ℕ) (hd : 0 < d) (s u : Rd d → ℝ)
    (hs : MemLp s ⊤ (volume.restrict (Metric.ball (0 : Rd d) 1)))
    (hu : ContinuousOn u (Metric.closedBall 0 1))
    (hweak : IsWeakSolutionLaplace (Metric.ball 0 1) u s)
    (hlt : sSup (u '' Metric.sphere 0 1) < sSup (u '' Metric.ball 0 1)) :
    0 < volume {x : Rd d | x ∈ Metric.ball 0 1 ∧ sSup (u '' Metric.sphere 0 1) < u x ∧
      ∃ (p : Rd d) (X : Matrix (Fin d) (Fin d) ℝ),
        X.IsSymm ∧ HasSecondOrderTaylorAt u x p X ∧ (-X).PosDef} := by
  cases d with
  | zero => omega
  | succ d =>
    have hP := LatticeProb.PegdenSmart.pegdenSmartProp24Peano
      HessianAdapter.hessianLpStmt_proved (Rd (d + 1)) volume
    have key := LatticeProb.PegdenSmart.pegdenSmart_prop25_of_peano
      (volume : Measure (Rd (d + 1))) hP s u hs hu
      ((isWeakSolutionLaplace_iff _ u s).1 hweak) hlt
    refine lt_of_lt_of_le key (measure_mono ?_)
    rintro x ⟨hxb, hxs, p, B, hB, hexp, hneg⟩
    obtain ⟨X, hX, hq⟩ := exists_matrix_of_isSelfAdjoint B hB
    refine ⟨hxb, hxs, p, X, hX, ?_, neg_posDef_of_qM_neg hX fun v hv => ?_⟩
    · unfold HasSecondOrderTaylorAt
      simp_rw [hq]
      exact hexp
    · rw [hq]
      linarith [hneg v hv]

end RandomSandpile
