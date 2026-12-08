module

public import LatticeProb.Sandpile.FLP.LowStabilize
public import LatticeProb.Sandpile.FeyLevinePeresRadiusProved

@[expose] public section

/-!
# The radius of the stabilized centrally seeded sandpile

The radius in Fey, Levine and Peres, Theorem 1.1, bounds the positive support of the
terminal parallel odometer.
-/

namespace RandomSandpile

open LatticeProb LatticeProb.Sandpile MeasureTheory

/-- At heights in the range of Fey, Levine and Peres, Theorem 1.1, the centrally
seeded pile has a stable terminal configuration, and for all sufficiently large
chip numbers its toppled set lies in the cube of the stated radius. -/
theorem feyLevinePeres_radius_of_stabilization (d : ℕ) (h : ℤ)
    (hdh : (d : ℤ) ≤ h) (hh : h ≤ 2 * (d : ℤ) - 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let η : Site d → ℤ := fun x => h + (n : ℤ) * dirac 0 x
      ∃ T : ℕ, (∀ t ≥ T, podo η t = podo η T) ∧
        (∀ x, η x + lap (podo η T) x < 2 * (d : ℤ)) ∧
        {x | 0 < podo η T x} ⊆
          {x | ∀ i : Fin d, |(x i : ℝ)| ≤
            (((d : ℝ) + ε) / (2 * (d : ℝ) - 1 - (h : ℝ))) *
              (((n : ℝ) / (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) ^
                (1 / (d : ℝ)))} := by
  obtain ⟨n₀, hn₀⟩ := External.feyLevinePeresRadius_holds d h hdh hh ε hε
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨T, hT, hstable⟩ := FLP.stabilizable_of_le d (by omega) h hh n
  exact ⟨T, hT, hstable, fun x hx => hn₀ n hn ⟨T, hx⟩⟩

end RandomSandpile
