module

public import RandomSandpile.Proofs.ViscosityWeakLaplace
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# Distributional Laplacian with continuous forcing

Local constant bounds for a viscosity subsolution yield estimates for the
pairing against nonnegative test functions.
-/

open MeasureTheory
open scoped ContDiff InnerProductSpace Laplacian Manifold

namespace RandomSandpile

variable {d : ℕ}

/-- A constant upper bound for the forcing on an open set yields a local
estimate with an arbitrary continuous lower approximation to that constant. -/
theorem neg_integral_mul_le_integral_mul_laplacian_of_local_bound
    (hd : 1 ≤ d) {V : Set (Rd d)} (hV : IsOpen V) {u f : Rd d → ℝ}
    (hu : ContinuousOn u V) (hf : ContinuousOn f V) {K ε : ℝ}
    (hupper : ∀ x ∈ V, f x ≤ K) (hlower : ∀ x ∈ V, K ≤ f x + ε)
    (hvisc : ∀ x ∈ V, ∀ φ : Rd d → ℝ, ContDiffAt ℝ 2 φ x →
      IsLocalMax (fun y => u y - φ y) x → -f x ≤ Δ φ x)
    {ψ : Rd d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hψV : tsupport ψ ⊆ V) (hψ0 : ∀ x, 0 ≤ ψ x) :
    -(∫ x, (f x + ε) * ψ x) ≤ ∫ x, u x * Δ ψ x := by
  have hconstant : -K * ∫ x, ψ x ≤ ∫ x, u x * Δ ψ x :=
    neg_mul_integral_le_integral_mul_laplacian hd hV hu
      (fun x hx φ hφ hmax => (neg_le_neg (hupper x hx)).trans (hvisc x hx φ hφ hmax))
      hψ hc hψV hψ0
  have hi : Integrable (fun x => (f x + ε) * ψ x) := by
    have hi' : IntegrableOn (fun x => (f x + ε) * ψ x) (tsupport ψ) :=
      (((hf.add continuousOn_const).mono hψV).mul hψ.continuous.continuousOn)
        |>.integrableOn_compact hc.isCompact
    apply (integrableOn_iff_integrable_of_support_subset ?_).1 hi'
    intro x hx
    by_contra hx'
    have hzero : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx'
    exact hx (by simp [hzero])
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hc
  have hle : K * ∫ x, ψ x ≤ ∫ x, (f x + ε) * ψ x := by
    rw [← integral_const_mul]
    apply integral_mono (hψi.const_mul K) hi
    intro x
    by_cases hx : x ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_right (hlower x (hψV hx)) (hψ0 x)
    · have hzero : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hzero]
  linarith


private theorem finite_oscillation_cover {d : ℕ} {U : Set (Rd d)} (hU : IsOpen U) {f ψ : Rd d → ℝ}
    (hf : ContinuousOn f U) (hc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (tsupport ψ), tsupport ψ ⊆
      ⋃ a ∈ s, U ∩ f ⁻¹' Set.Ioo (f a - ε) (f a + ε) := by
  classical
  let V : tsupport ψ → Set (Rd d) :=
    fun a => U ∩ f ⁻¹' Set.Ioo (f a - ε) (f a + ε)
  have hVo : ∀ a, IsOpen (V a) := fun a =>
    hf.isOpen_inter_preimage hU isOpen_Ioo
  have hcover : tsupport ψ ⊆ ⋃ a, V a := by
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨⟨x, hx⟩, hψU hx, ?_⟩
    change f x - ε < f x ∧ f x < f x + ε
    constructor <;> linarith
  exact hc.isCompact.elim_finite_subcover V hVo hcover


private theorem finite_oscillation_partition {d : ℕ} {U : Set (Rd d)} (hU : IsOpen U) {f ψ : Rd d → ℝ}
    (hf : ContinuousOn f U) (hc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (tsupport ψ),
      ∃ ρ : SmoothPartitionOfUnity s 𝓘(ℝ, Rd d) (Rd d) (tsupport ψ),
        ρ.IsSubordinate (fun a =>
          U ∩ f ⁻¹' Set.Ioo (f a.1.1 - ε) (f a.1.1 + ε)) := by
  classical
  obtain ⟨s, hs⟩ := finite_oscillation_cover hU hf hc hψU hε
  let V : s → Set (Rd d) := fun a =>
    U ∩ f ⁻¹' Set.Ioo (f a.1.1 - ε) (f a.1.1 + ε)
  have hVo : ∀ a, IsOpen (V a) := fun a =>
    hf.isOpen_inter_preimage hU isOpen_Ioo
  have hcover : tsupport ψ ⊆ ⋃ a, V a := by
    intro x hx
    obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hx⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Rd d)) (isClosed_tsupport ψ) V hVo hcover
  exact ⟨s, ρ, hρ⟩


private theorem partition_test_sum {d : ℕ} {ι : Type*} [Fintype ι] {ψ : Rd d → ℝ}
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, Rd d) (Rd d) (tsupport ψ)) :
    (∑ i, fun x => ψ x * ρ i x) = ψ := by
  classical
  funext x
  simp only [Finset.sum_apply]
  by_cases hx : x ∈ tsupport ψ
  · rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one hx, mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hx]


private theorem estimate_of_approximate_estimates {d : ℕ} {U : Set (Rd d)} {u f ψ : Rd d → ℝ}
    (hf : ContinuousOn f U) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hε : ∀ ε > 0, -(∫ x, (f x + ε) * ψ x) ≤ ∫ x, u x * Δ ψ x) :
    -(∫ x, f x * ψ x) ≤ ∫ x, u x * Δ ψ x := by
  have hI : Integrable (fun x => f x * ψ x) := by
    have hI' : IntegrableOn (fun x => f x * ψ x) (tsupport ψ) :=
      ((hf.mono hψU).mul hψ.continuous.continuousOn).integrableOn_compact hc.isCompact
    apply (integrableOn_iff_integrable_of_support_subset ?_).1 hI'
    intro x hx
    by_contra hx'
    have hzero : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx'
    exact hx (by simp [hzero])
  have hIψ : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hc
  have hψint : 0 ≤ ∫ x, ψ x := integral_nonneg hψ0
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε : ℝ := δ / ((∫ x, ψ x) + 1)
  have hden : 0 < (∫ x, ψ x) + 1 := by positivity
  have hεpos : 0 < ε := div_pos hδ hden
  have he := hε ε hεpos
  have heq : ε * ((∫ x, ψ x) + 1) = δ := div_mul_cancel₀ δ hden.ne'
  have hsplit : (fun x => (f x + ε) * ψ x) =
      (fun x => f x * ψ x + ε * ψ x) := by
    funext x
    ring
  rw [hsplit, integral_add hI (hIψ.const_mul ε), integral_const_mul] at he
  nlinarith


private theorem integrable_mul_test {d : ℕ} {U : Set (Rd d)} {g φ : Rd d → ℝ}
    (hg : ContinuousOn g U) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) : Integrable (fun x => g x * φ x) := by
  have hi : IntegrableOn (fun x => g x * φ x) (tsupport φ) :=
    ((hg.mono hφU).mul hφ.continuous.continuousOn).integrableOn_compact hc.isCompact
  apply (integrableOn_iff_integrable_of_support_subset ?_).1 hi
  intro x hx
  by_contra hx'
  have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hx'
  exact hx (by simp [hzero])

private theorem estimate_of_finite_sum {d : ℕ} {U : Set (Rd d)} {u f ψ : Rd d → ℝ}
    (hu : ContinuousOn u U) (hf : ContinuousOn f U)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    {ι : Type*} [Fintype ι] (q : ι → LatticeProb.PegdenSmart.smoothTestSpace U)
    (hsum : (∑ i, q i) = ⟨ψ, hψ, hc, hψU⟩) (ε : ℝ)
    (hbound : ∀ i, -(∫ x, (f x + ε) * (q i).1 x) ≤ ∫ x, u x * Δ (q i : Rd d → ℝ) x) :
    -(∫ x, (f x + ε) * ψ x) ≤ ∫ x, u x * Δ ψ x := by
  classical
  have hi : ∀ i, Integrable (fun x => (f x + ε) * (q i).1 x) := fun i =>
    integrable_mul_test (hf.add continuousOn_const) (q i).2.1 (q i).2.2.1 (q i).2.2.2
  have hleft : (∑ i, ∫ x, (f x + ε) * (q i).1 x) = ∫ x, (f x + ε) * ψ x := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
    congr 1
    funext x
    rw [← Finset.mul_sum]
    have he := congrArg (fun v : LatticeProb.PegdenSmart.smoothTestSpace U => v.1 x) hsum
    simpa only [Submodule.coe_sum, Finset.sum_apply] using
      congrArg (fun z : ℝ => (f x + ε) * z) he
  have hright : (∑ i, ∫ x, u x * Δ (q i : Rd d → ℝ) x) = ∫ x, u x * Δ ψ x := by
    change (∑ i, LatticeProb.PegdenSmart.smoothTestSpace.laplacianPairing (μ := volume) hu (q i)) =
      LatticeProb.PegdenSmart.smoothTestSpace.laplacianPairing (μ := volume) hu ⟨ψ, hψ, hc, hψU⟩
    rw [← map_sum, hsum]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbound i)
  simpa only [Finset.sum_neg_distrib, hleft, hright] using h


/-- A viscosity subsolution of `-Δu = f` is a distributional subsolution. -/
theorem neg_integral_mul_le_integral_mul_laplacian
    {d : ℕ} (hd : 1 ≤ d) {U : Set (Rd d)} (hU : IsOpen U) {u f : Rd d → ℝ}
    (hu : ContinuousOn u U) (hf : ContinuousOn f U)
    (hvisc : ∀ x ∈ U, ∀ φ : Rd d → ℝ, ContDiffAt ℝ 2 φ x →
      IsLocalMax (fun y => u y - φ y) x → -f x ≤ Δ φ x)
    {ψ : Rd d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (hψ0 : ∀ x, 0 ≤ ψ x) :
    -(∫ x, f x * ψ x) ≤ ∫ x, u x * Δ ψ x := by
  classical
  apply estimate_of_approximate_estimates hf hψ hc hψU hψ0
  intro ε hε
  obtain ⟨s, ρ, hρ⟩ := finite_oscillation_partition hU hf hc hψU (half_pos hε)
  let V : s → Set (Rd d) := fun a =>
    U ∩ f ⁻¹' Set.Ioo (f a.1.1 - ε / 2) (f a.1.1 + ε / 2)
  have hVo : ∀ a, IsOpen (V a) := fun a =>
    hf.isOpen_inter_preimage hU isOpen_Ioo
  have hρsmooth (i : s) : ContDiff ℝ ∞ (ρ i) := (ρ i).contMDiff.contDiff
  let q : s → LatticeProb.PegdenSmart.smoothTestSpace U := fun i =>
    ⟨fun x => ψ x * ρ i x, hψ.mul (hρsmooth i), hc.mul_right,
      tsupport_mul_subset_left.trans hψU⟩
  have hsum : (∑ i, q i) = ⟨ψ, hψ, hc, hψU⟩ := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum] using partition_test_sum ρ
  apply estimate_of_finite_sum hu hf hψ hc hψU q hsum ε
  intro i
  have hqV : tsupport (q i : Rd d → ℝ) ⊆ V i :=
    tsupport_mul_subset_right.trans (hρ i)
  have hupper : ∀ x ∈ V i, f x ≤ f i.1.1 + ε / 2 := by
    intro x hx
    exact hx.2.2.le
  have hlower : ∀ x ∈ V i, f i.1.1 + ε / 2 ≤ f x + ε := by
    intro x hx
    have := hx.2.1
    linarith
  apply neg_integral_mul_le_integral_mul_laplacian_of_local_bound hd (hVo i)
    (hu.mono Set.inter_subset_left) (hf.mono Set.inter_subset_left) hupper hlower
    (fun x hx φ hφ hmax => hvisc x hx.1 φ hφ hmax)
    (hψ.mul (hρsmooth i)) hc.mul_right hqV
  intro x
  exact mul_nonneg (hψ0 x) (ρ.nonneg i x)

end RandomSandpile
