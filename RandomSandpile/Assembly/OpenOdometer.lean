module

public import RandomSandpile.Assembly.Main

@[expose] public section

/-!
# The open-boundary odometer

Propositions 3.1 (`prop:least_action`) and 3.2 (`Abelian`) of
`paper/random_piles-corrected.tex`, with the odometer named in both conclusions.
-/

open LatticeProb LatticeProb.Sandpile

namespace RandomSandpile

/-- The open-boundary odometer is the greatest legal and least stabilizing toppling
with zero boundary, and the unique toppling with both properties. -/
theorem least_action_openOdometer {d : ℕ} (hd : 2 ≤ d) {A : Set (Site d)}
    (hA : A.Finite) (hconn : ((lattice d).induce A).Connected) (η : Site d → ℤ) :
    IsGreatest {w | w ∈ locLegal η A ∧ ∀ y ∈ bdry A, w y = 0} (openOdometer η A) ∧
      IsLeast (stabilizingOpen η A) (openOdometer η A) ∧
      (openOdometer η A ∈ locLegal η A ∩ stabilizing η A ∧
        ∀ y ∈ bdry A, openOdometer η A y = 0) ∧
      ∀ v : Site d → ℤ, v ∈ locLegal η A ∩ stabilizing η A →
        (∀ y ∈ bdry A, v y = 0) → v = openOdometer η A := by
  obtain ⟨v, hgreatest, hleast, hmem, huniq⟩ := leastAction_final d hd A hA hconn η
  have hopen := isLeast_openOdometer_of_finite (by omega : 0 < d) η hA
  have hv : v = openOdometer η A := hleast.unique hopen
  subst v
  exact ⟨hgreatest, hleast, hmem, huniq⟩

/-- The Abelian decomposition separates the open-boundary odometer from the
topplings originating at the boundary. -/
theorem abelian_decomposition_openOdometer {d : ℕ} (hd : 2 ≤ d) {A : Set (Site d)}
    (hA : A.Finite) (hconn : ((lattice d).induce A).Connected) (η v f : Site d → ℤ)
    (hv : v ∈ locLegal η A ∩ stabilizing η A) (hboundary : ∀ y ∈ bdry A, v y = f y)
    (hf : ∀ y ∈ bdry A, 0 ≤ f y) :
    ∃ w : Site d → ℤ, v = openOdometer η A + w ∧
      (openOdometer η A ∈ locLegal η A ∩ stabilizing η A ∧
        ∀ y ∈ bdry A, openOdometer η A y = 0) ∧
      (w ∈ locLegal (fun x => η x + lap (openOdometer η A) x) A ∩
        stabilizing (fun x => η x + lap (openOdometer η A) x) A ∧
        ∀ y ∈ bdry A, w y = f y) := by
  obtain ⟨v₁, w, hsum, ⟨hv₁, hv₁zero⟩, hw⟩ :=
    abelianDecomposition_final d hd A hA hconn η v f hv hboundary hf
  obtain ⟨_, _, _, huniq⟩ := least_action_openOdometer hd hA hconn η
  have hv₁_eq : v₁ = openOdometer η A := huniq v₁ hv₁ hv₁zero
  subst v₁
  exact ⟨w, hsum, ⟨hv₁, hv₁zero⟩, hw⟩

end RandomSandpile
