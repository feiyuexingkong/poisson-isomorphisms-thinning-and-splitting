module

public import StarInteger

@[expose] public section

/-!
# One bit per leaf and a verifier using integer addition and comparison
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
open TV Counts

namespace IntegerStar
open scoped StarData

variable {K : Type*} [Fintype K] (D : IntegerStar K)

def checks (x : ℕ) : Bool := decide (2*x + D.a ≤ D.den ∧ x + 2*D.a ≤ D.den)

def verify (mask : K → Bool) : Bool :=
  D.checks (∑ i, if mask i then D.b i else 0) &&
    D.checks (∑ i, if mask i then 0 else D.b i)

lemma checks_spec (x : ℕ) : D.checks x = true ↔ D.checkSide x := by
  simp [checks,checkSide]

lemma verify_spec (mask : K → Bool) :
    D.verify mask = true ↔
      let U := Finset.univ.filter (fun i => mask i = true)
      (∑ i ∈ U, D.data.b i) ≤ D.data.L ∧ (∑ i ∈ Uᶜ, D.data.b i) ≤ D.data.L := by
  let U := Finset.univ.filter (fun i => mask i = true)
  have e : Uᶜ = Finset.univ.filter (fun i => ¬ mask i = true) := by
    ext i
    simp [U]
  change D.verify mask = true ↔
    (∑ i ∈ U, D.data.b i) ≤ D.data.L ∧ (∑ i ∈ Uᶜ, D.data.b i) ≤ D.data.L
  rw [D.side_iff,D.side_iff,e,verify,Bool.and_eq_true,D.checks_spec,D.checks_spec]
  simp only [U,Finset.sum_filter,ite_not]

lemma certificate : D.data.Splits ↔ ∃ mask, D.verify mask = true := by
  constructor
  · rintro ⟨U,p⟩
    let m : K → Bool := fun i => decide (i ∈ U)
    have e : Finset.univ.filter (fun i => m i = true) = U := by ext; simp [m]
    refine ⟨m,(D.verify_spec m).mpr ?_⟩
    dsimp only
    rwa [e]
  · rintro ⟨m,p⟩
    exact ⟨_,(D.verify_spec m).mp p⟩

theorem verifier [Nonempty K] (c : D.den ≤ 3*D.c) :
    Universal D.data.model.law D.data.model.G ↔ ∃ mask, D.verify mask = true :=
  (D.data.universal_iff (D.large_iff.mpr c)).trans D.certificate

lemma side_bound (mask : K → Bool) :
    (∑ i, if mask i then D.b i else 0) ≤ D.den ∧
    (∑ i, if mask i then 0 else D.b i) ≤ D.den := by
  have h : (∑ i, D.b i) ≤ D.den := by unfold den; omega
  constructor <;> refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) h <;>
    split <;> simp

end IntegerStar
end Tori
end EquivariantThinning
