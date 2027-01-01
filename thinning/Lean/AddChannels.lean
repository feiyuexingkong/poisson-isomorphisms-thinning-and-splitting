module

public import ChannelMass

@[expose] public section

/-!
# Combining equivariant thinnings supported on disjoint invariant events
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

open Pair
variable {a : ℝ} {A R : Set (Cloud (X p))} {f g : Set (Cloud (X p)) → ℝ}

def Provides (a : ℝ) (A : Set (Cloud (X p))) (f : Set (Cloud (X p)) → ℝ) : Prop :=
  ∃ T, Thinning (D.group p) T ∧ (∀ C ∉ A, T C = ∅) ∧
    ∀ B, MeasurableSet B → ∅ ∉ B → (D.input p a).real (T ⁻¹' B) = f B

lemma switch_valid (u : D.Invariant A) {F G : Cloud (X p) → Cloud (X p)}
    (r : Thinning (D.group p) F) (s : Thinning (D.group p) G) :
    Thinning (D.group p) (A.piecewise F G) := by
  refine ⟨Measurable.piecewise u.meas r.meas s.meas,?_,?_⟩
  · intro C
    by_cases h : C ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
      exact r.sub _
    rw [Set.piecewise_eq_of_notMem _ _ _ h]
    exact s.sub _
  intro k v C
  by_cases h : C ∈ A
  · simpa only [Set.piecewise,u.stable k v,h,ite_true] using r.equiv k v C
  simpa only [Set.piecewise,u.stable k v,h,ite_false] using s.equiv k v C

lemma restricted (u : D.Invariant A) {F : Cloud (X p) → Cloud (X p)}
    (r : Thinning (D.group p) F) (a : ℝ) :
    D.Provides a A (fun B => (D.input p a).real (A ∩ F ⁻¹' B)) := by
  refine ⟨_,D.switch_valid u r Thinning.erase,fun _ h => by simp [Set.piecewise,h],?_⟩
  intro B _ no
  congr 1
  ext C
  by_cases h : C ∈ A <;> simp [Set.piecewise,h,no]

lemma Provides.enable {D : Density} (u : D.Provides a A f) (t : Bool) :
    D.Provides a A (fun B => if t then f B else 0) := by
  cases t
  · exact ⟨_,Thinning.erase,fun _ _ => rfl,fun _ _ no => by simp [no]⟩
  exact u

lemma Provides.add {D : Density} (u : D.Provides a A f) (v : D.Provides a R g)
    (h : 0 ≤ a) (i : D.Invariant A) (d : Disjoint A R) :
    D.Provides a (A ∪ R) (fun B => f B + g B) := by
  obtain ⟨F,r,x,m⟩ := u
  obtain ⟨G,s,y,n⟩ := v
  refine ⟨_,D.switch_valid i r s,?_,?_⟩
  · intro C c
    simp [Set.piecewise,show C ∉ A from fun z => c (Or.inl z),y C (fun z => c (Or.inr z))]
  intro B b no
  have t (C) (z : C ∈ A) : G C = ∅ := y C (disjoint_left.mp d z)
  have e : A.piecewise F G ⁻¹' B = F ⁻¹' B ∪ G ⁻¹' B := by
    ext C
    by_cases z : C ∈ A
    · simp [Set.piecewise,z,t C z,no]
    simp [Set.piecewise,z,x C z,no]
  have l : Disjoint (F ⁻¹' B) (G ⁻¹' B) := by
    refine disjoint_left.mpr fun C l j => ?_
    by_cases z : C ∈ A
    · exact no ((t C z) ▸ (show G C ∈ B from j))
    exact no ((x C z) ▸ (show F C ∈ B from l))
  have _ := D.prob p h
  rw [e,measureReal_union l (b.preimage s.meas),m B b no,n B b no]

end Density
end EquivariantThinning.Tori.Late.Cycle
