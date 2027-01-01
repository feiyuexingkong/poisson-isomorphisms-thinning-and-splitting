module

public import DeletedUniform

@[expose] public section

/-!
# Testing a prefix of the ordered survivors
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

namespace Source

variable {F} {m : ℕ} (R : F.Source m)

variable [MeasurableEq S]

def keepN (i : Fin (m+1)) (x : Fin (m+1) → S) :=
  sample (take (Nat.le_of_lt_succ i.isLt) (R.Y x))

lemma keepN_meas (i : Fin (m+1)) : Measurable (R.keepN i) :=
  measurable_sample.comp ((mp_take F.law (Nat.le_of_lt_succ i.isLt)).measurable.comp R.Y_meas)

lemma joint_interval {a b : ℝ} (l : 0 ≤ a) (r : a ≤ b) (h : b ≤ 1)
    {A : Set (Fin m → S)} (p : MeasurableSet A) :
    (iid F.law (m+1)).real {x | R.V x ∈ Ioc a b ∧ R.Y x ∈ A} =
      (b - a) * (iid F.law m).real A := by
  let D (t) := {x | R.V x ∈ Ioc 0 t ∧ R.Y x ∈ A}
  have q : D a ⊆ D b := fun _ h => ⟨⟨h.1.1,h.1.2.trans r⟩,h.2⟩
  have s : MeasurableSet (D a) :=
    (measurableSet_Ioc.preimage R.V_meas).inter (p.preimage R.Y_meas)
  have e : {x | R.V x ∈ Ioc a b ∧ R.Y x ∈ A} = D b \ D a := by
    ext x
    simp only [D,mem_ofPred_eq,Set.mem_sdiff,mem_Ioc]
    grind
  rw [e,measureReal_sdiff q s]
  unfold D
  rw [R.joint p (l.trans r) h,R.joint p l (r.trans h),sub_mul]

lemma keepN_law (i : Fin (m+1)) {a b : ℝ} (l : 0 ≤ a) (r : a ≤ b) (h : b ≤ 1)
    {B : Set (Cloud S)} (p : MeasurableSet B) :
    (iid F.law (m+1)).real ({x | R.V x ∈ Ioc a b} ∩ R.keepN i ⁻¹' B) =
      (b - a) * pointProb F.law i B := by
  have u := mp_take F.law (Nat.le_of_lt_succ i.isLt)
  have s := p.preimage (measurable_sample (n := i.val))
  have v := R.joint_interval l r h (s.preimage u.measurable)
  rw [u.measureReal_preimage s.nullMeasurableSet] at v
  exact v

end Source

end Family
end Tori
end EquivariantThinning
