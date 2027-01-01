module

public import SegmentReflect

@[expose] public section

/-! # Measurable reconstruction of every original gap from the records -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*}


def which (y : ℤ → Piece E) (z : ℤ) := (cover y z).choose

lemma which_spec (y : ℤ → Piece E) (z : ℤ) :
    offset y (which y z) ≤ z ∧ z < offset y (which y z+1) := (cover y z).choose_spec

lemma which_iff (y : ℤ → Piece E) (z i : ℤ) :
    which y z = i ↔ offset y i ≤ z ∧ z < offset y (i+1) := by
  obtain ⟨a,b⟩ := which_spec y z
  refine ⟨fun h => h ▸ And.intro a b,?_⟩
  rintro ⟨l,r⟩
  have q := (offset_mono y).lt_iff_lt.mp (a.trans_lt r)
  have t := (offset_mono y).lt_iff_lt.mp (l.trans_lt b)
  omega

def get (n : ℕ) (p : Piece E) :=
  p.2 (if h : n < p.1+2 then ⟨n,h⟩ else 0)

lemma get_val (p : Piece E) (i : Fin (p.1+2)) : get i.val p = p.2 i := by
  rw [get,dite_eq_left i.isLt]

def stitch (y : ℤ → Piece E) (z : ℤ) : E :=
  let i := which y z
  get (z-offset y i).toNat (y i)

lemma stitch_point (y : ℤ → Piece E) (i : ℤ) (j : Fin ((y i).1+2)) :
    stitch y (offset y i + (j.val:ℤ)) = (y i).2 j := by
  have e : which y (offset y i + (j.val:ℤ)) = i := by
    rw [which_iff,offset_step]
    omega
  simp only [stitch,e,add_sub_cancel_left,Int.toNat_natCast,get_val]

theorem stitch_records (L R : Set E) (x : ℤ → E) : stitch (records L R x) = x := by
  let y := records L R x
  funext z
  let i := which y z
  have a : offset y i ≤ z ∧ z < offset y (i+1) := which_spec y z
  rw [offset_step] at a
  let j : Fin ((y i).1+2) := ⟨(z - offset y i).toNat, by omega⟩
  have eq : offset y i + (j.val:ℤ) = z := by simp only [j];omega
  rw [← eq,stitch_point]
  exact pointwise L R x i j

variable [MeasurableSpace E]

lemma get_meas (n : ℕ) : Measurable (get (E := E) n) := by
  apply sigma_meas
  intro k
  exact measurable_pi_apply ((if h : n < k+2 then ⟨n,h⟩ else 0) : Fin (k+2))

lemma size_meas : Measurable (fun p : Piece E => p.1) :=
  sigma_meas fun _ => measurable_const

lemma accumulated_meas (n : ℕ) : Measurable (accumulated (E := E) · n) := by
  induction n with
  | zero =>
    simp only [accumulated,Finset.range_zero,Finset.sum_empty]
    exact measurable_const
  | succ n h =>
    simp only [acc_step]
    exact h.add ((size_meas.comp (measurable_pi_apply n)).add measurable_const)

lemma offset_meas (i : ℤ) : Measurable (offset (E := E) · i) := by
  cases i with
  | ofNat n =>
    exact (measurable_of_countable (fun n : ℕ => (n:ℤ))).comp
      ((accumulated_meas n).comp halves_meas.snd)
  | negSucc n =>
    exact (measurable_of_countable (fun n : ℕ => -(n:ℤ))).comp
      ((accumulated_meas (n+1)).comp halves_meas.fst)

lemma which_meas (z : ℤ) : Measurable (which (E := E) · z) := by
  apply measurable_to_countable'
  intro i
  have e : (which (E := E) · z) ⁻¹' {i} =
      (fun y => offset y i) ⁻¹' Iic z ∩ (fun y => offset y (i+1)) ⁻¹' Ioi z :=
    Set.ext fun y => which_iff y z i
  rw [e]
  exact ((offset_meas _) (Set.to_countable _).measurableSet).inter
    ((offset_meas _) (Set.to_countable _).measurableSet)

theorem stitch_meas : Measurable (stitch (E := E)) := by
  apply measurable_pi_iff.mpr
  intro z
  have off : Measurable (fun p : (ℤ → Piece E) × ℤ => offset p.1 p.2) :=
    measurable_from_prod_countable_left fun i => offset_meas i
  have ent : Measurable (fun p : (ℤ → Piece E) × ℤ => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have arg := measurable_id.prodMk (which_meas (E := E) z)
  have pos := (measurable_of_countable (fun t : ℤ => (z-t).toNat)).comp (off.comp arg)
  have gi : Measurable (fun p : ℕ × Piece E => get p.1 p.2) :=
    measurable_from_prod_countable_right get_meas
  exact gi.comp (pos.prodMk (ent.comp arg))

end RenewalSymmetry.Segment
