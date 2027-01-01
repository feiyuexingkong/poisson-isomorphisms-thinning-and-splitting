module

public import SegmentOffsets

@[expose] public section

/-! # The records contain exactly the gaps between consecutive boundary points -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


variable {μ : Measure E} [IsProbabilityMeasure μ] {L R : Set E}

def admissible (L R : Set E) := {p : Piece E | p.2 ∈ good L R p.1}

lemma admissible_meas (l : MeasurableSet L) (r : MeasurableSet R) :
    MeasurableSet (admissible L R) :=
  MeasurableSpace.measurableSet_iInf.mpr fun n => good_meas l r n

omit [IsProbabilityMeasure μ] in
lemma admissible_ae (c : Colors μ L R) : ∀ᵐ p ∂law μ L R, p ∈ admissible L R := by
  rw [law,Measure.ae_sum_iff]
  intro n
  apply (ae_map_iff (p := fun p : Piece E => p ∈ admissible L R)
    (mk_meas n).aemeasurable (admissible_meas c.left c.right)).mpr
  exact ae_restrict_mem (good_meas c.left c.right n)

lemma records_admissible (c : Colors μ L R) :
    ∀ᵐ x ∂palm μ L R, ∀ i : ℤ, records L R x i ∈ admissible L R := by
  let := law_prob c
  rw [ae_all_iff]
  intro i
  have e := (measurePreserving_eval_infinitePi (fun _ : ℤ => law μ L R) i).comp
    (records_iid c)
  exact e.quasiMeasurePreserving.ae (admissible_ae c)

def edge (L R : Set E) (x : ℤ → E) (z : ℤ) := x (z-1) ∈ R ∧ x z ∈ L

variable {x : ℤ → E}

omit [MeasurableSpace E] in
lemma start_edge (h : ∀ i, records L R x i ∈ admissible L R) (i : ℤ) :
    edge L R x (offset (records L R x) i) := by
  let y := records L R x
  have a : (y i).2 0 ∈ L := (h i).1
  have b : (y (i-1)).2 (Fin.last ((y (i-1)).1+1)) ∈ R := (h (i-1)).2.1
  have q : offset y (i-1) + (↑(Fin.last ((y (i-1)).1+1)).val : ℤ) = offset y i - 1 := by
    have e := offset_step y (i-1)
    rw [sub_add_cancel] at e
    rw [Fin.val_last]
    omega
  change x (offset y i - 1) ∈ R ∧ x (offset y i) ∈ L
  rw [← q]
  refine ⟨?_,?_⟩
  · exact (pointwise L R x (i-1) (Fin.last _)) ▸ b
  have t := pointwise L R x i 0
  rw [Fin.val_zero,Int.natCast_zero,add_zero] at t
  exact t ▸ a

omit [MeasurableSpace E] in
lemma no_internal (h : ∀ i, records L R x i ∈ admissible L R)
    (i z : ℤ) (l : offset (records L R x) i < z)
    (u : z < offset (records L R x) (i+1)) : ¬edge L R x z := by
  rw [offset_step] at u
  let j : Fin ((records L R x i).1+1) :=
    ⟨(z-offset (records L R x) i-1).toNat,by omega⟩
  have e := pointwise L R x i j.castSucc
  have f := pointwise L R x i j.succ
  rw [show offset (records L R x) i + (j.castSucc.val:ℤ) = z-1 by
    simp only [Fin.val_castSucc,j];omega] at e
  rw [show offset (records L R x) i + (j.succ.val:ℤ) = z by
    simp only [Fin.val_succ,j];omega] at f
  intro hz
  apply (h i).2.2 j
  rw [e,f]
  exact hz

theorem exact_boundaries (c : Colors μ L R) :
    ∀ᵐ x ∂palm μ L R, ∀ z : ℤ, edge L R x z ↔ z ∈ range (offset (records L R x)) := by
  filter_upwards [records_admissible c] with x h
  intro z
  constructor
  · intro hz
    obtain ⟨i,l,u⟩ := cover (records L R x) z
    rcases l.eq_or_lt with e | e
    · exact ⟨i,e⟩
    exact False.elim (no_internal h i z e u hz)
  rintro ⟨i,rfl⟩
  exact start_edge h i

end RenewalSymmetry.Segment
