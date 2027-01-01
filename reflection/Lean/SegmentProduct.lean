module

public import SegmentMass

@[expose] public section

/-! # First segment and fresh residual sequence -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


variable {μ : Measure E} [IsProbabilityMeasure μ] {L R : Set E}

lemma partition (c : Colors μ L R) {U : Set (ℕ → E)} (hu : MeasurableSet U) :
    iid ℕ μ (U ∩ start L) = ∑' n, iid ℕ μ (U ∩ event L R n) := by
  have h : ⋃ n, U ∩ event L R n = (U ∩ start L) \ missed L R := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_inter_iff,event_iff c.disjoint,Set.mem_sdiff]
    exact ⟨fun ⟨_,a,b,e,_⟩ => ⟨⟨a,b⟩,e⟩,fun ⟨⟨a,b⟩,e⟩ => ⟨_,a,b,e,rfl⟩⟩
  rw [← measure_sdiff_null (missed_null c),← h]
  apply measure_iUnion
  · intro i j neq
    apply Set.disjoint_left.mpr
    intro x a b
    have e := ((event_iff c.disjoint).mp a.2).2.2
    exact neq (e.symm.trans ((event_iff c.disjoint).mp b.2).2.2)
  exact fun _ => hu.inter (event_meas c.left c.right _)

omit [IsProbabilityMeasure μ] in
lemma cell (c : Colors μ L R) (A : Set (Piece E)) (B : Set (ℕ → E)) (n : ℕ) :
    ((fun x => (take L R x, remain L R x)) ⁻¹' (A ×ˢ B)) ∩ event L R n =
    (front (n+2) ⁻¹' ((fun y => (⟨n,y⟩ : Piece E)) ⁻¹' A ∩ good L R n)) ∩
    (drop (n+2) ⁻¹' (B ∩ start L)) := by
  ext x
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    have j := ((event_iff c.disjoint).mp e).2.2
    change (⟨cut L R x,front (cut L R x+2) x⟩ : Piece E) ∈ A at a
    change drop (cut L R x+2) x ∈ B at b
    rw [j] at a b
    exact ⟨⟨a,e.1⟩,b,e.2⟩
  rintro ⟨⟨a,e⟩,b,d⟩
  have f : x ∈ event L R n := ⟨e,d⟩
  have j := ((event_iff c.disjoint).mp f).2.2
  refine ⟨⟨?_,?_⟩,f⟩
  · change (⟨cut L R x,front (cut L R x+2) x⟩ : Piece E) ∈ A
    rw [j];exact a
  change drop (cut L R x+2) x ∈ B
  rw [j];exact b

theorem first_rectangle (c : Colors μ L R) {A : Set (Piece E)} {B : Set (ℕ → E)}
    (a : MeasurableSet A) (b : MeasurableSet B) :
    conditioned μ L ((fun x => (take L R x, remain L R x)) ⁻¹' (A ×ˢ B)) =
      law μ L R A * conditioned μ L B := by
  have q := (take_meas c.left c.right).prodMk (remain_meas c.left c.right)
  rw [conditioned_apply c.left,partition c (q (a.prod b)),conditioned_apply c.left,law,
    Measure.sum_apply _ a,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [cell c A B n,product μ (n+2) ((mk_meas n a).inter (good_meas c.left c.right _))
    (b.inter (start_meas c.left)),Measure.map_apply (mk_meas n) a,
    Measure.restrict_apply (mk_meas n a)]
  ac_rfl

theorem law_prob (c : Colors μ L R) : IsProbabilityMeasure (law μ L R) := by
  have := conditioned_prob c
  constructor
  simpa using (first_rectangle c MeasurableSet.univ MeasurableSet.univ).symm

theorem first_fresh (c : Colors μ L R) :
    MeasurePreserving (fun x => (take L R x, remain L R x))
      (conditioned μ L) ((law μ L R).prod (conditioned μ L)) := by
  have := conditioned_prob c
  have := law_prob c
  have m := (take_meas c.left c.right).prodMk (remain_meas c.left c.right)
  refine ⟨m,(Measure.prod_eq ?_).symm⟩
  intro s t a b
  rw [Measure.map_apply m (a.prod b)]
  exact first_rectangle c a b

end RenewalSymmetry.Segment
