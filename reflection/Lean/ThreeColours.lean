module

public import Decoration
public import SegmentRecords
public import SegmentReflect
public import HazardExponential

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Arrows
open Segment

abbrev Draw := ℝ × ℝ
def tag (c : ℝ) (x : ℝ) : Draw := (x,c)
def side (c : ℝ) : Set Draw := {w | w.2 = c}

def flip (w : Draw) : Draw := (w.1, -w.2)

abbrev left := side (-1)
abbrev right := side 1
def half (D : Measure ℝ) := (2 : ℝ≥0∞)⁻¹ • D

def draw (F D : Measure ℝ) : Measure Draw :=
  ((half D).map (tag (-1)) + (half D).map (tag 1)) + (F-D).map (tag 0)

variable {F D : Measure ℝ}

@[fun_prop] lemma tag_meas (c : ℝ) : Measurable (tag c) := by unfold tag; fun_prop
@[fun_prop] lemma flip_meas : Measurable flip := by unfold flip; fun_prop
lemma side_meas (c : ℝ) : MeasurableSet (side c) := measurableSet_eq_fun measurable_snd measurable_const

lemma marginal_tag (c : ℝ) (P : Measure ℝ) :
    (P.map (tag c)).map Prod.fst = P := by
  rw [Measure.map_map measurable_fst (tag_meas _)]
  exact Measure.map_id

lemma halves (D : Measure ℝ) : half D + half D = D := by
  rw [half,← add_smul,ENNReal.inv_two_add_inv_two,one_smul]

lemma marginal [IsProbabilityMeasure F] (h : D ≤ F) :
    (draw F D).map Prod.fst = F := by
  rw [draw,Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst,
    marginal_tag,marginal_tag,marginal_tag,halves,Hazard.split h]

lemma draw_prob [IsProbabilityMeasure F] (h : D ≤ F) : IsProbabilityMeasure (draw F D) := by
  constructor
  have q := congrArg (fun p : Measure ℝ => p univ) (marginal h)
  simpa [Measure.map_apply measurable_fst] using q

lemma one_tag (P : Measure ℝ) (i j : ℝ) :
    ((P.map (tag i)).restrict (side j)).map Prod.fst = if i=j then P else 0 := by
  rw [Measure.restrict_map (tag_meas _) (side_meas _), marginal_tag]
  by_cases e : i = j <;> simp [tag,side,e,Set.preimage]

lemma decorated [IsProbabilityMeasure F] (h : D ≤ F) (ne : D ≠ 0) :
    Decoration (draw F D) left right Prod.fst F D := by
  have l : ((draw F D).restrict left).map Prod.fst = half D := by
    simp only [draw, left, Measure.restrict_add, Measure.map_add _ _ measurable_fst, one_tag]
    norm_num
  have r : ((draw F D).restrict right).map Prod.fst = half D := by
    simp only [draw, right, Measure.restrict_add, Measure.map_add _ _ measurable_fst, one_tag]
    norm_num
  have nz (S : Set Draw) (eq : ((draw F D).restrict S).map Prod.fst = half D) :
      draw F D S ≠ 0 := by
    have u := congrArg (fun p : Measure ℝ => p univ) eq
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ,half,smul_apply,smul_eq_mul] at u
    rw [u]
    exact mul_ne_zero (by norm_num) (mt Measure.measure_univ_eq_zero.mp ne)
  have sep : Disjoint left right := by
    rw [disjoint_left]
    intro w hl hr
    change w.2 = -1 at hl
    change w.2 = 1 at hr
    linarith
  exact ⟨⟨side_meas _,side_meas _,sep,nz _ l,nz _ r⟩,measurable_fst,marginal h,l,r⟩

lemma flip_tag (P : Measure ℝ) (c : ℝ) :
    (P.map (tag c)).map flip = P.map (tag (-c)) := by
  rw [Measure.map_map flip_meas (tag_meas _)]
  rfl

lemma flip_draw (F D : Measure ℝ) : MeasurePreserving flip (draw F D) (draw F D) := by
  refine ⟨flip_meas,?_⟩
  simp only [draw,Measure.map_add _ _ flip_meas,flip_tag,neg_neg,neg_zero]
  rw [add_comm ((half D).map (tag 1))]

lemma flip_left : flip ⁻¹' left = right := by ext; simp [flip,left,side,right]
lemma flip_right : flip ⁻¹' right = left := by ext; simp [flip,left,side,right,neg_eq_iff_eq_neg]

def gapLaw (F D : Measure ℝ) := gaps (draw F D) left right Prod.fst

/-- A concrete arrow experiment independent of any process representation. -/
def lengths (x : ℤ → Draw) (i : ℤ) := duration Prod.fst (records left right x i)

theorem lengths_reflect (x : ℤ → Draw) :
    lengths (mirror flip x) = mirror id (lengths x) := by
  funext i
  unfold lengths
  rw [records_reflection flip_left flip_right]
  exact duration_reflected (φ := flip) (fun _ => rfl) _

variable [IsProbabilityMeasure F]

lemma gapLaw_prob (h : D ≤ F) (ne : D ≠ 0) : IsProbabilityMeasure (gapLaw F D) := by
  have := draw_prob h
  exact (decorated h ne).probability

theorem lengths_law (h : D ≤ F) (ne : D ≠ 0) :
    letI := draw_prob h
    letI := gapLaw_prob h ne
    MeasurePreserving lengths (palm (draw F D) left right) (iid ℤ (gapLaw F D)) := by
  let := draw_prob h
  let := gapLaw_prob h ne
  have c := (decorated h ne).toColors
  let := law_prob c
  have m : MeasurePreserving (fun (x : ℤ → Piece Draw) i => duration Prod.fst (x i))
      (iid ℤ (law (draw F D) left right)) (iid ℤ (gapLaw F D)) := by
    refine ⟨Measurable.of_eval fun i =>
      (duration_meas measurable_fst).comp (measurable_pi_apply i),?_⟩
    exact Measure.infinitePi_map_pi (fun _ => law (draw F D) left right)
      (f := fun _ => duration Prod.fst) (fun _ => duration_meas measurable_fst)
  exact m.comp (records_iid c)

/-- The distribution shared by both choices of boundary includes every
coordinate of the two-sided sequence. This is a statement at a typical cut. -/
def boundaryLaw (F D : Measure ℝ) [IsProbabilityMeasure (draw F D)] :=
  (palm (draw F D) left right).map lengths


/-- A nonzero choice of each colour on both sides, with identical laws
of the entire two-sided sequence of durations. -/
def Coarsens (F U : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure U] : Prop :=
  ∃ A C : Measure ℝ, ∃ a : A ≤ F, ∃ c : C ≤ U,
    letI := draw_prob a
    letI := draw_prob c
    A ≠ 0 ∧ C ≠ 0 ∧ boundaryLaw F A = boundaryLaw U C

lemma seq_eq {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : P = Q) : iid ℤ P = iid ℤ Q := by subst Q; rfl

theorem coarsening {U : Measure ℝ} [IsProbabilityMeasure U]
    (pos : ∀ᵐ x ∂F, 0 < x) (reach : Hazard.Reaches F U) : Coarsens F U := by
  obtain ⟨A,B,rfl,ne,rfl⟩ := reach
  have ha : A ≤ A+B := Measure.le_add_right le_rfl
  obtain ⟨ac,cu⟩ := law_bounds A B
  have nc : halfLaw A B ≠ 0 := by
    intro bad
    apply ne
    exact le_antisymm (bad ▸ ac) bot_le
  let := draw_prob ha
  let := draw_prob cu
  let := gapLaw_prob ha ne
  let := gapLaw_prob cu nc
  have same : gapLaw (A+B) A = gapLaw (firstLaw A B) (halfLaw A B) :=
    same_gap_law pos ne (decorated ha ne) (decorated cu nc)
  refine ⟨A,halfLaw A B,ha,cu,ne,nc,?_⟩
  unfold boundaryLaw
  rw [(lengths_law ha ne).map_eq,(lengths_law cu nc).map_eq]
  exact seq_eq same

theorem coarsen_with_exponential {f : ℝ → ℝ} {K c d a : ℝ}
    (h : Hazard.Bounds F f K c d) (hK : 0 < K) (hc : 0 < c)
    (hd : 0 < d) (ha : 0 < a) :
    letI := Hazard.exponential_probability ha
    ∃ V : Measure ℝ, ∃ _ : IsProbabilityMeasure V,
      (∀ᵐ x ∂V, 0 < x) ∧ Coarsens F V ∧ Coarsens (Hazard.exponential a) V := by
  let := Hazard.exponential_probability ha
  obtain ⟨V,pv,positive,r,s⟩ := Hazard.to_exponential h hK hc hd ha
  exact ⟨V,pv,positive,coarsening h.positive r,
    coarsening (Hazard.exponential_positive ha) s⟩

end RenewalSymmetry.Arrows
