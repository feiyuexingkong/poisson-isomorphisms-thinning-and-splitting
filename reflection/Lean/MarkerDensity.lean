module

public import MarkerCode
public import CodeBorel

@[expose] public section

/-! # The total and the sum after the first gap have a joint density -/

open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Marker

open RenewalSymmetry.Segment (Piece mk_meas front drop front_meas drop_meas product
  iid finite Colors select_meas halves combine halves_iid halves_meas combine_iid
  backward backward_meas backward_twice turn turn_preserves sigma_meas relabel reflected
  offset accumulated acc_step offset_step offset_zero offset_mono cover stitch stitch_point
  stitch_meas stitch_roll stitch_pos duration duration_meas mirror )


variable {P : Measure ℝ} [IsProbabilityMeasure P]
def addUp {n : ℕ} (x : Fin n → ℝ) := ∑ i, x i
def rest {n : ℕ} (x : Fin (n+1) → ℝ) := addUp (fun i => x i.succ)
lemma addUp_meas (n : ℕ) : Measurable (@addUp n) := by unfold addUp; fun_prop
lemma rest_meas (n : ℕ) : Measurable (@rest n) := by unfold rest addUp; fun_prop

lemma first_rest (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    MeasurePreserving (fun x : Fin (n+1) → ℝ => (x 0,rest x))
      (finite P (n+1)) (P.prod ((finite P n).map addUp)) := by
  let h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => ℝ)
    (fun _ => P) 0
  have t : MeasurePreserving addUp (finite P n) ((finite P n).map addUp) :=
    ⟨addUp_meas _,rfl⟩
  have g := ((MeasurePreserving.id P).prod t).comp h
  simp only [MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv] at g
  exact g

lemma combined (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    (finite P (n+1)).map (fun x => (addUp x,rest x)) =
      Cut.spanAndPart P ((finite P n).map addUp) := by
  have t := first_rest P n
  rw [Cut.spanAndPart,← t.map_eq,Measure.map_map (by fun_prop) t.measurable]
  congr 1
  funext x
  exact Prod.ext (Fin.sum_univ_succ x) rfl

lemma sum_density (h : P ≪ volume) (n : ℕ) :
    (finite P (n+1)).map addUp ≪ volume := by
  let Q := (finite P n).map addUp
  have d : Cut.spanAndPart P Q ≪ (volume : Measure ℝ).prod Q := by
    have a := (h.prod (Measure.AbsolutelyContinuous.rfl (μ := Q))).map
      (show Measurable (fun x : ℝ × ℝ => (x.1+x.2,x.2)) by fun_prop)
    rw [(measurePreserving_add_prod volume Q).map_eq] at a
    exact a
  have e := (d.map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous
  unfold Q at e
  rw [← combined,Measure.map_map measurable_fst ((addUp_meas _).prodMk (rest_meas _))] at e
  exact e

lemma fin_density (h : P ≪ volume) (n : ℕ) :
    (finite P (n+2)).map (fun x => (addUp x,rest x)) ≪ (volume : Measure ℝ).prod volume := by
  rw [combined]
  exact Cut.span_ac h (sum_density h n)

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {len : E → ℝ} {L R : Set E}

def part (len : E → ℝ) (p : Piece E) := rest (len ∘ p.2)

lemma part_meas (h : Measurable len) : Measurable (part len) :=
  sigma_meas fun n => (rest_meas (n+1)).comp
    (show Measurable (fun x : Fin (n+2) → E => len ∘ x)
      from measurable_pi_iff.mpr fun _ => h.comp (measurable_pi_apply _))

theorem joint_density (h : Measurable len) (ac : μ.map len ≪ volume) (L R : Set E) :
    (law μ L R).map (fun x => (duration len x,part len x)) ≪ (volume : Measure ℝ).prod volume := by
  let : IsProbabilityMeasure (μ.map len) := by
    constructor
    rw [Measure.map_apply h .univ,preimage_univ,measure_univ]
  have m := (duration_meas h).prodMk (part_meas h)
  apply Measure.AbsolutelyContinuous.mk
  intro A a z
  rw [Measure.map_apply m a, law, Measure.sum_apply _ (m a)]
  apply tsum_eq_zero_iff.mpr
  intro n
  rw [Measure.map_apply (mk_meas n) (m a)]
  apply nonpos_iff_eq_zero.mp
  refine le_trans (Measure.restrict_le_self _) ?_
  have t : MeasurePreserving (fun x : Fin (n+2) → E => len ∘ x)
      (finite μ (n+2)) (finite (μ.map len) (n+2)) :=
    measurePreserving_pi _ _ (f := fun _ => len) (fun _ => ⟨h,rfl⟩)
  have k := fin_density ac n z
  rw [Measure.map_apply ((addUp_meas _).prodMk (rest_meas _)) a,← t.map_eq,
    Measure.map_apply t.measurable (((addUp_meas _).prodMk (rest_meas _)) a)] at k
  exact k.le

theorem compress [StandardBorelSpace E] (c : Colors μ L R)
    (h : Measurable len) (ac : μ.map len ≪ volume) :
    Nonempty (Segment.Compression (law μ L R) (duration len)) := by
  let := law_prob c
  exact encode_joint (duration_meas h) (part_meas h) (joint_density h ac L R)

theorem duration_density (h : Measurable len) (ac : μ.map len ≪ volume) (L R : Set E) :
    (law μ L R).map (duration len) ≪ volume :=
  marginal_ac (duration_meas h) (part_meas h) (joint_density h ac L R)

end RenewalSymmetry.Marker
