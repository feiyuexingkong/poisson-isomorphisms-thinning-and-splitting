module

public import ForwardWait

@[expose] public section

/-! # The next waiting time and the entire independent future -/

open MeasureTheory Function Set Filter
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Forward

open Hazard Palm Palm.Line


abbrev stream (P : Measure ℝ) [IsProbabilityMeasure P] := Segment.iid ℕ P

def split (x : ℕ → ℝ) := (x 0,fun n => x (n+1))
def fresh (x : Series ℝ) := (x 0,fun n : ℕ => x (n+1))
def seqRight (p : State ℝ) : ℕ → ℝ
  | 0 => p.1 0 - p.2
  | n+1 => p.1 (n+1)

lemma split_law (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving split (stream P) (P.prod (stream P)) := by
  have t := Segment.two_maps P (u := fun _ : Unit => (0 : ℕ)) (v := fun n => n+1)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ e => Nat.add_right_cancel e)
    (by intro i j;omega)
  exact ((measurePreserving_eval_infinitePi (fun _ : Unit => P) ()).prod
    (MeasurePreserving.id (stream P))).comp t

lemma fresh_law (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving fresh (iid P) (P.prod (stream P)) := by
  have t := Segment.two_maps P (u := fun _ : Unit => (0 : ℤ))
    (v := fun n : ℕ => (n:ℤ)+1) (fun _ _ _ => Subsingleton.elim _ _)
    (by intro i j e;exact Int.ofNat_inj.mp (add_right_cancel e)) (by intro i j;omega)
  exact ((measurePreserving_eval_infinitePi (fun _ : Unit => P) ()).prod
    (MeasurePreserving.id (stream P))).comp t

lemma seq_meas : Measurable seqRight := by
  refine measurable_pi_iff.mpr ?_
  rintro (_|n)
  · exact ((measurable_pi_apply _).comp measurable_fst).sub measurable_snd
  · exact (measurable_pi_apply _).comp measurable_fst

variable {a : ℝ}

lemma pair_law (ha : 0 < a) :
    letI := exponential_probability ha
    MeasurePreserving (split ∘ seqRight) (renewal (exponential a) id)
      ((exponential a).prod (stream (exponential a))) := by
  let := exponential_probability ha
  let P := exponential a
  have mp := fresh_law P
  have m := (split_law P).measurable.comp seq_meas
  refine ⟨m,Measure.ext_of_lintegral _ ?_⟩
  intro f hf
  let g (p : (ℝ × (ℕ → ℝ)) × ℝ) := f (p.1.1-p.2,p.1.2)
  have mg : Measurable g := hf.comp
    (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  have k := fiber_meas (T := Prod.fst) measurable_fst mg
  rw [lintegral_map hf m,renewal,suspend_integral _ (roof_meas measurable_id) (f := fun p => f ((split ∘ seqRight) p)) (hf.comp m),
    iid_mean _ measurable_id,exp_mean ha]
  have e := mp.lintegral_comp k
  change (∫⁻ x, ∫⁻ r in Ico 0 (fresh x).1, g (fresh x,r) ∂volume ∂iid P) / _ =
    ∫⁻ p, f p ∂P.prod (stream P)
  rw [e,lintegral_prod_symm _ k.aemeasurable,lintegral_prod_symm _ hf.aemeasurable]
  have inner (w : ℕ → ℝ) :
      (∫⁻ x, ∫⁻ r in Ico 0 x, g ((x,w),r) ∂volume ∂P) =
        (ENNReal.ofReal a)⁻¹ * ∫⁻ y, f (y,w) ∂P :=
    wait_law ha (f := fun y => f (y,w)) (hf.comp measurable_prodMk_right)
  simp only [inner]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ha)),
    ENNReal.div_eq_inv_mul,← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ha)),one_mul]

def unsplit (v : ℝ × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => v.1
  | n+1 => v.2 n

lemma unsplit_meas : Measurable unsplit := by
  refine measurable_pi_iff.mpr ?_
  rintro (_|n)
  · exact measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

lemma unsplit_split : unsplit ∘ split = id := by
  funext x i
  cases i <;> rfl

theorem future_law (ha : 0 < a) :
    letI := exponential_probability ha
    MeasurePreserving seqRight (renewal (exponential a) id) (stream (exponential a)) := by
  let := exponential_probability ha
  have t := split_law (exponential a)
  have inv : MeasurePreserving unsplit ((exponential a).prod (stream (exponential a)))
      (stream (exponential a)) := by
    refine ⟨unsplit_meas,?_⟩
    rw [← t.map_eq,Measure.map_map unsplit_meas t.measurable,unsplit_split,Measure.map_id]
  have b := inv.comp (pair_law ha)
  rw [← comp_assoc,unsplit_split] at b
  exact b

end RenewalSymmetry.Forward
