module

public import CodeOrientation

@[expose] public section

/-! # Reflection interchanges neighbours and reverses the local choice -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*}


open RenewalSymmetry.Palm.Line

variable {s : E → ℝ} {φ : E → E}

def Untied (s : E → ℝ) (x : Series E) := ∀ i, s (x (i-1)) ≠ s (x (i+1))

lemma orient_len (h : ∀ x, s (φ x) = s x) (x : Series E) (i : ℤ) :
    s (orient s φ x i) = s (x i) := by
  rw [orient]
  split <;> simp [h]

lemma orient_twice (h : ∀ x, s (φ x) = s x) (inv : Involutive φ) :
    Involutive (orient s φ) := by
  intro x
  funext i
  have e : lookRight s (orient s φ x) i ↔ lookRight s x i := by
    simp only [lookRight,orient_len h]
  by_cases q : lookRight s x i
  · simp [orient,q,e.mpr q,inv _]
  simp [orient,q,mt e.mp q]

lemma orient_roll (s : E → ℝ) (φ : E → E) (x : Series E) (n : ℤ) :
    orient s φ (roll n x) = roll n (orient s φ x) := by
  funext i
  simp only [orient,lookRight,roll,add_assoc,add_sub_assoc]
  rfl

lemma look_mirror (h : ∀ x, s (φ x) = s x) {x : Series E} (d : Untied s x) (i : ℤ) :
    lookRight s (mirror φ x) i ↔ ¬ lookRight s x (-i-1) := by
  simp only [lookRight,mirror,h,show -(i+1)-1 = -i-1-1 by omega,
    show -(i-1)-1 = -i-1+1 by omega,not_lt]
  exact (lt_iff_le_and_ne.trans (and_iff_left (d (-i-1))))

lemma orient_mirror (h : ∀ x, s (φ x) = s x) (inv : Involutive φ)
    {x : Series E} (d : Untied s x) :
    orient s φ (mirror φ x) = mirror id (orient s φ x) := by
  funext i
  by_cases e : lookRight s x (-i-1)
  · rw [orient,ite_eq_right (mt (look_mirror h d i).mp (not_not.mpr e))]
    simp [mirror,orient,e]
  rw [orient,ite_eq_left ((look_mirror h d i).mpr e)]
  simp [mirror,orient,e,inv _]

lemma mirror_orient (h : ∀ x, s (φ x) = s x) (inv : Involutive φ)
    {x : Series E} (d : Untied s x) :
    orient s φ (mirror id x) = mirror φ (orient s φ x) := by
  have q : Untied s (orient s φ x) := fun i => by simpa only [orient_len h] using d i
  have e := orient_mirror h inv q
  rw [orient_twice h inv x] at e
  rw [← e,orient_twice h inv _]

variable [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

lemma untied_ae (ms : Measurable s) (hn : NullSingletonClass (μ.map s)) :
    ∀ᵐ x ∂iid ℤ μ, Untied s x := by
  unfold Untied
  rw [ae_all_iff]
  intro i
  have q : MeasurePreserving (fun x : Series E => (x (i-1),x (i+1))) (iid ℤ μ) (μ.prod μ) :=
    ⟨by fun_prop,Measure.infinitePi_map_eval_prod (by omega)⟩
  have p : ∀ᵐ z ∂μ.prod μ, s z.1 ≠ s z.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (ms.comp measurable_fst) (ms.comp measurable_snd)).compl).mpr
    apply Eventually.of_forall
    intro a
    have e : μ (s ⁻¹' {s a}) = 0 := by
      rw [← Measure.map_apply ms (measurableSet_singleton _),measure_singleton]
    rw [ae_iff]
    simpa [ne_eq,eq_comm,Set.preimage] using e
  exact q.quasiMeasurePreserving.ae p

end RenewalSymmetry.Segment
