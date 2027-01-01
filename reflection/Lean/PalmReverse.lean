module

public import PalmRenewal

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

variable {A : Type*} (len : A → ℝ) (τ : A → A)

/-- Reverse the ordered intervals at a reference point and act on the
records. A scalar mark is kept, whereas a directed arrow changes sign. -/
def rev (x : Series A) : Series A := fun i => τ (x (-i-1))

def turn (p : State A) : State A := (rev τ p.1,-p.2)

def reflect (p : State A) : State A := center len (turn τ p)

lemma rev_roll (x : Series A) (n : ℤ) : rev τ (roll n x) = roll (-n) (rev τ x) := by
  funext i
  simp only [rev,roll,show n + (-i-1) = -(-n+i)-1 by omega]

variable {τ len} {x : Series A} {p : State A}

lemma rev_twice (hτ : Function.Involutive τ) : Function.Involutive (rev τ) := by
  intro x
  funext i
  rw [rev,rev,show -(-i-1)-1 = i by omega,hτ]

lemma turn_twice (hτ : Function.Involutive τ) : Function.Involutive (turn τ) := by
  intro p
  simp only [turn,rev_twice hτ _,neg_neg,Prod.mk.eta]

lemma pos_rev (h : ∀ a, len (τ a) = len a) (x : Series A) (i : ℤ) :
    pos len (rev τ x) i = -pos len x (-i) := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i _ ih =>
    rw [pos_succ, ih, rev, h, show -(i+1) = -i-1 by omega,pos_pred]
    abel
  | pred i _ ih =>
    rw [pos_pred,ih,rev,h, show -(i-1) = -i+1 by omega,add_sub_cancel_right,pos_succ]
    abel

lemma Good.rev (hx : Good len x) (h : ∀ a, len (τ a) = len a) : Good len (Line.rev τ x) := by
  refine ⟨fun i => ?_,fun r => ?_,fun r => ?_⟩
  · rw [Line.rev,h]
    exact hx.1 _
  · obtain ⟨i,hi⟩ := hx.2.2 (-r)
    exact ⟨-i,by rw [pos_rev h,neg_neg,lt_neg]; exact hi⟩
  · obtain ⟨i,hi⟩ := hx.2.1 (-r)
    exact ⟨-i,by rw [pos_rev h,neg_neg,neg_lt]; exact hi⟩

lemma turn_change (h : ∀ a, len (τ a) = len a) (p : State A) (n : ℤ) :
    turn τ (change len n p) = change len (-n) (turn τ p) := by
  simp only [turn, change, rev_roll, pos_rev h, neg_neg]
  congr 1
  abel

lemma reflect_center (hp : Good len p.1) (h : ∀ a, len (τ a) = len a) :
    reflect len τ (center len p) = reflect len τ p := by
  change center len (turn τ (change len (index len p) p)) = _
  rw [turn_change h,center_change (p := turn τ p) (hp.rev h)]
  rfl

lemma reflect_valid (hp : Good len p.1) (h : ∀ a, len (τ a) = len a) :
    Valid len (reflect len τ p) := center_valid (p := turn τ p) (hp.rev h)

lemma reflect_twice (hp : Valid len p) (h : ∀ a, len (τ a) = len a)
    (hτ : Function.Involutive τ) : reflect len τ (reflect len τ p) = p := by
  change reflect len τ (center len (turn τ p)) = _
  rw [reflect_center (p := turn τ p) (hp.1.rev h) h, reflect,turn_twice hτ p,center_id hp]

lemma reflect_translate (hp : Good len p.1) (h : ∀ a, len (τ a) = len a) (s : ℝ) :
    reflect len τ (translate len s p) = translate len (-s) (reflect len τ p) := by
  change reflect len τ (center len (p.1,p.2+s)) = translate len (-s) (center len (turn τ p))
  rw [reflect_center (p := (p.1,p.2+s)) hp h,translate_center (p := turn τ p) (hp.rev h)]
  simp only [reflect, translate, turn,neg_add]

lemma reflect_point (h : ∀ a, len (τ a) = len a) (p : State A) (i : ℤ) :
    point len (reflect len τ p) (-i - index len (turn τ p)) = -point len p i := by
  simp only [point,reflect,center,change,add_sub_cancel,pos_roll,turn,pos_rev h,neg_neg]
  abel

variable [MeasurableSpace A]

@[fun_prop] lemma rev_meas (hτ : Measurable τ) : Measurable (rev τ) :=
  Measurable.of_eval fun _ => hτ.comp (measurable_pi_apply _)

@[fun_prop] lemma reflect_meas (hl : Measurable len) (hτ : Measurable τ) :
    Measurable (reflect len τ) := (center_meas hl).comp
      (((rev_meas hτ).comp measurable_fst).prodMk measurable_snd.neg)


variable {μ : Measure (Series A)} [IsProbabilityMeasure μ]

lemma reflect_mp (hl : Measurable len) (h : ∀ a, len (τ a) = len a)
    (hμ : Invariant μ) (hp : ∀ᵐ x ∂μ, 0 < roof len x)
    (hr : MeasurePreserving (rev τ) μ μ) :
    MeasurePreserving (reflect len τ) (suspend μ (roof len)) (suspend μ (roof len)) :=
  center_preserving hl hμ (good_ae hl hμ hp) (a := turn τ)
    (hr.prod (Measure.measurePreserving_neg volume)) (Equiv.neg ℤ) (turn_change h)

variable {F : Measure A} [IsProbabilityMeasure F]

theorem iid_rev (hτ : MeasurePreserving τ F F) :
    MeasurePreserving (rev τ) (iid F) (iid F) :=
  (iid_map F hτ).comp (iid_reindex F ((Equiv.neg ℤ).trans (Equiv.subRight 1)))

theorem renewal_reflection (hl : Measurable len) (h : ∀ a, len (τ a) = len a)
    (hp : ∀ᵐ a ∂F, 0 < len a) (hτ : MeasurePreserving τ F F) :
    MeasurePreserving (reflect len τ) (renewal F len) (renewal F len) :=
  reflect_mp hl h (iid_invariant F) (iid_roof hp) (iid_rev hτ)

end Line
end RenewalSymmetry.Palm
