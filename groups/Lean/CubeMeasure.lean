module

public import PairCuts
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Product cubes

A word swaps the two samples in a specified subset of coordinates.
Every coordinate may have its own probability law.
-/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Cube

abbrev Twins (I S : Type*) := (I → S) × (I → S)
abbrev Word (I : Type*) := I → Bool

variable {I S : Type*}

def turn (w : Word I) (p : Twins I S) : Twins I S :=
  (fun i => if w i then p.2 i else p.1 i,
   fun i => if w i then p.1 i else p.2 i)

def base (I : Type*) : Word I := fun _ => false

def plus (u v : Word I) : Word I := fun i => xor (u i) (v i)

lemma turn_base (p : Twins I S) : turn (base I) p = p := rfl

lemma turn_twice (u v : Word I) (p : Twins I S) :
    turn u (turn v p) = turn (plus u v) p := by
  apply Prod.ext <;> funext i <;>
    cases hu : u i <;> cases hv : v i <;> simp [turn,plus,hu,hv]

lemma plus_inv (u : Word I) : Function.Involutive (fun v => plus v u) := by
  intro v
  funext i
  cases hu : u i <;> cases hv : v i <;> simp [plus,hu,hv]

lemma turn_inv (u : Word I) : Function.Involutive (turn u (S := S)) := by
  intro p
  rw [turn_twice,show plus u u = base I from by funext i; simp [plus,base],turn_base]

section
variable [DecidableEq I]

def unitBit (i : I) : Word I := fun j => decide (j=i)

lemma bit_self (i : I) : unitBit i i = true := by simp [unitBit]

lemma bit_other {i j : I} (h : j ≠ i) : unitBit i j = false := by simp [unitBit,h]

lemma bit_preserves {i j : I} (h : j ≠ i) (p : Twins I S) :
    (turn (unitBit i) p).1 j = p.1 j := by simp [turn,bit_other h]

end

section
variable [Fintype I]

def parity (w : Word I) : ℝ := ∏ i, if w i then (-1:ℝ) else 1

lemma parity_plus (u v : Word I) : parity (plus u v) = parity u * parity v := by
  unfold parity
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hu : u i <;> cases hv : v i <;> simp [plus,hu,hv]

lemma parity_sq (u : Word I) : parity u * parity u = 1 := by
  rw [← parity_plus]
  simp [parity,plus]

lemma parity_abs (u : Word I) : |parity u| = 1 := by
  have h := parity_sq u
  rcases (mul_eq_zero.mp (show (parity u - 1)*(parity u + 1) = 0 by nlinarith)) with a|a
  · rw [sub_eq_zero.mp a,abs_one]
  · rw [show parity u = -1 by linarith,abs_neg,abs_one]

lemma parity_bit [DecidableEq I] (i : I) : parity (unitBit i) = -1 := by
  simp [parity,unitBit,Finset.prod_ite_eq']

end

section
variable [Fintype I] [MeasurableSpace S] (μ : I → Measure S)
  [∀ i, IsProbabilityMeasure (μ i)]

abbrev twice (μ : I → Measure S) := (Measure.pi μ).prod (Measure.pi μ)

theorem mp_turn (w : Word I) :
    MeasurePreserving (turn w) (twice μ) (twice μ) := by
  let k (i : I) := if w i then (@Prod.swap S S) else id
  have mk (i : I) : MeasurePreserving (k i) ((μ i).prod (μ i)) ((μ i).prod (μ i)) := by
    unfold k
    split
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have pair := measurePreserving_arrowProdEquivProdArrow S S I μ μ
  have mp := pair.comp ((measurePreserving_pi _ _ mk).comp (pair.symm _))
  have eq : turn w (S := S) = (⇑(MeasurableEquiv.arrowProdEquivProdArrow S S I))
      ∘ ((fun x i => k i (x i)) ∘ (MeasurableEquiv.arrowProdEquivProdArrow S S I).symm) := by
    funext x
    apply Prod.ext <;> funext i <;>
      cases h : w i <;> simp [Function.comp,k,h,turn,MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow]
  rw [eq]
  exact mp

omit [Fintype I] in
lemma measurable_turn (w : Word I) : Measurable (turn w (S := S)) := by
  unfold turn
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    by_cases h : w i = true
    · simp [h]
      exact (measurable_pi_apply i).comp measurable_snd
    · simp [h]
      exact (measurable_pi_apply i).comp measurable_fst
  · apply Measurable.of_eval
    intro i
    by_cases h : w i = true
    · simp [h]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp [h]
      exact (measurable_pi_apply i).comp measurable_snd

lemma int_turn (w : Word I) (k : Twins I S → ℝ) :
    (∫ p, k (turn w p) ∂twice μ) = ∫ p, k p ∂twice μ :=
  (mp_turn μ w).integral_comp
    (MeasurableEquiv.ofInvolutive _ (turn_inv w) (measurable_turn w)).measurableEmbedding k

end

section
variable [DecidableEq I]

def supported (J : Finset I) (w : Word I) : Prop := ∀ i ∉ J, w i = false

def good (E : Set (I → S)) (J : Finset I) : Set (Twins I S) :=
  {p | ∀ w, supported J w → (turn w p).1 ∈ E}

omit [DecidableEq I] in
lemma good_empty (E : Set (I → S)) : good E ∅ = Prod.fst ⁻¹' E := by
  ext p
  constructor
  · intro h
    exact h (base I) (fun _ _ => rfl)
  · intro h w hw
    have eq : w = base I := by funext j; exact hw j (by simp)
    rw [eq,turn_base]
    exact h

lemma good_step (E : Set (I → S)) (J : Finset I) (i : I) :
    good E (insert i J) = good E J ∩ turn (unitBit i) ⁻¹' good E J := by
  ext p
  have lift (w : Word I) (hw : supported J w) : supported (insert i J) w :=
    fun j hj => hw j (fun h => hj (Finset.mem_insert_of_mem h))
  constructor
  · intro h
    refine ⟨fun w hw => h w (lift w hw),?_⟩
    intro w hw
    rw [turn_twice]
    apply h
    intro j hj
    simp only [Finset.mem_insert,not_or] at hj
    simp [plus,hw j hj.2,bit_other hj.1]
  · rintro ⟨h,k⟩ w hw
    cases wi : w i
    · apply h
      intro j hj
      by_cases hi : j=i
      · exact hi ▸ wi
      exact hw j (by simp [hi,hj])
    · have sup : supported J (plus w (unitBit i)) := by
        intro j hj
        by_cases hi : j=i
        · subst j
          simp [plus,bit_self,wi]
        · simp [plus,bit_other hi,hw j (by simp [hi,hj])]
      have hh := k _ sup
      change (turn (plus w (unitBit i)) (turn (unitBit i) p)).1 ∈ E at hh
      rw [turn_twice,show plus (plus w (unitBit i)) (unitBit i) = w from plus_inv _ w] at hh
      exact hh

lemma good_second {J : Finset I} {i : I} (hi : i ∉ J)
    (E : Set (I → S)) (x y y' : I → S) (same : ∀ j, j ≠ i → y j = y' j) :
    (x,y) ∈ good E J ↔ (x,y') ∈ good E J := by
  have eq (w : Word I) (hw : supported J w) : (turn w (x,y)).1 = (turn w (x,y')).1 := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [turn,hw i hi]
    · simp [turn,same j hj]
  constructor
  · intro h w hw
    rw [← eq w hw]
    exact h w hw
  · intro h w hw
    rw [eq w hw]
    exact h w hw

lemma good_meas [MeasurableSpace S] {E : Set (I → S)} (me : MeasurableSet E)
    (J : Finset I) : MeasurableSet (good E J) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [good_empty]
    exact me.preimage measurable_fst
  | @insert i J _ ih =>
    rw [good_step]
    exact ih.inter (ih.preimage (measurable_turn _))

end

section
variable [DecidableEq I]

def firstFresh (i : I) (u : (I → S) × (I → S)) := (turn (unitBit i) u).1

def freshOne (i : I) (p : Twins I S × (I → S)) : Twins I S :=
  (firstFresh i (p.1.1,p.2),p.1.2)

def freshTwo (i : I) (p : Twins I S × Twins I S) : Twins I S :=
  (firstFresh i (p.1.1,p.2.1),firstFresh i (p.1.2,p.2.2))

lemma fresh_eq (i : I) (x y : I → S) : firstFresh i (x,y) i = y i := by
  simp [firstFresh,turn,bit_self]

lemma fresh_neq {i j : I} (h : j ≠ i) (x y : I → S) :
    firstFresh i (x,y) j = x j := bit_preserves h (x,y)

lemma box_fresh {J : Finset I} {i : I} (hi : i ∉ J) (E : Set (I → S)) :
    Boxes.dup (freshOne i ⁻¹' good E J) =
      freshTwo i ⁻¹' good E (insert i J) := by
  ext p
  obtain ⟨⟨x,y⟩,z,t⟩ := p
  rw [good_step]
  let a := firstFresh i (x,z)
  let b := firstFresh i (y,t)
  change ((a,y) ∈ good E J ∧ (firstFresh i (x,t),y) ∈ good E J) ↔
    ((a,b) ∈ good E J ∧ turn (unitBit i) (a,b) ∈ good E J)
  refine and_congr (good_second hi _ _ _ _ (fun j hj => (fresh_neq hj y t).symm)) ?_
  have left : (turn (unitBit i) (a,b)).1 = firstFresh i (x,t) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [a,b,firstFresh,turn,bit_self]
    · simp only [bit_preserves hj, fresh_neq hj, a]
  have right : ∀ j, j ≠ i → y j = (turn (unitBit i) (a,b)).2 j := by
    intro j hj
    simp [turn,bit_other hj,b,fresh_neq hj]
  have eq := good_second hi E (firstFresh i (x,t)) y (turn (unitBit i) (a,b)).2 right
  rw [← left] at eq
  rw [← left]
  exact eq

variable [Fintype I] [MeasurableSpace S] (μ : I → Measure S)
  [∀ i, IsProbabilityMeasure (μ i)]

lemma mp_firstFresh (i : I) :
    MeasurePreserving (firstFresh i) (twice μ) (Measure.pi μ) :=
  measurePreserving_fst.comp (mp_turn μ (unitBit i))

lemma mp_freshOne (i : I) :
    MeasurePreserving (freshOne i) ((twice μ).prod (Measure.pi μ)) (twice μ) := by
  let M := Measure.pi μ
  have a := measurePreserving_prodAssoc M M M
  have b := MeasurePreserving.id M
  have c : MeasurePreserving (@Prod.swap (I → S) (I → S)) (M.prod M) (M.prod M) :=
    Measure.measurePreserving_swap
  have d := (a.symm _).comp ((b.prod c).comp a)
  exact ((mp_firstFresh μ i).prod b).comp d

lemma mp_freshTwo (i : I) :
    MeasurePreserving (freshTwo i) ((twice μ).prod (twice μ)) (twice μ) :=
  ((mp_firstFresh μ i).prod (mp_firstFresh μ i)).comp (Boxes.preserve_regroup (Measure.pi μ))

lemma box_step {J : Finset I} {i : I} (hi : i ∉ J)
    {E : Set (I → S)} (me : MeasurableSet E) :
    ((twice μ).real (good E J))^2 ≤ (twice μ).real (good E (insert i J)) := by
  have em := (good_meas me J).preimage (mp_freshOne μ i).measurable
  have h := Boxes.dup_bound (μ := twice μ) (ν := Measure.pi μ) em
  rw [Boxes.real_pre (mp_freshOne μ i) (good_meas me J), box_fresh hi E,
    Boxes.real_pre (mp_freshTwo μ i) (good_meas me _)] at h
  exact h

theorem box_lower {E : Set (I → S)} (me : MeasurableSet E) (J : Finset I) :
    ((Measure.pi μ).real E)^(2^J.card) ≤ (twice μ).real (good E J) := by
  induction J using Finset.induction_on with
  | empty =>
    have fst : MeasurePreserving Prod.fst (twice μ) (Measure.pi μ) := measurePreserving_fst
    rw [good_empty,Boxes.real_pre fst me,Finset.card_empty,pow_zero,pow_one]
  | @insert i J hi ih =>
    rw [Finset.card_insert_of_notMem hi,pow_succ,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (box_step μ hi me)

end

end Cube
end EquivariantThinning
