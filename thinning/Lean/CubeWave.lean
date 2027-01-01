module

public import CubeMeasure

@[expose] public section

/-!
# Alternating differences on product cubes

Average the alternating difference over the second sample. The resulting
perturbation is supported in the prescribed set and annihilates every test
omitting at least one coordinate. All invariances hold pointwise.
-/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Cube

variable {I S : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace S]
variable {μ : I → Measure S} [∀ i, IsProbabilityMeasure (μ i)]
variable {E : Set (I → S)} {f : (I → S) → ℝ}

/-- Product over all corners, represented as an event. -/
def full (E : Set (I → S)) := {p : Twins I S | ∀ w, (turn w p).1 ∈ E}

omit [DecidableEq I] [MeasurableSpace S] in
lemma full_eq (E : Set (I → S)) : full E = good E Finset.univ := by
  ext p
  constructor
  · exact fun h w _ => h w
  · exact fun h w => h w (by intro i hi; simp at hi)

lemma full_meas (me : MeasurableSet E) : MeasurableSet (full E) := by
  rw [full_eq]
  exact good_meas me _

lemma full_mass (me : MeasurableSet E) :
    ((Measure.pi μ).real E)^(2^Fintype.card I) ≤ (twice μ).real (full E) := by
  rw [full_eq]
  exact box_lower μ me _

abbrev N (I : Type*) [Fintype I] [DecidableEq I] : ℝ := (Fintype.card (Word I) : ℝ)

lemma length_pos (I : Type*) [Fintype I] [DecidableEq I] : 0 < N I := by
  unfold N
  positivity

def change (f : (I → S) → ℝ) (p : Twins I S) :=
  ∑ w : Word I, parity w * f (turn w p).1

def wave (E : Set (I → S)) (f : (I → S) → ℝ) (p : Twins I S) :=
  flag (full E) p * (change f p / N I)

def perturb (μ : I → Measure S) (E : Set (I → S)) (f : (I → S) → ℝ) (x : I → S) :=
  ∫ y, wave E f (x,y) ∂Measure.pi μ

lemma change_meas (mf : Measurable f) : Measurable (change f) :=
  Finset.measurable_fun_sum _ (fun w _ =>
    measurable_const.mul (mf.comp (measurable_turn w).fst))

lemma wave_meas (me : MeasurableSet E) (mf : Measurable f) :
    Measurable (wave E f) :=
  (flag_meas (full_meas me)).mul ((change_meas mf).div_const _)

omit [MeasurableSpace S] in
lemma change_bound (bf : ∀ x, ‖f x‖ ≤ 1) (p : Twins I S) :
    ‖change f p‖ ≤ N I := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _w : Word I, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro w _
      rw [norm_mul,Real.norm_eq_abs,parity_abs,one_mul]
      exact bf _
    _ = N I := by simp [N]

omit [MeasurableSpace S] in
lemma wave_bound (bf : ∀ x, ‖f x‖ ≤ 1) (p : Twins I S) :
    ‖wave E f p‖ ≤ 1 := by
  have h := length_pos I
  by_cases hp : p ∈ full E
  · simp only [wave,flag,indicator_of_mem hp,one_mul,norm_div,
      Real.norm_eq_abs (N I),abs_of_pos h]
    exact (div_le_one h).mpr (change_bound bf p)
  · simp [wave,flag,hp]

omit [MeasurableSpace S] in
lemma change_turn (u : Word I) (p : Twins I S) :
    change f (turn u p) = parity u * change f p := by
  unfold change
  rw [Finset.mul_sum]
  let e := (plus_inv u).toPerm
  apply Fintype.sum_equiv e
  intro w
  change parity w * f (turn w (turn u p)).1 =
    parity u * (parity (plus w u) * f (turn (plus w u) p).1)
  rw [turn_twice,parity_plus]
  calc
    _ = (parity u * parity u) * (parity w * f (turn (plus w u) p).1) := by
      rw [parity_sq,one_mul]
    _ = _ := by ring

omit [Fintype I] [DecidableEq I] [MeasurableSpace S] in
lemma full_turn (u : Word I) (p : Twins I S) :
    turn u p ∈ full E ↔ p ∈ full E := by
  constructor
  · intro h w
    have k := h (plus w u)
    rw [turn_twice,show plus (plus w u) u = w from plus_inv _ _] at k
    exact k
  · intro h w
    rw [turn_twice]
    exact h _

omit [MeasurableSpace S] in
lemma wave_turn (u : Word I) (p : Twins I S) :
    wave E f (turn u p) = parity u * wave E f p := by
  by_cases hp : p ∈ full E
  · simp only [wave,flag,indicator_of_mem hp,indicator_of_mem ((full_turn u p).mpr hp),
      change_turn]
    ring
  · simp [wave,flag,hp,mt (full_turn u p).mp hp]

lemma perturb_meas (me : MeasurableSet E) (mf : Measurable f) :
    Measurable (perturb μ E f) :=
  (wave_meas me mf).stronglyMeasurable.integral_prod_right'.measurable

lemma perturb_bound (me : MeasurableSet E) (mf : Measurable f)
    (bf : ∀ x, ‖f x‖ ≤ 1) (x : I → S) : ‖perturb μ E f x‖ ≤ 1 := by
  have hi : Integrable (fun y => wave E f (x,y)) (Measure.pi μ) :=
    Boxes.int_bdd ((wave_meas me mf).comp measurable_prodMk_left) (fun _ => wave_bound bf _)
  calc
    _ ≤ ∫ y, ‖wave E f (x,y)‖ ∂Measure.pi μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : I → S, (1:ℝ) ∂Measure.pi μ :=
      integral_mono hi.norm (integrable_const _) (fun _ => wave_bound bf _)
    _ = 1 := by simp

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma perturb_off {x : I → S} (h : x ∉ E) : perturb μ E f x = 0 := by
  have hh (y : I → S) : (x,y) ∉ full E := fun k => h (k (base I))
  simp [perturb,wave,flag,hh]

variable {G : Set (S ≃ᵐ S)}

def move (g : S ≃ᵐ S) (x : I → S) : I → S := fun i => g (x i)

def action (I : Type*) (G : Set (S ≃ᵐ S)) : Set ((I → S) → (I → S)) :=
  {σ | ∃ g ∈ G, σ = move g}

def Stable (G : Set (S ≃ᵐ S)) (E : Set (I → S)) :=
  ∀ g ∈ G, ∀ x, move g x ∈ E ↔ x ∈ E

def Invariant (G : Set (S ≃ᵐ S)) (f : (I → S) → ℝ) :=
  ∀ g ∈ G, ∀ x, f (move g x) = f x

omit [Fintype I] [DecidableEq I] in
lemma turn_move (g : S ≃ᵐ S) (w : Word I) (p : Twins I S) :
    (turn w (move g p.1,move g p.2)).1 = move g (turn w p).1 := by
  funext i
  cases h : w i <;> simp [turn,move,h]

lemma wave_move (se : Stable G E) (sf : Invariant G f)
    (g : S ≃ᵐ S) (hg : g ∈ G) (p : Twins I S) :
    wave E f (move g p.1,move g p.2) = wave E f p := by
  have h : (move g p.1,move g p.2) ∈ full E ↔ p ∈ full E := by
    simp only [full,mem_ofPred_eq,turn_move,se g hg]
  by_cases hp : p ∈ full E
  · simp only [wave,flag,indicator_of_mem hp,indicator_of_mem (h.mpr hp),change,
      turn_move,sf g hg]
  · simp [wave,flag,hp,mt h.mp hp]

lemma perturb_move (pres : ∀ g ∈ G, ∀ i, MeasurePreserving g (μ i) (μ i))
    (se : Stable G E) (sf : Invariant G f)
    (g : S ≃ᵐ S) (hg : g ∈ G) (x : I → S) :
    perturb μ E f (move g x) = perturb μ E f x := by
  let e := MeasurableEquiv.piCongrRight (fun _ : I => g)
  have mp : MeasurePreserving (⇑e) (Measure.pi μ) (Measure.pi μ) :=
    measurePreserving_pi μ μ (f := fun _ => (⇑g)) (pres g hg)
  unfold perturb
  rw [← mp.integral_comp' (fun y => wave E f (move g x,y))]
  apply integral_congr_ae
  filter_upwards with y
  exact wave_move se sf g hg (x,y)

def Omits (i : I) (k : (I → S) → ℝ) :=
  ∀ x y : I → S, (∀ j, j ≠ i → x j = y j) → k x = k y

def Tests (I S : Type*) [MeasurableSpace S] : Set ((I → S) → ℝ) :=
  {k | Measurable k ∧ (∀ x, ‖k x‖ ≤ 1) ∧ ∃ i, Omits i k}

lemma perturb_test (me : MeasurableSet E) (mf : Measurable f)
    (bf : ∀ x, ‖f x‖ ≤ 1) {k : (I → S) → ℝ} (mk : Measurable k) (bk : ∀ x, ‖k x‖ ≤ 1) :
    ∫ x, perturb μ E f x * k x ∂Measure.pi μ =
      ∫ p, wave E f p * k p.1 ∂twice μ := by
  have hi : Integrable (fun p => wave E f p * k p.1) (twice μ) :=
    (Boxes.int_bdd (wave_meas me mf) (wave_bound bf)).mul_bdd
      (mk.comp measurable_fst).aestronglyMeasurable (ae_of_all _ (fun p => bk p.1))
  rw [integral_prod _ hi]
  simp only [perturb,integral_mul_const]

lemma zero_test (me : MeasurableSet E) (mf : Measurable f)
    (bf : ∀ x, ‖f x‖ ≤ 1) {k : (I → S) → ℝ} (hk : k ∈ Tests I S) :
    ∫ x, perturb μ E f x * k x ∂Measure.pi μ = 0 := by
  obtain ⟨mk,bk,i,hi⟩ := hk
  rw [perturb_test me mf bf mk bk]
  have hk' (p : Twins I S) : k (turn (unitBit i) p).1 = k p.1 :=
    hi _ _ (fun _ hj => bit_preserves hj p)
  have eq := int_turn μ (unitBit i) (fun p => wave E f p * k p.1)
  simp only [wave_turn,parity_bit,hk',one_mul,neg_mul,integral_neg] at eq
  linarith

end Cube
end EquivariantThinning
