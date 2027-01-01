module

public import LowWeights

@[expose] public section

/-! # Replacing an unseen color or an unseen pair inside a weighted test -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {r q u : ℝ}
  {m n : ℕ} {i j k : Fin n} {F G H : Tuple S n → ℝ}
  {M : Region ν r} {U : Set (Cloud S)}

def Hidden (ν : Measure S) (k : Fin n) (H : Tuple S n → ℝ) :=
  ∀ f : Tuple S n → ℝ, Measurable f → (∀ z, ‖f z‖ ≤ 1) → Omits k f →
    Moment (iid ν n) f H 0

lemma Hidden.any_bound (h : Hidden ν k H) (m : Measurable F) (o : Omits k F)
    (b : ∃ c : ℝ, ∀ z, ‖F z‖ ≤ c) : Moment (iid ν n) F H 0 := by
  obtain ⟨c,hc⟩ := b
  let v := max 1 c
  have p : 0 < v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have w := h (fun z => F z / v) (m.div_const _) (fun z => by
    rw [norm_div,Real.norm_eq_abs v,abs_of_pos p]
    exact (div_le_one p).mpr ((hc z).trans (le_max_right _ _)))
    (fun _ _ e => congrArg (· / v) (o _ _ e))
  have eq : (fun z => H z * F z) = (fun z => v*(H z*(F z/v))) := by
    funext z
    field_simp
  constructor
  · rw [eq]
    exact w.integrable.const_mul _
  · rw [eq,integral_const_mul,w.value,mul_zero]

lemma Region.binary_meas (M : Region ν r) (i j : Fin n) (φ : ℝ → ℝ → ℝ) :
    Measurable (fun z => φ (M.red i z) (M.red j z)) := by
  have p := measurableSet_eq_fun (M.red_meas i) (measurable_const (a := (0:ℝ)))
  have q := measurableSet_eq_fun (M.red_meas j) (measurable_const (a := (0:ℝ)))
  have e : (fun z => φ (M.red i z) (M.red j z)) =
      fun z => if M.red i z = 0 then (if M.red j z = 0 then φ 0 0 else φ 0 1)
        else (if M.red j z = 0 then φ 1 0 else φ 1 1) := by
    funext z
    rcases M.red_values i z with h|h <;> rcases M.red_values j z with s|s <;> simp [h,s]
  rw [e]
  exact Measurable.ite p (Measurable.ite q measurable_const measurable_const)
    (Measurable.ite q measurable_const measurable_const)

lemma Region.binary_bound (M : Region ν r) (i j : Fin n) (φ : ℝ → ℝ → ℝ)
    (bf : ∀ z, ‖F z‖ ≤ 1) :
    ∃ c : ℝ, ∀ z, ‖φ (M.red i z) (M.red j z)*F z‖ ≤ c := by
  refine ⟨‖φ 0 0‖+‖φ 0 1‖+‖φ 1 0‖+‖φ 1 1‖,fun z => ?_⟩
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (bf z)).trans ?_
  rcases M.red_values i z with h|h <;> rcases M.red_values j z with s|s <;>
    rw [h,s] <;> linarith [norm_nonneg (φ 0 0),norm_nonneg (φ 0 1),
      norm_nonneg (φ 1 0),norm_nonneg (φ 1 1)]

lemma Hidden.adjust (h : Hidden ν k H) (M : Region ν r)
    (φ : ℝ → ℝ → ℝ) (ik : i ≠ k) (jk : j ≠ k)
    (mf : Measurable F) (bf : ∀ z, ‖F z‖ ≤ 1) (o : Omits k F)
    (w : Moment (iid ν n) F G u) {G' : Tuple S n → ℝ}
    (eq : ∀ z, G' z = G z + H z * φ (M.red i z) (M.red j z)) :
    Moment (iid ν n) F G' u := by
  have r := h.any_bound (F := fun z => φ (M.red i z) (M.red j z)*F z)
    ((M.binary_meas i j φ).mul mf)
    (product_omits (fun z z' hz =>
      congrArg₂ φ (M.red_omits ik _ _ hz) (M.red_omits jk _ _ hz)) o)
    (M.binary_bound i j φ bf)
  exact ((w.plus r.assoc).changeValue (add_zero u)).changeWeight (fun z => (eq z).symm)

lemma Hidden.score [MeasurableEq S] (h : Hidden ν k H) (M : Region ν r)
    (φ : ℝ → ℝ → ℝ) (ik : i ≠ k) (jk : j ≠ k) (d : Port m n)
    (hu : MeasurableSet U) (o : ∀ x, d x ≠ k)
    (w : Moment (iid ν n) (fun z => score U (z ∘ d)) G u) {G' : Tuple S n → ℝ}
    (eq : ∀ z, G' z = G z + H z * φ (M.red i z) (M.red j z)) :
    Moment (iid ν n) (fun z => score U (z ∘ d)) G' u :=
  h.adjust M φ ik jk ((score_meas hu).comp (proj_meas d))
    (fun _ => score_bound _ _) (proj_omits d o) w eq

variable [IsProbabilityMeasure ν]

lemma Region.hidden (M : Region ν r) (i : Fin n) : Hidden ν i (M.delta i) := by
  intro f mf bf o
  have v : Moment (iid ν n) f (fun _ => r) (r*∫ z, f z ∂iid ν n) :=
    ⟨(EquivariantThinning.Boxes.int_bdd mf bf).const_mul _,integral_const_mul _ _⟩
  exact ((M.red_hidden mf bf o).minus v).changeValue (by ring)

lemma Contact.replace_hidden (C : Contact M q) (e : Port 2 n) (k : Fin 2) :
    Hidden ν (e k) (fun z => C.view e z - q*M.mix (e 0) (e 1) z) := by
  intro f mf bf o
  have v : Moment (iid ν n) f (M.mix (e 0) (e 1))
      (∫ z, M.mix (e 0) (e 1) z * f z ∂iid ν n) :=
    ⟨integral_bdd_mul (M.mix_meas _ _) (M.mix_norm _ _) mf bf,rfl⟩
  exact ((C.replace e mf bf o v).minus (v.scale q)).changeValue (by ring)

end Minimum
end FinitePoissonSplitting
