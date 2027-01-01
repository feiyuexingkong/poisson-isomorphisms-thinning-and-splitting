module

public import LowSupport

@[expose] public section

/-! # A measurable red region and its singleton tests -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {k f g : Ω → ℝ} {u : ℝ}

lemma Moment.changeWeight (v : Moment μ f g u) (h : ∀ w, g w = k w) :
    Moment μ f k u := (funext h : g = k) ▸ v

lemma Moment.assoc (h : Moment μ (fun w => k w * f w) g u) :
    Moment μ f (fun w => g w * k w) u := by
  constructor
  · simpa only [mul_assoc] using h.integrable
  · simpa only [mul_assoc] using h.value

end Trial
namespace Minimum
open Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n m : ℕ}
  {r : ℝ} {i j : Fin n} {f : Tuple S n → ℝ} {U : Set (Cloud S)}

structure Region (ν : Measure S) (r : ℝ) where
  E : Set (Tuple S 1)
  meas : MeasurableSet E
  mass : ∫ z, hit E z ∂iid ν 1 = r

def dotPort (i : Fin n) : Port 1 n := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩

namespace Region
variable (M : Region ν r)

def red (i : Fin n) (z : Tuple S n) := hit M.E (z ∘ dotPort i)
def blue (i : Fin n) (z : Tuple S n) := 1 - M.red i z
def mix (i j : Fin n) (z : Tuple S n) :=
  M.blue i z * M.red j z + M.blue j z * M.red i z

def bias (U : Set (Cloud S)) :=
  (∫ z, hit M.E z * score U z ∂iid ν 1) - r * base ν U 1

lemma red_values (i : Fin n) (z : Tuple S n) : M.red i z = 0 ∨ M.red i z = 1 := by
  by_cases h : z ∘ dotPort i ∈ M.E <;> simp [red,hit,h]

lemma red_meas (i : Fin n) : Measurable (M.red i) :=
  (hit_meas M.meas).comp (proj_meas _)

lemma blue_meas (i : Fin n) : Measurable (M.blue i) :=
  measurable_const.sub (M.red_meas _)

lemma mix_meas (i j : Fin n) : Measurable (M.mix i j) :=
  ((M.blue_meas _).mul (M.red_meas _)).add ((M.blue_meas _).mul (M.red_meas _))

lemma red_bounds (i : Fin n) (z : Tuple S n) : 0 ≤ M.red i z ∧ M.red i z ≤ 1 :=
  hit_bounds _ _

lemma blue_bounds (i : Fin n) (z : Tuple S n) : 0 ≤ M.blue i z ∧ M.blue i z ≤ 1 := by
  rw [blue]
  constructor <;> linarith [M.red_bounds i z]

lemma mix_values (i j : Fin n) (z : Tuple S n) : M.mix i j z = 0 ∨ M.mix i j z = 1 := by
  rcases M.red_values i z with a|a <;> rcases M.red_values j z with b|b <;>
    norm_num [mix,blue,a,b]

lemma mix_bounds (i j : Fin n) (z : Tuple S n) : 0 ≤ M.mix i j z ∧ M.mix i j z ≤ 1 := by
  rcases M.mix_values i j z with h|h <;> rw [h] <;> norm_num

lemma red_norm (i : Fin n) (z : Tuple S n) : ‖M.red i z‖ ≤ 1 := hit_norm _ _

lemma blue_norm (i : Fin n) (z : Tuple S n) : ‖M.blue i z‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (M.blue_bounds _ _).1]
  exact (M.blue_bounds _ _).2

lemma mix_norm (i j : Fin n) (z : Tuple S n) : ‖M.mix i j z‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (M.mix_bounds _ _ _).1]
  exact (M.mix_bounds _ _ _).2

lemma red_omits (ne : i ≠ j) : Omits j (M.red i) :=
  proj_omits (dotPort i) (fun _ => ne)

lemma blue_omits (ne : i ≠ j) : Omits j (M.blue i) :=
  fun z z' hz => congrArg (1 - ·) (M.red_omits ne z z' hz)

lemma red_perm (π : Perm n) (z : Tuple S n) (i : Fin n) :
    M.red i (perm π z) = M.red (π i) z := rfl

lemma mix_comm (i j : Fin n) (z : Tuple S n) : M.mix i j z = M.mix j i z := add_comm _ _

lemma mix_perm (π : Perm 2) (z : Tuple S 2) :
    M.mix 0 1 (perm π z) = M.mix 0 1 z := by
  have v : π 0 ≠ π 1 := π.injective.ne (by decide)
  change M.mix (π 0) (π 1) z = _
  rcases (by omega : π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) with ⟨u,w⟩|⟨u,w⟩
  · rw [u,w]
  · rw [u,w,M.mix_comm]

variable [IsProbabilityMeasure ν]

lemma red_mean (i : Fin n) (z : Tuple S n) : freshMean ν (M.red i) i z = r := by
  have e (w : Tuple S n) : M.red i (firstFresh i (z,w)) = hit M.E (w ∘ dotPort i) := by
    apply congrArg (hit M.E)
    funext j
    exact fresh_eq i z w
  unfold freshMean
  simp_rw [e]
  rw [Correction.proj_integral (dotPort i) (hit_meas M.meas),M.mass]

lemma red_hidden (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1) (of' : Omits i f) :
    Moment (iid ν n) f (M.red i) (r * ∫ z, f z ∂iid ν n) := by
  refine ⟨integral_bdd_mul (M.red_meas i) (M.red_norm i) mf bf,?_⟩
  rw [freshMean_integral (M.red_meas i) (M.red_norm i) mf bf of']
  simp only [M.red_mean,integral_const_mul]

lemma blue_hidden (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1) (of' : Omits i f) :
    Moment (iid ν n) f (M.blue i) ((1-r) * ∫ z, f z ∂iid ν n) := by
  have v := M.red_hidden mf bf of'
  refine ⟨integral_bdd_mul (M.blue_meas i) (M.blue_norm i) mf bf,?_⟩
  simp only [blue,sub_mul,one_mul]
  rw [integral_sub (EquivariantThinning.Boxes.int_bdd mf bf) v.integrable,v.value]

variable [MeasurableEq S]

lemma red_seen (d : Port 1 n) (hu : MeasurableSet U) :
    Moment (iid ν n) (fun z => score U (z ∘ d)) (M.red (d 0))
      (r * base ν U 1 + M.bias U) := by
  have e : dotPort (d 0) = d := by ext1 j; exact congrArg d (Subsingleton.elim _ _)
  refine ⟨integral_bdd_mul (M.red_meas _) (M.red_norm _)
    ((score_meas hu).comp (proj_meas _)) (fun _ => score_bound _ _),?_⟩
  unfold red
  rw [e]
  have q := Correction.proj_integral (ν := ν) d ((hit_meas M.meas).mul (score_meas hu))
  exact q.trans (by simp only [Pi.mul_apply,bias]; ring)

lemma blue_seen (d : Port 1 n) (hu : MeasurableSet U) :
    Moment (iid ν n) (fun z => score U (z ∘ d)) (M.blue (d 0))
      ((1-r) * base ν U 1 - M.bias U) :=
  ((constant_score d hu 1).minus (M.red_seen d hu)).changeValue (by ring)

lemma red_fresh (d : Port m n) (hu : MeasurableSet U) (o : ∀ j, d j ≠ i) :
    Moment (iid ν n) (fun z => score U (z ∘ d)) (M.red i) (r * base ν U m) := by
  have v := M.red_hidden ((score_meas hu).comp (proj_meas d)) (fun _ => score_bound _ _)
    (proj_omits d o)
  exact v.changeValue (congrArg (r*·) (Correction.proj_integral d (score_meas hu)))

end Region
end Minimum
end FinitePoissonSplitting
