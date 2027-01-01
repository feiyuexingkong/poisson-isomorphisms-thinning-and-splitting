module

public import LowPairBatch

@[expose] public section

/-! # Pair tests with one or both coordinates hidden -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {a b t r q R B : ℝ}
  {n m : ℕ} {i j : Fin n} {f : Tuple S n → ℝ} {U : Set (Cloud S)}
  [IsProbabilityMeasure ν]

lemma product_norm {u v : ℝ} (h : ‖u‖ ≤ 1) (k : ‖v‖ ≤ 1) : ‖u*v‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul h k (norm_nonneg _) zero_le_one).trans (by norm_num)

omit [MeasurableSpace S] in
lemma product_omits {g : Tuple S n → ℝ} (h : Omits i f) (k : Omits i g) :
    Omits i (fun z => f z*g z) :=
  fun z z' hz => congrArg₂ (· * ·) (h z z' hz) (k z z' hz)

namespace Region
variable (M : Region ν r)

lemma blue_red (ne : j ≠ i) (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1) (o : Omits i f)
    (w : Moment (iid ν n) f (M.red j) R) :
    Moment (iid ν n) f (fun z => M.blue i z * M.red j z) ((1-r)*R) := by
  have h := M.blue_hidden ((M.red_meas j).mul mf)
    (fun z => product_norm (M.red_norm j z) (bf z)) (product_omits (M.red_omits ne) o)
  exact h.assoc.changeValue (by simp only [Pi.mul_apply,w.value])

lemma red_blue (ne : j ≠ i) (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1) (o : Omits i f)
    (w : Moment (iid ν n) f (M.blue j) B) :
    Moment (iid ν n) f (fun z => M.red i z * M.blue j z) (r*B) := by
  have h := M.red_hidden ((M.blue_meas j).mul mf)
    (fun z => product_norm (M.blue_norm j z) (bf z)) (product_omits (M.blue_omits ne) o)
  exact h.assoc.changeValue (by simp only [Pi.mul_apply,w.value])

lemma mix_hidden (ne : j ≠ i) (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1) (o : Omits i f)
    (v : Moment (iid ν n) f (M.red j) R) (w : Moment (iid ν n) f (M.blue j) B) :
    Moment (iid ν n) f (M.mix i j) ((1-r)*R+r*B) :=
  ((M.blue_red ne mf bf o v).plus (M.red_blue ne mf bf o w)).changeWeight
    (fun _ => by rw [mix,mul_comm (M.red _ _)])

lemma mix_unseen [MeasurableEq S] (d : Port m n) (hu : MeasurableSet U)
    (u : ∀ k, d k ≠ i) (v : ∀ k, d k ≠ j) (ne : j ≠ i) :
    Moment (iid ν n) (fun z => score U (z ∘ d)) (M.mix i j)
      (2*r*(1-r)*base ν U m) := by
  have y : Moment (iid ν n) (fun z => score U (z ∘ d)) (M.blue j)
      (1*base ν U m - r*base ν U m) :=
    (constant_score d hu 1).minus (M.red_fresh d hu v)
  exact (M.mix_hidden ne ((score_meas hu).comp (proj_meas d)) (fun _ => score_bound _ _)
    (proj_omits d u) (M.red_fresh d hu v) y).changeValue (by ring)

end Region

namespace Contact

variable {M : Region ν r} (C : Contact M q)

lemma replace (e : Port 2 n) {k : Fin 2}
    (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1) (o : Omits (e k) f)
    (h : Moment (iid ν n) f (M.mix (e 0) (e 1)) R) :
    Moment (iid ν n) f (C.view e) (q*R) :=
  ⟨integral_bdd_mul (C.view_meas _) (C.view_norm _) mf bf,
    (C.hidden _ mf bf o).trans (congrArg (q*·) h.value)⟩

lemma hidden_left (e : Port 2 n)
    (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1) (o : Omits (e 0) f)
    (v : Moment (iid ν n) f (M.red (e 1)) R) (w : Moment (iid ν n) f (M.blue (e 1)) B) :
    Moment (iid ν n) f (C.view e) (q*((1-r)*R+r*B)) :=
  C.replace e mf bf o (M.mix_hidden (e.injective.ne (by decide)) mf bf o v w)

lemma hidden_right (e : Port 2 n)
    (mf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1) (o : Omits (e 1) f)
    (v : Moment (iid ν n) f (M.red (e 0)) R) (w : Moment (iid ν n) f (M.blue (e 0)) B) :
    Moment (iid ν n) f (C.view e) (q*((1-r)*R+r*B)) :=
  C.replace e mf bf o ((M.mix_hidden (e.injective.ne (by decide)) mf bf o v w).changeWeight
    fun z => M.mix_comm _ _ z)

lemma unseen [MeasurableEq S] (e : Port 2 n) (d : Port m n) (hu : MeasurableSet U)
    (u : ∀ k, d k ≠ e 0) (v : ∀ k, d k ≠ e 1) :
    Moment (iid ν n) (fun z => score U (z ∘ d)) (C.view e)
      (q*(2*r*(1-r)*base ν U m)) :=
  C.replace e ((score_meas hu).comp (proj_meas d)) (fun _ => score_bound _ _)
    (proj_omits d u) (M.mix_unseen d hu u v (e.injective.ne (by decide)))

end Contact

lemma Band.mixed_rate (s : Band a b t) :
    rho a b * (2*x a b*(1-x a b)) = frac a b := by
  change rho a b * (2*x a b*y a b) = _
  linarith [s.frac_eq]

lemma Band.pay_left (s : Band a b t) : 2*p a b*rho a b*x a b = w a b/y a b := by
  rw [eq_div_iff s.py.ne',← s.w_eq,← s.frac_eq]; ring

lemma Band.pay_right (s : Band a b t) : 2*p a b*rho a b*y a b = w a b/x a b := by
  rw [eq_div_iff s.px.ne',← s.w_eq,← s.frac_eq]; ring

end Minimum
end FinitePoissonSplitting
