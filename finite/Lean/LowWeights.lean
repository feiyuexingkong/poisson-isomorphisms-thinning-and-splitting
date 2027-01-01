module

public import LowMix

@[expose] public section

/-! # Balancing a two-point charge by two singleton corrections -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial Arms

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {a b t r : ℝ}
  {n m : ℕ} {U : Set (Cloud S)}
  {M : Region ν (x a b)}

namespace Region
variable (H : Region ν r)

def delta (i : Fin n) (z : Tuple S n) := H.red i z - r

lemma delta_meas (i : Fin n) : Measurable (H.delta i) :=
  (H.red_meas i).sub_const _

lemma delta_range (i : Fin n) (z : Tuple S n) : -r ≤ H.delta i z ∧ H.delta i z ≤ 1-r := by
  rw [delta]
  constructor <;> linarith [H.red_bounds i z]

lemma delta_perm (i j : Fin n) (z : Tuple S n) :
    (∑ π : Perm n, H.delta i (perm π z)) = ∑ π : Perm n, H.delta j (perm π z) := by
  have v := permutation_sum (Equiv.swap j i) (H.delta j) z
  have h (w : Tuple S n) : H.delta j (perm (Equiv.swap j i) w) = H.delta i w :=
    congrArg (fun k => H.delta k w) (Equiv.swap_apply_left j i)
  simpa only [h] using v

variable [MeasurableEq S] [IsProbabilityMeasure ν]

lemma delta_fresh (d : Port m n) (hu : MeasurableSet U) {i : Fin n} (o : ∀ j, d j ≠ i) :
    Moment (iid ν n) (fun z => score U (z ∘ d)) (H.delta i) 0 :=
  ((H.red_fresh _ hu o).minus (constant_score d hu r)).changeValue (by ring)

lemma delta_seen (d : Port 1 n) (hu : MeasurableSet U) :
    Moment (iid ν n) (fun z => score U (z ∘ d)) (H.delta (d 0)) (H.bias U) :=
  ((H.red_seen d hu).minus (constant_score d hu r)).changeValue (by ring)

end Region

namespace Contact

variable (C : Contact M (rho a b))

def levy (e : Port 2 n) (z : Tuple S n) := charge a b*(C.view e z-frac a b)

lemma levy_meas (e : Port 2 n) : Measurable (C.levy e) :=
  measurable_const.mul ((C.view_meas e).sub_const _)

lemma levy_bounds (s : Band a b t) (e : Port 2 n) (z : Tuple S n) :
    -gap a b ≤ C.levy e z ∧ C.levy e z ≤ 1/500 := by
  have v := C.view_bounds e z
  rw [levy,mul_sub,s.charge_eq]
  constructor
  · linarith [mul_nonneg s.charge_lo v.1,s.d_le_gap]
  · linarith [mul_le_mul_of_nonneg_left v.2 s.charge_lo,s.charge_hi,d_nonneg a b]

variable [MeasurableEq S] [IsProbabilityMeasure ν]

lemma levy_seen (e : Port 2 n) (hu : MeasurableSet U) :
    Moment (iid ν n) (fun z => score U (z ∘ e)) (C.levy e)
      (charge a b*C.bias (frac a b) U) :=
  (((C.seen e hu (frac a b)).minus (constant_score e hu (frac a b))).scale
    (charge a b)).changeValue (by ring)

lemma levy_unseen (s : Band a b t) (e : Port 2 n) (d : Port m n) (hu : MeasurableSet U)
    (h0 : ∀ j, d j ≠ e 0) (h1 : ∀ j, d j ≠ e 1) :
    Moment (iid ν n) (fun z => score U (z ∘ d)) (C.levy e) 0 := by
  have v := (C.unseen e d hu h0 h1).minus (constant_score d hu (frac a b))
  exact (v.scale (charge a b)).changeValue (by rw [← mul_assoc,s.mixed_rate]; ring)

omit [MeasurableEq S] [IsProbabilityMeasure ν] in
lemma levy_rate (s : Band a b t) (A B : ℝ) :
    charge a b * (rho a b * ((1-x a b) * (x a b*A+B) + x a b*((1-x a b)*A-B)) -
      frac a b*A) = tilt a b * B := by
  have v : rho a b * ((1-x a b) * (x a b*A+B) + x a b*((1-x a b)*A-B)) =
      frac a b*A + rho a b*(y a b-x a b)*B := by
    rw [← s.mixed_rate,y]
    ring
  rw [v,s.pair_tilt,tilt]
  linear_combination diff a b * B / 2 * s.charge_eq

lemma levy_right_hidden (s : Band a b t) (e : Port 2 n) (d : Port 1 n)
    (hu : MeasurableSet U) (eq : e 0 = d 0) (o : ∀ j, d j ≠ e 1) :
    Moment (iid ν n) (fun z => score U (z ∘ d)) (C.levy e)
      (tilt a b * M.bias U) := by
  have v := M.red_seen d hu
  have w := M.blue_seen d hu
  rw [← eq] at v w
  have l := C.hidden_right e ((score_meas hu).comp (proj_meas d))
    (fun _ => score_bound _ _) (proj_omits d o) v w
  exact ((l.minus (constant_score d hu (frac a b))).scale (charge a b)).changeValue
    (levy_rate s _ _)

lemma levy_left_hidden (s : Band a b t) (e : Port 2 n) (d : Port m n)
    (hu : MeasurableSet U) (o : ∀ j, d j ≠ e 0) :
    Moment (iid ν n) (fun z => score U (z ∘ d))
      (fun z => C.levy e z - tilt a b * M.delta (e 1) z) 0 := by
  let B := (∫ z, M.red (e 1) z * score U (z ∘ d) ∂iid ν n) - x a b*base ν U m
  have v : Moment (iid ν n) (fun z => score U (z ∘ d)) (M.red (e 1))
      (x a b*base ν U m+B) :=
    ⟨integral_bdd_mul (M.red_meas _) (M.red_norm _)
      ((score_meas hu).comp (proj_meas _)) (fun _ => score_bound _ _),by unfold B; ring⟩
  have w : Moment (iid ν n) (fun z => score U (z ∘ d)) (M.blue (e 1))
      ((1-x a b)*base ν U m-B) :=
    ((constant_score d hu 1).minus v).changeValue (by ring)
  have l := C.hidden_left e ((score_meas hu).comp (proj_meas d))
    (fun _ => score_bound _ _) (proj_omits d o) v w
  have k := ((l.minus (constant_score d hu (frac a b))).scale (charge a b)).changeValue
    (levy_rate s _ _)
  have u := (v.minus (constant_score d hu (x a b))).scale (tilt a b)
  exact (k.minus u).changeValue (by ring)

end Contact

end Minimum
end FinitePoissonSplitting
