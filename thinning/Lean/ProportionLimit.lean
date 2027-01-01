module

public import WidthLimits

@[expose] public section

/-!
# Length limit and the single interval above the transition
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

open Large
open scoped Topology

variable {N : ℕ → ℕ} {A : ℕ → ℝ} {x : ℝ}

def MergedLimit (N : ℕ → ℕ) (A : ℕ → ℝ) :=
  (∀ᶠ i in atTop, initial (N i) (A i) ⊆ menu (N i) (A i)) ∧
    Tendsto (fun i => volume.real (initial (N i) (A i)) / U (A i)) atTop (𝓝 1)

lemma full_limit (hm : Tendsto N atTop atTop) (ha : Tendsto A atTop (𝓝[>] 0))
    (h : ∀ᶠ i in atTop, 1 ≤ innerWidth (N i) (A i)) :
    Tendsto (fun i => proportion (N i) (A i)) atTop (𝓝 1) ∧ MergedLimit N A := by
  have v := (eventual_regime hm ha).and h
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (left_limit hm ha)
    tendsto_const_nhds ?_ (v.mono fun _ e => e.1.upper_one),
    v.mono (fun _ e => (e.1.initial_length e.2).1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (left_limit hm ha) tendsto_const_nhds
      (v.mono fun _ e => (e.1.initial_length e.2).2.1)
      (v.mono fun _ e => (e.1.initial_length e.2).2.2)⟩
  filter_upwards [v] with i e
  have t := e.1.sandwich.1
  rwa [min_eq_left e.2,mul_one] at t

/-- Theorem 10.2 for finite limits of the product, including zero and the transition. -/
theorem finite_limit (hm : Tendsto N atTop atTop) (ha : Tendsto A atTop (𝓝[>] 0))
    (hx : Tendsto (fun i => N i * A i) atTop (𝓝 x)) :
    Tendsto (fun i => proportion (N i) (A i)) atTop (𝓝 (min 1 (1/2+x/6))) ∧
      (3 < x → MergedLimit N A) := by
  have v := inner_limit hm ha hx
  have w := outer_limit hm ha hx
  have d := tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))
  have l := (left_limit hm ha).mul (d.min v)
  have u := (right_limit hm ha).mul (d.min w)
  rw [one_mul] at l u
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    ((eventual_regime hm ha).mono fun _ e => e.sandwich.1)
    ((eventual_regime hm ha).mono fun _ e => e.sandwich.2),fun h => ?_⟩
  exact (full_limit hm ha ((v.eventually_const_lt (show 1 < 1/2+x/6 by linarith only [h])).mono
    (fun _ t => t.le))).2

/-- Theorem 10.2 when the product tends to positive infinity. -/
theorem infinite_limit (hm : Tendsto N atTop atTop) (ha : Tendsto A atTop (𝓝[>] 0))
    (hx : Tendsto (fun i => N i * A i) atTop atTop) :
    Tendsto (fun i => proportion (N i) (A i)) atTop (𝓝 1) ∧ MergedLimit N A := by
  have d := hx.atTop_mul_pos (by norm_num : (0:ℝ) < 1/6) (slots_limit hm ha)
  apply full_limit hm ha
  filter_upwards [eventual_regime hm ha,d.eventually (eventually_ge_atTop 1)] with i e t
  rw [e.inner_formula]
  exact le_trans t (le_add_of_nonneg_left (by norm_num))

end Tori.Circles
end EquivariantThinning
