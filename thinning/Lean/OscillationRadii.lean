module

public import OscillationBounds
public import RightCluster
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
# Changes of variable at the right endpoint
-/
open Filter Set
open scoped Topology
noncomputable section
namespace EquivariantThinning
namespace TV

variable {τ x : ℝ}

lemma right_small {ε : ℝ} (h : 0 < ε) : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x < ε :=
  (nhdsGT_basis _).eventually_iff.mpr ⟨ε,h,fun _ hx => hx⟩

lemma right_map {f : ℝ → ℝ} (hc : ContinuousAt f 0) (hz : f 0 = 0)
    (hp : ∀ x ∈ Ioo 0 (1/2), 0 < f x) :
    Tendsto f (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [hz] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [right_small (by norm_num : (0:ℝ) < 1/2)] with x hx
    exact hp x hx

def smaller (τ x : ℝ) := x / (τ/2)
def larger (τ x : ℝ) := x / (x+τ/2)

lemma radius_right (ht : 0 < τ) :
    Tendsto (radius τ) (𝓝[>] 0) (𝓝[>] 0) := by
  unfold radius
  refine right_map (by fun_prop) (by simp) (fun x hx => ?_)
  exact div_pos (mul_pos ht hx.1) (by norm_num)

lemma inflated_right (ht : 0 < τ) :
    Tendsto (inflated τ) (𝓝[>] 0) (𝓝[>] 0) := by
  refine right_map ?_ (by simp [inflated,radius]) (fun x hx => ?_)
  · unfold inflated radius
    fun_prop (disch := norm_num)
  · exact div_pos (div_pos (mul_pos ht hx.1) (by norm_num)) (by linarith [hx.2])

lemma smaller_right (ht : 0 < τ) :
    Tendsto (smaller τ) (𝓝[>] 0) (𝓝[>] 0) := by
  unfold smaller
  exact right_map (by fun_prop) (by simp) fun _ hx => div_pos hx.1 (by positivity)

lemma larger_right (ht : 0 < τ) :
    Tendsto (larger τ) (𝓝[>] 0) (𝓝[>] 0) := by
  unfold larger
  exact right_map (by fun_prop (disch := positivity)) (by simp)
    fun _ hx => div_pos hx.1 (add_pos hx.1 (by positivity))

lemma radius_smaller (ht : 0 < τ) (x : ℝ) : radius τ (smaller τ x) = x := by
  unfold radius smaller
  field_simp

lemma inflated_larger (ht : 0 < τ) (hx : 0 < x) : inflated τ (larger τ x) = x := by
  have h : 0 < 1 - x/(x+τ/2) := sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (lt_add_of_pos_right _ (by positivity)))
  unfold inflated larger radius
  rw [div_eq_iff h.ne']
  field_simp
  ring

end TV
end EquivariantThinning
