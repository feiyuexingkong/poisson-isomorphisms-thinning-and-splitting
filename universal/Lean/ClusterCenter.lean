module

public import ClusterShape

@[expose] public section

/-! # The center five units from the first vertex -/
open MeasureTheory Set Function Metric Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace UniversalPoisson.Clusters
open Frames

variable {d : ℕ}

abbrev arms (d : ℕ) := max d 2
abbrev Vertex (d : ℕ) := Fin (arms d + 1)
abbrev Tuple (d : ℕ) := Vertex d → Space d

def idx (i : Fin d) : Vertex d := (i.castLE (le_max_left d 2)).succ

def edges (p : Tuple d) : Vectors d := fun i => p (idx i) - p 0

theorem edges_cont : Continuous (edges (d := d)) :=
  continuous_pi fun i => (continuous_apply (idx i)).sub (continuous_apply _)

theorem edges_map (g : Space d ≃ᵢ Space d) (p : Tuple d) :
    edges (g ∘ p) = linear g ∘ edges p :=
  funext fun _ => difference g _ _

structure Good (p : Tuple d) : Prop where
  shape : Shape p
  ind : LinearIndependent ℝ (edges p)

theorem good_open : IsOpen {p : Tuple d | Good p} := by
  have e : {p : Tuple d | Good p} = {p | Shape p} ∩ edges ⁻¹' {v | LinearIndependent ℝ v} :=
    Set.ext fun _ => ⟨fun h => ⟨h.shape,h.ind⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [e]
  exact shape_open.inter (isOpen_setOfPred_linearIndependent.preimage edges_cont)

theorem Good.image {p : Tuple d} (s : Good p) (g : Space d ≃ᵢ Space d) : Good (g ∘ p) := by
  refine ⟨s.shape.image g,?_⟩
  rw [edges_map]
  exact s.ind.map' (linear g).toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr (linear g).injective)

variable [NeZero d]

def direction (p : Tuple d) : Space d := ‖edges p 0‖⁻¹ • edges p 0

def center (p : Tuple d) : Space d := p 0 + (5 : ℝ) • direction p

theorem direction_unit {p : Tuple d} (h : Good p) : ‖direction p‖ = 1 := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h.ind.ne_zero 0))]

theorem center_dist {p : Tuple d} (h : Good p) : dist (center p) (p 0) = 5 := by
  rw [dist_eq_norm,center,add_sub_cancel_left,norm_smul,direction_unit h]
  norm_num

theorem center_image (g : Space d ≃ᵢ Space d) (p : Tuple d) :
    center (g ∘ p) = g (center p) := by
  rw [center,center,affine,direction,direction,edges_map,comp_apply,comp_apply,
    (linear g).norm_map,map_smul,map_smul]

theorem center_cont {p : Tuple d} (h : Good p) : ContinuousAt center p := by
  have m : Continuous (fun q : Tuple d => edges q 0) := (continuous_apply 0).comp edges_cont
  exact (continuous_apply _).continuousAt.add ((show ContinuousAt (fun _ : Tuple d => (5 : ℝ)) p from continuousAt_const).smul
    ((m.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr (h.ind.ne_zero 0))).smul m.continuousAt))

theorem center_meas : Measurable (center (d := d)) := by
  have m : Measurable (fun q : Tuple d => edges q 0) :=
    (measurable_pi_apply 0).comp edges_cont.measurable
  exact (measurable_pi_apply 0).add ((show Measurable (fun _ : Tuple d => (5 : ℝ)) from measurable_const).smul (m.norm.inv.smul m))

theorem first {p : Tuple d} (h : Good p) :
    basis (d := d) ⟨edges p,h.ind⟩ 0 = direction p := by
  have e : Finset.Iio (0 : Fin d) = ∅ := Finset.eq_empty_of_forall_notMem
    fun i hi => (Fin.not_lt_zero i) (Finset.mem_Iio.mp hi)
  have h0 : gramSchmidt ℝ (edges p) 0 = edges p 0 := by rw [gram_eq,e]; simp
  rw [basis_eq]
  simp only [gramSchmidtNormed,h0,RCLike.ofReal_real_eq_id,id_eq,direction]

end UniversalPoisson.Clusters
