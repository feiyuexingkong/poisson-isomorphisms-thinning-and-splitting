module

public import PathBounds

@[expose] public section

/-!
# Tangent-normalized charts and sharp derivative estimates
-/

open Bundle Bornology Set MeasureTheory Manifold Filter Metric TopologicalSpace
open scoped ENNReal NNReal ContDiff Topology

noncomputable section
namespace Homogeneous

variable {M : Type*} [MetricSpace M]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]

namespace TangentChart

local notation "IM" => 𝓘(ℝ,E)
local notation "V" => TangentSpace IM

variable (E)

def linear (o : M) : E →L[ℝ] V o := (trivializationAt E V o).symmL ℝ o
def back (o : M) : V o →L[ℝ] E := (trivializationAt E V o).continuousLinearMapAt ℝ o

def front (o : M) : M → V o := linear E o ∘ extChartAt IM o
def reverse (o : M) : V o → M := (extChartAt IM o).symm ∘ back E o

lemma lb (o : M) (z : V o) : linear E o (back E o z) = z :=
  Trivialization.symmL_continuousLinearMapAt (trivializationAt E V o)
    (FiberBundle.mem_baseSet_trivializationAt' o) z

lemma bl (o : M) (z : E) : back E o (linear E o z) = z :=
  Trivialization.continuousLinearMapAt_symmL (trivializationAt E V o)
    (FiberBundle.mem_baseSet_trivializationAt' o) z

lemma left (o x : M) (hx : x ∈ (chartAt E o).source) : reverse E o (front E o x) = x := by
  unfold reverse front
  rw [Function.comp_apply,Function.comp_apply,bl]
  exact (extChartAt IM o).left_inv (by simpa using hx)

lemma right (o : M) (z : V o) (hz : back E o z ∈ (extChartAt IM o).target) :
    front E o (reverse E o z) = z := by
  unfold reverse front
  rw [Function.comp_apply,Function.comp_apply,(extChartAt IM o).right_inv hz,lb]

variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]

set_option backward.isDefEq.respectTransparency false in
lemma front_bound (o : M) :
    ∀ᶠ x in 𝓝 o, ContMDiffAt IM 𝓘(ℝ,V o) 1 (front E o) x ∧
      ∀ v, ‖(mfderiv IM 𝓘(ℝ,V o) (front E o) x) v‖ ≤ D * ‖v‖ := by
  filter_upwards [eventually_norm_symmL_trivializationAt_self_comp_lt E V o one_lt_D,
    chart_source_mem_nhds E o] with x h hx
  have m : ContMDiffAt IM IM 1 (extChartAt IM o) x :=
    contMDiffOn_extChartAt.contMDiffAt ((chartAt E o).open_source.mem_nhds hx)
  have l : ContMDiffAt IM 𝓘(ℝ,V o) 1 (linear E o) (extChartAt IM o x) :=
    contMDiffAt_iff_contDiffAt.mpr (linear E o).contDiff.contDiffAt
  refine ⟨l.comp _ m,?_⟩
  intro v
  unfold front
  rw [mfderiv_comp _ (l.mdifferentiableAt one_ne_zero) (m.mdifferentiableAt one_ne_zero),
    mfderiv_eq_fderiv,ContinuousLinearMap.fderiv,norm_tangentSpace_vectorSpace]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hx] at h
  exact ContinuousLinearMap.le_of_opNorm_le _ h.le v


lemma forward_smooth (o : M) : ContinuousAt (front E o) o :=
  (front_bound E o).self_of_nhds.1.continuousAt

omit [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)] in
lemma inner_target (o : M) :
    ∀ᶠ z in 𝓝 (front E o o), back E o z ∈ (extChartAt IM o).target := by
  apply (back E o).continuous.continuousAt.preimage_mem_nhds
  unfold front
  rw [Function.comp_apply,bl]
  exact extChartAt_target_mem_nhds (I:=IM) o

set_option backward.isDefEq.respectTransparency false in
lemma reverse_prebound (o : M) :
    ∀ᶠ x in 𝓝 o, ContMDiffAt 𝓘(ℝ,V o) IM 1 (reverse E o) (front E o x) ∧
      ∀ v, ‖(mfderiv 𝓘(ℝ,V o) IM (reverse E o) (front E o x)) v‖ ≤ D * ‖v‖ := by
  filter_upwards [eventually_norm_symmL_trivializationAt_comp_self_lt E V o one_lt_D,
    chart_source_mem_nhds E o] with x h hx
  have target : (extChartAt IM o).target ∈ 𝓝 (extChartAt IM o x) := by
    simpa using (extChartAt_target_mem_nhdsWithin' (I:=IM) (x:=o) (y:=x) (by simpa using hx))
  have m : ContMDiffAt IM IM 1 (extChartAt IM o).symm (back E o (front E o x)) := by
    unfold front
    rw [Function.comp_apply,bl]
    exact (contMDiffOn_extChartAt_symm o).contMDiffAt target
  have l : ContMDiffAt 𝓘(ℝ,V o) IM 1 (back E o) (front E o x) :=
    contMDiffAt_iff_contDiffAt.mpr (back E o).contDiff.contDiffAt
  refine ⟨m.comp _ l,?_⟩
  intro v
  unfold reverse
  rw [mfderiv_comp _ (m.mdifferentiableAt one_ne_zero) (l.mdifferentiableAt one_ne_zero),
    mfderiv_eq_fderiv,ContinuousLinearMap.fderiv,norm_tangentSpace_vectorSpace (v:=v)]
  rw [TangentBundle.symmL_trivializationAt hx] at h
  have A : (extChartAt IM o).symm (extChartAt IM o x) = x :=
    (extChartAt IM o).left_inv (by simpa using hx)
  have hh := ContinuousLinearMap.le_of_opNorm_le _ h.le (NormedSpace.fromTangentSpace _ v)
  have eq : range (IM : E → E) = univ := by simp
  simp only [eq,mfderivWithin_univ] at hh
  let u := NormedSpace.fromTangentSpace _ v
  let P := fun y : E => ‖(mfderiv IM IM (extChartAt IM o).symm y)
    ((NormedSpace.fromTangentSpace y).symm (back E o u))‖ ≤ D * ‖u‖
  change P (back E o (front E o x))
  rw [show back E o (front E o x) = extChartAt IM o x from bl _ _ _]
  unfold P
  convert! hh using 2
  congr


lemma reverse_bound (o : M) :
    ∀ᶠ z in 𝓝 (front E o o), ContMDiffAt 𝓘(ℝ,V o) IM 1 (reverse E o) z ∧
      ∀ v, ‖(mfderiv 𝓘(ℝ,V o) IM (reverse E o) z) v‖ ≤ D * ‖v‖ := by
  have c : ContinuousAt (reverse E o) (front E o o) :=
    (reverse_prebound E o).self_of_nhds.1.continuousAt
  have t : Tendsto (reverse E o) (𝓝 (front E o o)) (𝓝 o) := by
    simpa only [ContinuousAt,left E o o (mem_chart_source E o)] using c
  filter_upwards [t.eventually (reverse_prebound E o),inner_target E o] with z h hz
  let P := fun w : V o => ContMDiffAt 𝓘(ℝ,V o) IM 1 (reverse E o) w ∧
    ∀ v, ‖(mfderiv 𝓘(ℝ,V o) IM (reverse E o) w) v‖ ≤ D * ‖v‖
  exact Eq.mp (congrArg P (right E o z hz)) h

end TangentChart
end Homogeneous
