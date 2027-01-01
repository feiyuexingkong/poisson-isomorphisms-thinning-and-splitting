module

public import TangentModel
public import MetricVolume
public import HomogeneousIso
public import IndependentPartition

@[expose] public section

/-!
# Marked splitting and both Poisson isomorphisms on homogeneous Riemannian manifolds
-/

open Metric Set Function MeasureTheory Module Filter TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section
namespace Homogeneous

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

open UniversalPoisson Bundle Manifold

/-- The two assertions of the Riemannian corollary include the
geodesic case of both coding-radius conclusions. -/
def FullConclusions (η : Measure M) (o : M) : Prop :=
  ProperSpace M ∧ Geodesic M ∧
  IsFiniteMeasureOnCompacts η ∧ η.IsOpenPosMeasure ∧ NullSingletonClass η ∧
  (∀ a : ℝ≥0, ∃ μ : Measure (Config M), Poisson η a μ) ∧
  ∃ S : Scene η, S.o = o ∧ S.moves = univ ∧ Nonempty (FrameFamily S) ∧
    (∀ a b : ℝ≥0, 0 < a → 0 < b → ∃ Y Z, MarkedPair S a b Y Z) ∧
    (∀ b : ℝ≥0, 0 < b → ∃ f g, ProductIso S b f g) ∧
    (∀ a b : ℝ≥0, 0 < a → 0 < b → ∃ f g, IntensityIso S a b f g)

variable [NoncompactSpace M]

theorem model_conclusions [ProperSpace M] (o : M)
    (trans : ∀ x, ∃ g : M ≃ᵢ M, g o = x)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (geo : Geodesic M) {r : ℝ} (hr : 0 < r) (models : ∀ x : M, Nonempty (ModelAt V x r)) :
    FullConclusions (metricVolume (finrank ℝ V) M) o := by
  let η := metricVolume (finrank ℝ V) M
  have : Nonempty M := ⟨o⟩
  obtain ⟨z,hz⟩ := distant o 0
  have : Nontrivial M := ⟨o,z,dist_pos.mp hz⟩
  obtain ⟨fi,pos,null⟩ := metric_volume_properties geo models hr
  let S : Scene η := ⟨o,univ,fun _ _ => mem_univ _,fun x => by
    obtain ⟨g,hg⟩ := trans x
    exact ⟨g,mem_univ _,hg⟩,fun g _ => volume_invariant _ g⟩
  obtain ⟨F⟩ := full_frames S rfl geo models hr
  exact ⟨inferInstance,geo,fi,pos,null,fun a => poisson_exists o a,S,rfl,rfl,⟨F⟩,
    fun _ _ ha hb => homogeneous F ha hb,fun _ hb => (iso F hb).1,
    fun _ _ ha hb => (iso F hb).2 _ ha⟩

/-- The boundaryless model is finite dimensional. The Riemannian
distance is the given (finite) metric, and homogeneity is transitivity
of its full isometry group. Continuity of the metric tensor suffices. -/
theorem riemannian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) M]
    (o : M) (trans : ∀ x, ∃ g : M ≃ᵢ M, g o = x) :
    FullConclusions (metricVolume (finrank ℝ E) M) o := by
  have := TangentChart.proper E o trans
  have geo := geodesic_of_proper (riemannian_step (M:=M) (E:=E))
  obtain ⟨r,hr,mods⟩ := TangentChart.model E o trans
  let e := (trivializationAt E (TangentSpace 𝓘(ℝ,E)) o).continuousLinearEquivAt ℝ o
    (FiberBundle.mem_baseSet_trivializationAt' o)
  have := FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  rw [← e.toLinearEquiv.finrank_eq]
  exact model_conclusions o trans geo hr mods

end Homogeneous
