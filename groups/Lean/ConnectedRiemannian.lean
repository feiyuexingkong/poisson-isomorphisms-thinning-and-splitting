module

public import Riemannian

@[expose] public section

/-!
# The connected smooth Riemannian statement in the extended metric API
-/

open Metric Set Bundle Manifold Module
open scoped ContDiff

noncomputable section
namespace Homogeneous

variable {M : Type*} [EMetricSpace M] [ConnectedSpace M]

lemma connected_edist (x y : M) : edist x y ≠ ⊤ := by
  rw [edist_comm,← lt_top_iff_ne_top,← mem_eball]
  have e : eball x ⊤ = univ :=
    isClopen_eball_top.eq_univ ⟨x,by simp⟩
  rw [e]
  exact mem_univ _

/-- No completeness, properness, or finiteness of the extended path
metric is assumed. Connectedness supplies the ordinary metric. -/
theorem riemannian_connected [MeasurableSpace M] [BorelSpace M] [NoncompactSpace M]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
    [h : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) M]
    (o : M) (trans : ∀ x, ∃ g : M ≃ᵢ M, g o = x) :
    let _ : MetricSpace M := EMetricSpace.toMetricSpace connected_edist
    FullConclusions (metricVolume (finrank ℝ E) M) o := by
  let _ : MetricSpace M := EMetricSpace.toMetricSpace connected_edist
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x) := by
    obtain ⟨g,hg,e⟩ := h.exists_contMDiff
    exact ⟨g,hg.continuous,e⟩
  exact riemannian E o trans

end Homogeneous
