module

public import RadiusPlan

@[expose] public section

/-! # Borel radius bound at geometric scales -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable [IsProbabilityMeasure ν]
namespace Plan
variable {t : CodeTable d} {Ψ : ProductMap d} {A : AbsMap d}
    (p : Plan μ ν t Ψ A) (pb : Plan ν ν t Ψ A)
    (P : Poisson volume r μ) (hr : 0 < r) (Q : Poisson volume b ν) (hb : 0 < b)
include p pb P hr Q hb

theorem dyadic :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 400*d ≤ (2:ℝ)^K →
      μ.real {x | ENNReal.ofReal (201*4^K) < radius Q (A ∘ Ψ) x} ≤ C / ((4:ℝ)^K)^d := by
  have := P.prob
  have := law_prob P
  have := law_prob Q
  obtain ⟨H,l,u⟩ := source_cost P hr
  obtain ⟨C,k,v⟩ := missed_cost Q hb
  have mp : MeasurePreserving (fun x => chart (Ψ x).2) μ (law ν) :=
    (chart_law Q hb).comp (measurePreserving_snd.comp p.first.mp)
  have s : ∀ᵐ x ∂ν, x ∈ {x | Ready ν t x ((A ∘ Ψ) x)} := pb.ready
  refine ⟨H+C,by positivity,fun K h => ?_⟩
  let R := (4:ℝ)^K
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have h' : 400*d ≤ R := h.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) K)
  let D := read ⁻¹' failedSource d R
  let E := (fun x => chart (Ψ x).2) ⁻¹' missed d K
  have f : μ.real {x | ENNReal.ofReal (201*4^K) < radius Q (A ∘ Ψ) x} ≤ μ.real (D ∪ E) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [p.shows,p.first.mp.quasiMeasurePreserving.ae p.stores,passing Q P hb s]
      with x j a m gap
    by_contra no
    have c := m _ (quantitative (K := K) (F := A ∘ Ψ) Q j a
      (fun h => no (Or.inl h)) (fun h => no (Or.inr h)))
    apply not_le_of_gt (show ENNReal.ofReal (201*4^K) < radius Q (A ∘ Ψ) x from gap)
    apply c.trans
    have b : 200*R + 1 ≤ 201*R := by linarith
    have e := ENNReal.ofReal_le_ofReal b
    unfold R at e
    rw [ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_one] at e
    rw [← ENNReal.ofReal_natCast]
    push_cast
    exact e
  rw [add_div]
  refine (f.trans (measureReal_union_le _ _)).trans (add_le_add ?_ ?_)
  · refine (pull_cost (site_decomposition P hr).mp _).trans ((u R h' (by linarith)).trans ?_)
    change H / (R^d)^2 ≤ H / R^d
    gcongr
    exact le_self_pow₀ (one_le_pow₀ hR) (by decide)
  exact (pull_cost mp _).trans (v K h)

end Plan

end UniversalPoisson.Local
