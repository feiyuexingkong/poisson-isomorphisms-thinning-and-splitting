module

public import Translate

@[expose] public section

/-! # Extension from a centered test to every bounded output restriction -/
open Set Metric Bornology Filter Function MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace UniversalPoisson
open Config
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {η : Measure E} [η.IsAddLeftInvariant] {r s : ℝ≥0} {μ ν : Measure (Config E)}
  {F : Config E → Config E}

namespace Poisson

variable (P : Poisson η r μ) (Q : Poisson η s ν)
include P Q

theorem stable_ball (hs : 0 < s) (f : Centered μ F)
    (e : Commuting μ F) (e' : Commuting ν F) (a : E) :
    (Q.windows 0).Stable μ (cut (ball a 1) ∘ F) := by
  have := Q.prob
  let W := Q.windows 0
  have hc := (P.stationary (-a)).quasiMeasurePreserving.ae f
  have ht : ∀ᵐ z ∂μ.prod ν, ∀ n,
      F (translate (-a) (W.splice n z)) = translate (-a) (F (W.splice n z)) :=
    ae_all_iff.mpr fun n => (W.splice_ac (P.local_ac Q hs 0) n).ae (e' (-a))
  have he : ∀ᵐ z ∂μ.prod ν,
      F (translate (-a) z.1) = translate (-a) (F z.1) :=
    Measure.quasiMeasurePreserving_fst.ae (e (-a))
  have hx : ∀ᵐ z ∂μ.prod ν, ReadsAt
      (fun n : ℕ => cut (ball 0 (n:ℝ))) (cut (ball 0 1) ∘ F) (translate (-a) z.1) :=
    Measure.quasiMeasurePreserving_fst.ae hc
  filter_upwards [hx, ht, he] with z hz hr hu
  obtain ⟨k,hk⟩ := hz
  obtain ⟨l,hl⟩ := translate_reads (-a) (B := ball 0 (k:ℝ)) isBounded_ball z.1
  filter_upwards [eventually_ge_atTop l] with n hn
  have hw := hk (translate (-a) (W.splice n z))
    (hl _ (W.agree n l hn z.1 z.2))
  simp only [comp_apply, hr, hu] at hw
  exact untranslate_unit hw

variable [ProperSpace E]
theorem stable_cut (hs : 0 < s) (f : Centered μ F)
    (e : Commuting μ F) (e' : Commuting ν F) {C : Set E} (bc : IsBounded C) :
    (Q.windows 0).Stable μ (cut C ∘ F) := by
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0:E)).mp bc
  obtain ⟨S,hS⟩ := (isCompact_closedBall (0:E) r).elim_finite_subcover
    (fun a : E => ball a 1) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self zero_lt_one⟩)
  let W := Q.windows 0
  let p := fun (a : E) (z : Config E × Config E) (n : ℕ) =>
    cut (ball a 1) (F (W.splice n z)) = cut (ball a 1) (F z.1)
  have ha : ∀ᵐ z ∂μ.prod ν, ∀ a ∈ S, ∀ᶠ n in atTop, p a z n :=
    S.eventually_all.mpr fun a _ => P.stable_ball Q hs f e e' a
  filter_upwards [ha] with z hz
  have hh : ∀ᶠ n in atTop, ∀ a ∈ S, p a z n := S.eventually_all.mpr hz
  filter_upwards [hh] with n hn
  refine eq_cut fun u hu => ?_
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hS (hr hu))
  obtain ⟨ham,hua⟩ := mem_iUnion.mp ha
  exact eq_on (hn a ham) hua

end Poisson
end UniversalPoisson
