module

public import WindowExtension
public import ExtremeMeans

@[expose] public section

/-!
# No finitary inverse and conditional ambiguity

Here the input laws are point processes on a proper normed additive group.
It suffices to commute almost surely with each translation. The centered
coding radius may depend on the input. The decoder need only recover
the input on the open unit ball.
-/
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

omit [BorelSpace E] [η.IsAddLeftInvariant] in
theorem distinct (hrs : r ≠ s) {A : Set E} (ha : MeasurableSet A)
    (ba : IsBounded A) (pa : 0 < η A) :
    μ (miss A) ≠ ν (miss A) := by
  rw [P.avoid ha ba, Q.avoid ha ba]
  intro h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,Real.exp_eq_exp] at he
  have hp := ENNReal.toReal_pos pa.ne' (P.finite _ ba)
  have eq := mul_right_cancel₀ hp.ne' he
  exact hrs (NNReal.eq (neg_injective eq))

variable [ProperSpace E]

theorem joint_ac (hs : 0 < s) (mf : Measurable F) (f : Centered μ F)
    (e : Commuting μ F) (e' : Commuting ν F)
    {A C : Set E} (ha : MeasurableSet A) (ba : IsBounded A)
    (hc : MeasurableSet C) (bc : IsBounded C) :
    μ.map (fun x => (cut A x, cut C (F x))) ≪ ν.map (fun x => (cut A x, cut C (F x))) := by
  have := Q.prob
  have hf := P.stable_cut Q hs f e e' bc
  have hb : (Q.windows 0).Stable μ (cut A) :=
    (Q.windows 0).stable_of_reads (Eventually.of_forall (cut_reads 0 ba))
  exact (hb.pair hf).map_ac (P.local_ac Q hs 0)
    ((measurable_cut ha).prodMk ((measurable_cut hc).comp mf))

/-- First part of the obstruction. The inverse is only assumed correct
and finitary at the second law. -/
theorem no_inverse (hs : 0 < s) (hrs : r ≠ s)
    (pos : 0 < η (ball 0 1)) (mf : Measurable F) (f : Centered μ F)
    (e : Commuting μ F) (e' : Commuting ν F)
    (same : μ.map F = ν.map F)
    {G : Config E → Config E} (mg : Measurable G)
    (hg : Centered (ν.map F) G)
    (inv : ∀ᵐ x ∂ν, cut (ball 0 1) (G (F x)) = cut (ball 0 1) x) : False := by
  have := Q.prob
  let W := Q.windows 0
  have hgs : Centered (μ.map F) G := same.symm ▸ hg
  have hgc : ∀ᵐ x ∂μ, ReadsAt (fun n : ℕ => cut (ball 0 (n:ℝ)))
      (cut (ball 0 1) ∘ G) (F x) := ae_of_ae_map mf.aemeasurable hgs
  have hn : ∀ᵐ z ∂μ.prod ν, ∀ k : ℕ, ∀ᶠ n in atTop,
      cut (ball 0 (k:ℝ)) (F (W.splice n z)) = cut (ball 0 (k:ℝ)) (F z.1) :=
    ae_all_iff.mpr fun _ => P.stable_cut Q hs f e e' isBounded_ball
  let b := cut (ball (0:E) 1)
  have hs' : W.Stable μ ((b ∘ G) ∘ F) := by
    have hp : ∀ᵐ z ∂μ.prod ν, ReadsAt (fun n : ℕ => cut (ball 0 (n:ℝ)))
        (b ∘ G) (F z.1) := Measure.quasiMeasurePreserving_fst.ae hgc
    filter_upwards [hp,hn] with z hz hw
    obtain ⟨k,hk⟩ := hz
    exact (hw k).mono fun n he => hk _ he
  have hb : W.Stable μ b :=
    W.stable_of_reads (Eventually.of_forall (cut_reads 0 isBounded_ball))
  have he : (b ∘ G) ∘ F =ᵐ[μ] b :=
    (hs'.pair hb).transfer (p := fun z => z.1 = z.2) (P.local_ac Q hs 0) inv
  have he' : (b ∘ G) ∘ F =ᵐ[ν] b := inv
  have mb : Measurable b := measurable_cut measurableSet_ball
  have eq : μ.map b = ν.map b := by
    rw [← Measure.map_congr he, ← Measure.map_map (mb.comp mg) mf, same,
         Measure.map_map (mb.comp mg) mf,Measure.map_congr he']
  have hc := congrArg (fun l : Measure (Config E) => l (miss (ball 0 1))) eq
  change μ.map b (miss (ball 0 1)) = ν.map b (miss (ball 0 1)) at hc
  rw [Measure.map_apply mb (measurable_miss measurableSet_ball isBounded_ball),
    Measure.map_apply mb (measurable_miss measurableSet_ball isBounded_ball)] at hc
  dsimp only [b] at hc
  rw [cut_miss,inter_self] at hc
  exact P.distinct Q hrs measurableSet_ball isBounded_ball pos hc

end Poisson
end UniversalPoisson
