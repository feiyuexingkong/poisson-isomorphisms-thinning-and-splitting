module

public import PairCriterion

@[expose] public section

/-!
# Exact two-point output laws
-/
open Set Filter MeasureTheory IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning

namespace TV
variable {S : Type*} [MeasurableSpace S] {μ ν : Measure S}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma eq_of_dist_zero (h : dist μ ν ≤ 0) : μ = ν := by
  ext A m
  have a : μ.real A = ν.real A := sub_eq_zero.mp (abs_nonpos_iff.mp
    ((abs_le_dist m).trans h))
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A),← ENNReal.ofReal_toReal (measure_ne_top ν A)]
  exact congrArg ENNReal.ofReal a

def ExactPair (ν : Measure S) (G : Set (S ≃ᵐ S)) (t : ℝ) :=
  ∃ f, PairOutput G f ∧ (iid ν 2).map f = process ν (binary t)

omit [IsProbabilityMeasure ν] in
lemma ExactPair.profile {G : Set (S ≃ᵐ S)} {t : ℝ} (h : ExactPair ν G t) :
    pairBest ν G t = 0 := by
  obtain ⟨f,hf,e⟩ := h
  have a := pairBest_le (ν := ν) (t := t) hf
  rw [pairLoss,e,dist_self] at a
  exact le_antisymm a pairBest_nonneg

end TV
namespace Tori
namespace Family
open TV Pair Flow

variable {I S : Type*} [Fintype I] [MeasurableSpace S] [StandardBorelSpace S]
variable {F : Family I S} {a : I → I → ℝ} {t : ℝ}

def Feeds (F : Family I S) (a : I → I → ℝ) (t : ℝ) :=
  ∀ i, F.amount a i = t * F.w i

theorem Rates.exact (h : F.Rates a) (balance : F.Feeds a t) (lo : 0 ≤ t) (hi : t ≤ 1) :
    ExactPair F.law F.G t := by
  have p := pair_probability F.law h.output
  have q := process_probability F.law (binary_law lo hi)
  refine ⟨_,h.output,eq_of_dist_zero (pairLoss_le h.output lo hi ?_)⟩
  intro B m no
  rw [h.mass m no,pointProb_one F.law m,F.law_real (m.preimage measurable_single),Finset.mul_sum]
  simp only [balance _,mul_assoc,sub_self,abs_zero,le_refl]

theorem rates_of_zero (lo : 0 ≤ t) (hi : t ≤ 1) (zero : pairBest F.law F.G t = 0) :
    ∃ a, F.Rates a ∧ F.Feeds a t := by
  obtain ⟨d,g,c⟩ := (F.profile_zero_iff lo hi).mp zero
  obtain ⟨M,h,e⟩ := (F.cuts_iff _ _).mp c
  refine ⟨_,h.rates g,fun i => ?_⟩
  rw [h.amount_eq g,e,demand]

theorem exact_iff_zero (F : Family I S) (lo : 0 ≤ t) (hi : t ≤ 1) :
    ExactPair F.law F.G t ↔ pairBest F.law F.G t = 0 := by
  refine ⟨ExactPair.profile,fun h => ?_⟩
  obtain ⟨a,r,b⟩ := rates_of_zero (F := F) lo hi h
  exact r.exact b lo hi

theorem exact_iff_rates (F : Family I S) (lo : 0 ≤ t) (hi : t ≤ 1) :
    ExactPair F.law F.G t ↔ ∃ a, F.Rates a ∧ F.Feeds a t := by
  refine ⟨fun h => rates_of_zero lo hi h.profile,?_⟩
  rintro ⟨_,r,b⟩
  exact r.exact b lo hi

end Family
end Tori
end EquivariantThinning
