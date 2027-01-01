module

public import PriceBase
public import PricePairs

@[expose] public section

/-!
# The price of the two-point obstruction

The optimum is attained by a deterministic invariant rule with a
constant decision on singleton inputs. When the singleton count is
not in excess or the action is ergodic this is the unrestricted
minimum over all equivariant deterministic thinnings.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts Pair

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable {p q : Counts.Seq} {G : Set (S ≃ᵐ S)}

theorem base_attain (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G)
    (hp : Law p) (hq : Law q) (hc : Criterion p q 0)
    (he : q 2 < p 2) (d : 0 < delta p q (tau ν G)) :
    ∃ T, Thinning G T ∧ Constant ν T ∧ loss ν p q T ≤ basePrice p q (tau ν G) := by
  obtain ⟨b,γ,par⟩ := parameters hq hc he d
  have cuts : PairCuts ν G := by
    obtain ⟨z,mz,dz,sz,iz⟩ := hd
    exact Boxes.cuts_of_diffuse hG mz dz sz iz
  obtain ⟨D,hD⟩ := maximal_exists ν G
  obtain ⟨J',hj'⟩ := blocked_slice cuts (covered_meas hD.1.1).compl
    (uncovered_stable hD.1.2.1) (maximal_blocked hD) par.b_unit
  obtain ⟨J,hj,ok⟩ := proper_slice hj'
  obtain ⟨W,hw,eq,winner⟩ := blend_winner hG cuts hD par.g_unit
  have pol : Policy ν G (postLaw ν sample (asRow (ordered J))) :=
    postPolicy ν Row.keep (ordered_prefix hj ok)
  obtain ⟨T,ht,one,h⟩ := realize_policy hG hd hp hq hc he pol
    (singleRule_row S G p q) (unordered_row hj hw)
  refine ⟨T,ht,singleRule_constant ν one,loss_le hp hq ht ?_⟩
  intro B mb
  have w := winner _ (mb.preimage measurable_single)
  rw [← pointProb_one ν mb] at w
  have a := unordered_law hj hw (by rw [eq]) mb
  rw [hj.total,← tau_maximal hD,w] at a
  have e := ordered_law hj mb
  have lo : 0 ≤ b * tau ν G * pointProb ν 1 B :=
    mul_nonneg (mul_nonneg par.b_unit.1 (tau_unit ν G).1) measureReal_nonneg
  have hi : bothMass ν J B ≤ b * tau ν G := by
    rw [tau_maximal hD,← hj.total]
    exact bothMass_le _ _ _
  rw [h B mb,deviation,postLaw,postLaw,
    show mass ν (sample (n := 1)) B = pointProb ν 1 B from rfl,a,e,
    cancellation par (singleRule_law ν p q B),par.value]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ lo).trans hi) (sub_nonneg.mpr he.le)

lemma exact_branch (hc : Criterion p q 0) (t : ℝ)
    (h : q 2 < p 2 → delta p q t ≤ 0) :
    Criterion p q t ∧ price p q t = 0 := by
  have c := hc.empty
  rw [zero_mul,add_zero] at c
  refine ⟨⟨hc.counts,?_⟩,?_⟩
  · by_cases he : q 2 < p 2
    · rw [show excess p q 2 = p 2 from ite_eq_left he]
      exact sub_nonpos.mp (h he)
    · rw [show excess p q 2 = 0 from ite_eq_right he,mul_zero,add_zero]
      exact c
  · by_cases he : q 2 < p 2
    · rw [price,ite_eq_left he,basePrice,max_eq_right (h he),mul_zero]
      split
      · rename_i h1
        exact min_eq_left (sub_nonneg.mpr h1.le)
      · rfl
    · exact ite_eq_right he

theorem price_upper (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G)
    (hp : Law p) (hq : Law q) (hc : Criterion p q 0) :
    ∃ T, Thinning G T ∧ Constant ν T ∧ loss ν p q T ≤ price p q (tau ν G) := by
  by_cases h : q 2 < p 2 → delta p q (tau ν G) ≤ 0
  · obtain ⟨crit,zero⟩ := exact_branch hc _ h
    obtain ⟨T,ht,c,e⟩ := exact_constant hG hd hp hq crit
    exact ⟨T,ht,c,by rw [zero,e]⟩
  obtain ⟨he,h'⟩ := not_imp.mp h
  have d := lt_of_not_ge h'
  have opt := base_attain hG hd hp hq hc he d
  rw [price,ite_eq_left he]
  split
  · rename_i h1
    rcases le_total (basePrice p q (tau ν G)) (p 1 - q 1) with a|a
    · rw [min_eq_left a]
      exact opt
    · rw [min_eq_right a]
      exact alternative hG hd hp hq hc he h1
  · exact opt

/-- Theorem 5.2, including attainment of the infimum on the specified class. -/
theorem price_attained (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G)
    (hp : Law p) (hq : Law q) (hc : Criterion p q 0) :
    IsLeast {d : ℝ | ∃ T, Thinning G T ∧ Constant ν T ∧ loss ν p q T = d}
      (price p q (tau ν G)) := by
  obtain ⟨T,ht,c,h⟩ := price_upper hG hd hp hq hc
  refine ⟨⟨T,ht,c,le_antisymm h (price_lower hp hq ht (fun _ => c))⟩,?_⟩
  rintro _ ⟨U,hu,k,rfl⟩
  exact price_lower hp hq hu (fun _ => k)

/-- No restriction on singleton decisions in the two cases of Theorem 5.2. -/
theorem best_price (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G)
    (hp : Law p) (hq : Law q) (hc : Criterion p q 0)
    (he : p 1 ≤ q 1 ∨ Ergodic ν G) :
    best ν G p q = price p q (tau ν G) := by
  obtain ⟨T,ht,_,h⟩ := price_upper hG hd hp hq hc
  refine le_antisymm ((best_le ht).trans h) (le_best fun U hu => price_lower hp hq hu ?_)
  intro ex
  exact constant_of_ergodic (he.resolve_left ex.not_ge) hu

theorem best_price_transitive
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (hd : PairStatistic ν G)
    (hp : Law p) (hq : Law q) (hc : Criterion p q 0)
    (tr : ∀ x y : S, x ≠ y → ∃ g ∈ G, g x = y) :
    best ν G p q = price p q (tau ν G) :=
  best_price hG hd hp hq hc (Or.inr (ergodic_of_transitive ν tr))

end TV
end EquivariantThinning
