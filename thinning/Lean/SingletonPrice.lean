module

public import SingletonLower

@[expose] public section

/-!
# Optimal approximation of an empty-or-singleton target
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts Pair EquivariantThinning.Ordering

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable {G : Set (S ≃ᵐ S)} {K : Set S} {D : Set (S × S)}
variable {p : Counts.Seq} {s : ℝ}

lemma choose_rate {m d : ℝ} (hd : 0 ≤ d) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * m = min m d := by
  rcases le_or_gt m d with e|e
  · exact ⟨1,zero_le_one,le_rfl,by rw [one_mul,min_eq_left e]⟩
  have pos := hd.trans_lt e
  exact ⟨d/m,div_nonneg hd pos.le,(div_le_one pos).mpr e.le,
    by rw [div_mul_cancel₀ _ pos.ne',min_eq_right e.le]⟩

lemma exterior_gap {m h d : ℝ} (a : 0 ≤ d) (b : d ≤ h) (z : 0 ≤ m) :
    0 ≤ s*d - min m (s*h) * (d/h) ∧
      s*d - min m (s*h) * (d/h) ≤ s*h - min m (s*h) := by
  rcases eq_or_lt_of_le (a.trans b) with e|e
  · have w := le_antisymm (b.trans_eq e.symm) a
    simp [← e,w,min_eq_right z]
  have eq : s*d - min m (s*h) * (d/h) = (s*h - min m (s*h)) * (d/h) := by
    field_simp
  rw [eq]
  have hz : 0 ≤ s*h - min m (s*h) := sub_nonneg.mpr (min_le_right _ _)
  exact ⟨mul_nonneg hz (div_nonneg a e.le),mul_le_of_le_one_right hz ((div_le_one e).mpr b)⟩

lemma singleton_abs {m k h a b v : ℝ} (lo : s ≤ v) (ka : 0 ≤ a) (ak : a ≤ k)
    (hb : 0 ≤ b) (bh : b ≤ h) (mz : 0 ≤ m) :
    |v * a + min m (s*h) * (b/h) - s*(a+b)| ≤ max (k*(v-s)) (s*h-m) := by
  have ext := exterior_gap (s := s) hb bh mz
  have x := mul_le_mul_of_nonneg_right ak (sub_nonneg.mpr lo)
  have y := mul_nonneg ka (sub_nonneg.mpr lo)
  have a0 : 0 ≤ k*(v-s) := y.trans x
  rw [abs_le]
  constructor
  · have cap : s*h - min m (s*h) ≤ max (k*(v-s)) (s*h-m) := by
      rcases le_total m (s*h) with l|l
      · rw [min_eq_left l]
        exact le_max_right _ _
      · rw [min_eq_right l,sub_self]
        exact a0.trans (le_max_left _ _)
    linarith only [ext.2,cap,y]
  · refine le_trans ?_ (le_max_left _ _)
    linarith only [ext.1,x]

theorem singleton_upper_for (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (stat : PairStatistic ν G) (hd : Maximal ν G D) (k : InvariantSet G K)
    (hp : Law p) (lo : 0 ≤ s) (hi : s ≤ p 1) :
    ∃ T, Thinning G T ∧ kept T = K ∧ loss ν p (binary s) T ≤ cost ν p D s K := by
  have h1 := hi.trans (Law_le_one hp 1)
  have h0 := supply_nonneg ν hp D K
  obtain ⟨t,l,r,eq⟩ := choose_rate (m := supply ν p D K) (mul_nonneg lo
    (show 0 ≤ ν.real Kᶜ from measureReal_nonneg))
  obtain ⟨T,ht,keeps,law⟩ := singleton_map hG stat hd k hp l r
  refine ⟨T,ht,keeps,?_⟩
  have a := out_prob ν hp ht
  have b := process_probability ν (binary_law lo h1)
  refine dist_noempty ∅ fun B mb no => ?_
  let A := single ⁻¹' B
  have m : MeasurableSet A := mb.preimage measurable_single
  have sum : ν.real A = ν.real (K ∩ A) + ν.real (Kᶜ ∩ A) := by
    have d : Disjoint (K ∩ A) (Kᶜ ∩ A) := disjoint_left.mpr fun _ x y => y.1 x.1
    rw [← measureReal_union d (k.meas.compl.inter m),← union_inter_distrib_right,
      union_compl_self,univ_inter]
  have c : ν.real Kᶜ = 1 - ν.real K := by
    rw [measureReal_compl k.meas]
    simp [Measure.real]
  rw [binary_noempty ν lo h1 mb no,measureReal_def,Measure.map_apply ht.meas mb]
  change |(process ν p).real (T ⁻¹' B) - s * ν.real A| ≤ _
  rw [law B mb no,eq,sum,cost,← c]
  exact singleton_abs hi measureReal_nonneg (measureReal_mono inter_subset_left)
    measureReal_nonneg (measureReal_mono inter_subset_left) h0

/-- The specified set is kept exactly, including on null singletons. -/
theorem singleton_attained (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (stat : PairStatistic ν G) (hd : Maximal ν G D) (k : InvariantSet G K)
    (hp : Law p) (lo : 0 ≤ s) (hi : s ≤ p 1) :
    IsLeast {d : ℝ | ∃ T, Thinning G T ∧ kept T = K ∧ loss ν p (binary s) T = d}
      (cost ν p D s K) := by
  have h1 := hi.trans (Law_le_one hp 1)
  obtain ⟨T,ht,e,h⟩ := singleton_upper_for hG stat hd k hp lo hi
  refine ⟨⟨T,ht,e,le_antisymm h ?_⟩,?_⟩
  · rw [← e]
    exact singleton_lower hd ht hp lo h1
  · rintro _ ⟨U,hu,rfl,rfl⟩
    exact singleton_lower hd hu hp lo h1

omit [StandardBorelSpace S] in
lemma invariant_empty (G : Set (S ≃ᵐ S)) : InvariantSet G ∅ :=
  ⟨MeasurableSet.empty,fun _ _ _ => Iff.rfl⟩

/-- Proposition 5.4. The explicit series for supply is in supply_explicit. -/
theorem singleton_price (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (stat : PairStatistic ν G) (hd : Maximal ν G D)
    (hp : Law p) (lo : 0 ≤ s) (hi : s ≤ p 1) :
    best ν G p (binary s) =
      sInf {d : ℝ | ∃ K, InvariantSet G K ∧ cost ν p D s K = d} := by
  apply le_antisymm
  · refine le_csInf ⟨_,_,invariant_empty G,rfl⟩ ?_
    rintro _ ⟨K,k,rfl⟩
    obtain ⟨T,ht,_,h⟩ := singleton_upper_for hG stat hd k hp lo hi
    exact (best_le ht).trans h
  · refine le_best fun T ht => ?_
    have b : BddBelow {d : ℝ | ∃ K, InvariantSet G K ∧ cost ν p D s K = d} := by
      refine ⟨0,?_⟩
      rintro _ ⟨K,_,rfl⟩
      exact le_max_of_le_left (mul_nonneg measureReal_nonneg (sub_nonneg.mpr hi))
    refine le_trans (csInf_le b ⟨kept T,⟨kept_meas ht,kept_stable ht⟩,rfl⟩) ?_
    exact singleton_lower hd ht hp lo (hi.trans (Law_le_one hp 1))

end TV
end EquivariantThinning
