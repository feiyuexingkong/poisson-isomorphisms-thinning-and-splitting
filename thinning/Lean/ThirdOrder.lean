module

public import ThirdSupply

@[expose] public section

/-!
# The third-order price for small Poisson intensities
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts EquivariantThinning.Ordering

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable {p : Counts.Seq} {G : Set (S ≃ᵐ S)} {K : Set S} {s a t : ℝ}

def massSet (ν : Measure S) (G : Set (S ≃ᵐ S)) :=
  {k : ℝ | ∃ K, InvariantSet G K ∧ ν.real K = k}

def thirdValue (ν : Measure S) (G : Set (S ≃ᵐ S)) (p : Counts.Seq) (s : ℝ) :=
  sInf {z : ℝ | ∃ k ∈ massSet ν G, candidate p s (tau ν G) k = z}

omit [StandardBorelSpace S] [NullSingletonClass ν] [IsProbabilityMeasure ν] in
lemma zero_massSet (ν : Measure S) (G : Set (S ≃ᵐ S)) : 0 ∈ massSet ν G :=
  ⟨∅,invariant_empty G,by simp⟩

omit [StandardBorelSpace S] [NullSingletonClass ν] [IsProbabilityMeasure ν] in
lemma third_le (ν : Measure S) (G : Set (S ≃ᵐ S))
    (hi : s ≤ p 1) {k : ℝ} (h : k ∈ massSet ν G) :
    thirdValue ν G p s ≤ candidate p s (tau ν G) k := by
  refine csInf_le ⟨0,?_⟩ ⟨k,h,rfl⟩
  rintro _ ⟨_,⟨A,_,rfl⟩,rfl⟩
  exact add_nonneg (mul_nonneg measureReal_nonneg (sub_nonneg.mpr hi)) (le_max_right _ _)

theorem third_singleton (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (stat : PairStatistic ν G)
    (hp : Law p) (lo : 0 ≤ s) (hi : s < p 1) :
    thirdValue ν G p s ≤ best ν G p (binary s) ∧
    best ν G p (binary s) ≤ thirdValue ν G p s + remainder p s (tau ν G) := by
  obtain ⟨D,hd⟩ := maximal_exists ν G
  have test (K) (k : InvariantSet G K) : best ν G p (binary s) ≤
      candidate p s (tau ν G) (ν.real K) + tail p 2 * ν.real K ^ 2 := by
    obtain ⟨T,ht,_,bound⟩ := singleton_upper_for hG stat hd k hp lo hi.le
    exact ((best_le ht).trans bound).trans (cost_bracket hp hd k.meas s).2
  have nonneg : 0 ≤ remainder p s (tau ν G) := mul_nonneg (tail_nonneg hp _) (sq_nonneg _)
  constructor
  · refine le_best fun T ht => ?_
    have k : InvariantSet G (kept T) := ⟨kept_meas ht,kept_stable ht⟩
    exact ((third_le ν G hi.le (k := ν.real (kept T)) ⟨_,k,rfl⟩).trans
      (cost_bracket hp hd k.meas s).1).trans (singleton_lower hd ht hp lo
        (hi.le.trans (Law_le_one hp _)))
  · rw [← sub_le_iff_le_add]
    refine le_csInf ⟨_,0,zero_massSet ν G,rfl⟩ ?_
    rintro _ ⟨k,⟨K,hK,rfl⟩,rfl⟩
    rw [sub_le_iff_le_add]
    rcases le_or_gt (ν.real K) (max (shortfall p s (tau ν G)) 0 / (p 1 - s)) with e|e
    · exact (test K hK).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg e 2)
          (tail_nonneg hp _)))
    · have z : best ν G p (binary s) ≤ max (shortfall p s (tau ν G)) 0 := by
        simpa [candidate] using test ∅ (invariant_empty G)
      have a := (div_lt_iff₀ (sub_pos.mpr hi)).mp e
      exact ((z.trans a.le).trans (le_add_of_nonneg_right (le_max_right _ _))).trans
        (le_add_of_nonneg_right nonneg)

/-- The finite-intensity two-sided inequality of Theorem 5.5. -/
theorem third_order (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (stat : PairStatistic ν G)
    (ha : 0 < a) (ha' : a ≤ 1) (lo : 0 ≤ t) (hi : t ≤ 1) :
    let p := pois a;
    let q := pois (t * U a);
    let s := success q;
    (-tail q 2) ≤ best ν G p q - thirdValue ν G p s ∧
    best ν G p q - thirdValue ν G p s ≤ tail q 2 + remainder p s (tau ν G) := by
  have hp := pois_law ha.le
  have hq := pois_law (mul_nonneg lo (U_nonneg ha.le))
  have a1 := third_singleton hG stat hp (success_unit hq).1 (success_strict ha ha' hi)
  have a2 := success_compare ν G hp hq
  dsimp only
  constructor <;> linarith only [a1.1,a1.2,a2.1,a2.2]

/-- Explicit fourth-order bound uniform in the action and target proportion. -/
theorem third_uniform (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (stat : PairStatistic ν G)
    (ha : 0 < a) (ha' : a ≤ 1/2) (lo : 0 ≤ t) (hi : t ≤ 1) :
    |best ν G (pois a) (pois (t * U a)) -
      thirdValue ν G (pois a) (success (pois (t * U a)))| ≤ a ^ 4 := by
  have h := third_order hG stat ha (by linarith) lo hi
  have u := target_tail ha.le lo hi
  have v := remainder_upper ha ha' hi (tau_unit ν G).2
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,u,v,show 0 ≤ a^4 by positivity]

end TV
end EquivariantThinning
