module

public import PairRule

@[expose] public section

/-!
# Necessity of the count and empty-output inequalities

No assumption about the existence of a diffuse invariant statistic is
used here. In particular, a row with excess mass cannot keep even a
positive-measure subset of its configurations.
-/
open MeasureTheory Filter Set IIDCloud
noncomputable section
namespace EquivariantThinning
open Counts
namespace Necessity

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable {G : Set (S ≃ᵐ S)} {T : Cloud S → Cloud S} {B : Set (Cloud S)}
variable {p q : Counts.Seq} {n j : ℕ}

omit [StandardBorelSpace S] [NullSingletonClass ν] in
lemma point_one (h : ∀ᵐ x ∂iid ν n, sample x ∈ B) : pointProb ν n B = 1 := by
  have eq : sample ⁻¹' B =ᵐ[iid ν n] univ := by
    filter_upwards [h] with x hx
    exact iff_of_true hx (mem_univ x)
  rw [pointProb,measureReal_congr eq]
  simp [Measure.real]

omit [StandardBorelSpace S] [NullSingletonClass ν] [IsProbabilityMeasure ν] in
lemma point_zero (h : ∀ᵐ x ∂iid ν n, sample x ∉ B) : pointProb ν n B = 0 := by
  have eq : sample ⁻¹' B =ᵐ[iid ν n] ∅ := by
    filter_upwards [h] with x hx
    exact iff_of_false hx (notMem_empty x)
  rw [pointProb,measureReal_congr eq]
  simp

lemma point_support (h : ∀ a ∈ B, a.card = n) {k : ℕ} (ne : k ≠ n) :
    pointProb ν k B = 0 := by
  apply point_zero
  filter_upwards [ae_injective ν k] with x hx
  exact fun hb => ne ((card_sample hx).symm.trans (h _ hb))

lemma process_support (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hp : Law p) (m : MeasurableSet B) (h : ∀ a ∈ B, a.card = n) :
    (process ν p).real B = p n * pointProb ν n B := by
  refine (process_sum ν hp m).unique ((hasSum_ite_eq n _).congr_fun ?_)
  intro k
  by_cases e : k = n
  · subst k
    simp
  · rw [ite_eq_right e,point_support h e,mul_zero]

def retained (T : Cloud S → Cloud S) (n : ℕ) :=
  {c | c.card = n ∧ T c = c}

lemma retained_meas (ht : Thinning G T) (n : ℕ) : MeasurableSet (retained T n) :=
  (measurableSet_eq_fun measurable_card measurable_const).inter
    (measurableSet_eq_fun ht.meas measurable_id)

lemma retained_bound (hp : Law p) (hq : Law q) (ht : Thinning G T)
    (law : (process ν p).map T = process ν q) (n : ℕ) :
    p n * pointProb ν n (retained T n) ≤ q n * pointProb ν n (retained T n) := by
  have m := retained_meas ht n
  have sub : retained T n ⊆ T ⁻¹' (retained T n) := by
    intro a ha
    rw [mem_preimage,ha.2]
    exact ha
  have s := sum_preimage hp ht.meas m law
  rw [process_support ν hq m (n := n) (fun _ h => h.1)] at s
  refine hasSum_le ?_ (hasSum_ite_eq n _) s
  intro k
  by_cases e : k = n
  · subst k
    rw [ite_eq_left rfl]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.preimage_mono sub)) (hp.nonneg n)
  · rw [ite_eq_right e]
    exact mul_nonneg (hp.nonneg _) measureReal_nonneg

lemma excess_drop (hp : Law p) (hq : Law q) (ht : Thinning G T)
    (law : (process ν p).map T = process ν q) (e : q n < p n) :
    ∀ᵐ x ∂iid ν n, (T (sample x)).card < n := by
  have z : pointProb ν n (retained T n) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    by_contra! lt
    exact (mul_lt_mul_of_pos_right e lt).not_ge (retained_bound hp hq ht law n)
  have a : ∀ᵐ x ∂iid ν n, sample x ∉ retained T n := by
    rw [ae_iff]
    have eq : {x : Fin n → S | ¬ sample x ∉ retained T n} = sample ⁻¹' retained T n :=
      Set.ext fun _ => not_not
    rw [eq]
    exact (measureReal_eq_zero_iff (μ := iid ν n) (s := sample ⁻¹' retained T n)).mp z
  filter_upwards [ae_injective ν n,a] with x hx h
  by_contra! ge
  exact h ⟨card_sample hx,eq_of_subset (ht.sub _) (by rwa [card_sample hx])⟩

def small (S : Type*) (j : ℕ) := {a : Cloud S | a.card < j}

omit [StandardBorelSpace S] in
lemma small_meas (S : Type*) [MeasurableSpace S] (j : ℕ) : MeasurableSet (small S j) :=
  measurableSet_lt measurable_card measurable_const

lemma point_small (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν] (n j : ℕ) :
    pointProb ν n (small S j) = if n < j then 1 else 0 := by
  split
  · rename_i lt
    apply point_one
    filter_upwards [ae_injective ν n] with x hx
    exact (card_sample hx).trans_lt lt
  · rename_i ge
    apply point_zero
    filter_upwards [ae_injective ν n] with x hx
    exact fun he => ge ((card_sample hx).symm.trans_lt he)

lemma cdf (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hq : Law q) (j : ℕ) :
    (process ν q).real (small S j) = before q j := by
  have s := process_sum ν hq (small_meas S j)
  have hs : HasSum (fun n => q n * pointProb ν n (small S j))
      (∑ n ∈ Finset.range j, q n * pointProb ν n (small S j)) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by
      rw [point_small,ite_eq_right (mt Finset.mem_range.mpr hn),mul_zero]
  rw [s.unique hs]
  exact Finset.sum_congr rfl (fun n hn => by
    rw [point_small,ite_eq_left (Finset.mem_range.mp hn),mul_one])

def incoming (ν : Measure S) (p : Counts.Seq) (T : Cloud S → Cloud S) (j n : ℕ) :=
  p n * pointProb ν n (T ⁻¹' small S j)

lemma incoming_sum (hp : Law p) (hq : Law q) (ht : Thinning G T)
    (law : (process ν p).map T = process ν q) (j : ℕ) :
    HasSum (incoming ν p T j) (before q j) := by
  rw [← cdf ν hq j]
  exact sum_preimage hp ht.meas (small_meas S j) law

omit [StandardBorelSpace S] [NullSingletonClass ν] [IsProbabilityMeasure ν] in
lemma incoming_nonneg (hp : Law p) (n : ℕ) : 0 ≤ incoming ν p T j n :=
  mul_nonneg (hp.nonneg _) measureReal_nonneg

lemma incoming_low (ht : Thinning G T) (lt : n < j) : incoming ν p T j n = p n := by
  have he : pointProb ν n (T ⁻¹' small S j) = 1 := by
    apply point_one
    filter_upwards [ae_injective ν n] with x hx
    exact (card_mono (ht.sub _)).trans_lt ((card_sample hx).trans_lt lt)
  rw [incoming,he,mul_one]

lemma incoming_excess (hp : Law p) (hq : Law q) (ht : Thinning G T)
    (law : (process ν p).map T = process ν q) (n : ℕ) :
    excess p q n ≤ incoming ν p T n n := by
  unfold excess
  split
  · rename_i he
    have a : pointProb ν n (T ⁻¹' small S n) = 1 :=
      point_one (excess_drop hp hq ht law he)
    rw [incoming,a,mul_one]
  · exact incoming_nonneg hp _

lemma counts (hp : Law p) (hq : Law q) (ht : Thinning G T)
    (law : (process ν p).map T = process ν q) (j : ℕ) :
    before p j + excess p q j ≤ before q j := by
  have a := before_bound (incoming_nonneg hp) (incoming_sum hp hq ht law j) (j+1)
  rw [before_succ,show before (incoming ν p T j) j = before p j from
    Finset.sum_congr rfl (fun _ hn => incoming_low ht (Finset.mem_range.mp hn))] at a
  exact le_trans (add_le_add le_rfl (incoming_excess hp hq ht law j)) a

lemma incoming_pair (hp : Law p) (hq : Law q) (ht : Thinning G T)
    (law : (process ν p).map T = process ν q) :
    tau ν G * excess p q 2 ≤ incoming ν p T 1 2 := by
  unfold excess
  split
  · rename_i he
    have a : pointProb ν 2 (T ⁻¹' small S 2) = 1 :=
      point_one (excess_drop hp hq ht law he)
    let B := {c : Cloud S | c.card = 1}
    have m : MeasurableSet B := measurableSet_eq_fun measurable_card measurable_const
    have e : small S 2 = small S 1 ∪ B := by
      ext c
      change c.card < 2 ↔ c.card < 1 ∨ c.card = 1
      omega
    have d : Disjoint (sample (n := 2) ⁻¹' (T ⁻¹' small S 1)) (sample ⁻¹' (T ⁻¹' B)) := by
      refine disjoint_left.mpr ?_
      intro x hx hx'
      exact (show (T (sample x)).card < 1 from hx).ne hx'
    rw [pointProb,e,preimage_union,preimage_union,
      measureReal_union d ((m.preimage ht.meas).preimage measurable_sample)] at a
    have upper := Pair.singleton_upper ν ht
    change pointProb ν 2 (T ⁻¹' small S 1) + pointProb ν 2 (T ⁻¹' B) = 1 at a
    change pointProb ν 2 (T ⁻¹' B) ≤ 1 - tau ν G at upper
    rw [incoming,mul_comm (tau ν G)]
    exact mul_le_mul_of_nonneg_left (by linarith) (hp.nonneg _)
  · rw [mul_zero]
    exact incoming_nonneg hp _

lemma empty (hp : Law p) (hq : Law q) (ht : Thinning G T)
    (law : (process ν p).map T = process ν q) :
    p 0 + excess p q 1 + tau ν G * excess p q 2 ≤ q 0 := by
  have h := before_bound (incoming_nonneg hp) (incoming_sum hp hq ht law 1) 3
  simp only [before_succ,before_zero,zero_add,incoming_low ht (by decide : 0 < 1)] at h
  exact (add_le_add (add_le_add le_rfl (incoming_excess hp hq ht law 1))
    (incoming_pair hp hq ht law)).trans h

end Necessity

/-- Necessity in Theorem 2.1, without hypothesis (D). -/
theorem thinning_necessary {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {G : Set (S ≃ᵐ S)} {T : Cloud S → Cloud S} {p q : Counts.Seq}
    (hp : Law p) (hq : Law q) (ht : Thinning G T)
    (law : (process ν p).map T = process ν q) :
    Criterion p q (tau ν G) :=
  ⟨fun j _ => Necessity.counts hp hq ht law (j+1),Necessity.empty hp hq ht law⟩

end EquivariantThinning
