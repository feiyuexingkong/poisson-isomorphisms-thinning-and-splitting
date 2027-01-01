module

public import TotalVariation

@[expose] public section

/-!
# Lower bound for the price of symmetry

Test the retained pairs and their union with the empty configuration.
A weighted combination eliminates the unknown retained-pair probability.
This argument uses all retained pairs and needs no maximal orientation
outside the already proved singleton bound.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts Necessity

def delta (p q : Counts.Seq) (τ : ℝ) :=
  p 0 + excess p q 1 + τ * p 2 - q 0

def basePrice (p q : Counts.Seq) (τ : ℝ) :=
  (1 - q 2 / p 2) * max (delta p q τ) 0

def price (p q : Counts.Seq) (τ : ℝ) :=
  if q 2 < p 2 then
    if q 1 < p 1 then min (basePrice p q τ) (p 1 - q 1) else basePrice p q τ
  else 0

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable {p q : Counts.Seq} {G : Set (S ≃ᵐ S)} {T : Cloud S → Cloud S}

omit [NullSingletonClass ν] in
lemma row_bound (ν : Measure S) [IsProbabilityMeasure ν] (hp : Law p)
    {A : Set (Cloud S)} (ma : MeasurableSet A) (n : ℕ) :
    p n * pointProb ν n A ≤ (process ν p).real A := by
  refine hasSum_le ?_ (hasSum_ite_eq n _) (process_sum ν hp ma)
  intro k
  by_cases e : k = n
  · subst k
    simp
  · rw [ite_eq_right e]
    exact mul_nonneg (hp.nonneg _) measureReal_nonneg

omit [StandardBorelSpace S] [NullSingletonClass ν] in
lemma point_mono {A B : Set (Cloud S)} (h : A ⊆ B) {n : ℕ} :
    pointProb ν n A ≤ pointProb ν n B := measureReal_mono (Set.preimage_mono h)

lemma kept_card (ht : Thinning G T) (ν : Measure S) [IsProbabilityMeasure ν] :
    pointProb ν 1 (T ⁻¹' {c | c.card = 1}) = ν.real (kept T) := by
  rw [Pair.pointProb_one ν ((measurableSet_eq_fun measurable_card measurable_const).preimage ht.meas)]
  apply congrArg
  ext x
  change (T (Pair.single x)).card = 1 ↔ T (Pair.single x) = Pair.single x
  exact ⟨fun h => eq_of_subset (ht.sub _) (by rw [Pair.card_single,h]),
    fun h => by rw [h,Pair.card_single]⟩

lemma single_empty (ht : Thinning G T) (ν : Measure S) [IsProbabilityMeasure ν] :
    pointProb ν 1 (T ⁻¹' small S 1) = 1 - ν.real (kept T) := by
  rw [Pair.pointProb_one ν ((small_meas S 1).preimage ht.meas)]
  have e : Pair.single ⁻¹' (T ⁻¹' small S 1) = (kept T)ᶜ := by
    ext x
    change (T (Pair.single x)).card < 1 ↔ T (Pair.single x) ≠ Pair.single x
    constructor
    · intro h he
      rw [he,Pair.card_single] at h
      exact (lt_irrefl _ h)
    · intro h
      exact lt_of_not_ge fun ge => h (eq_of_subset (ht.sub _) (by rwa [Pair.card_single]))
  rw [e,measureReal_compl (kept_meas ht)]
  simp [Measure.real]

lemma high_singleton (hp : Law p) (hq : Law q) (ht : Thinning G T)
    (h : ν.real (kept T) = 1) : p 1 - q 1 ≤ loss ν p q T := by
  let A := {c : Cloud S | c.card = 1}
  have m : MeasurableSet A := measurableSet_eq_fun measurable_card measurable_const
  have a := row_bound ν hp (m.preimage ht.meas) 1
  rw [show pointProb ν 1 (T ⁻¹' A) = 1 from (kept_card ht ν).trans h,mul_one] at a
  have z : pointProb ν 1 A = 1 := by
    apply point_one
    filter_upwards [ae_injective ν 1] with x hx
    exact card_sample hx
  have t := test_loss (η := ν) hp hq ht m
  rw [process_support ν hq m (n := 1) (fun _ ha => ha),z,mul_one] at t
  exact (sub_le_sub a le_rfl).trans t

lemma retained_loss (hp : Law p) (hq : Law q) (ht : Thinning G T) :
    (p 2 - q 2) * pointProb ν 2 (retained T 2) ≤ loss ν p q T := by
  have m := retained_meas ht 2
  have sub : retained T 2 ⊆ T ⁻¹' retained T 2 := by
    intro c h
    rw [mem_preimage,h.2]
    exact h
  have a := (mul_le_mul_of_nonneg_left (point_mono sub) (hp.nonneg 2)).trans
    (row_bound ν hp (m.preimage ht.meas) 2)
  have t := test_loss (η := ν) hp hq ht m
  rw [process_support ν hq m (n := 2) (fun _ h => h.1)] at t
  rw [sub_mul]
  exact (sub_le_sub a le_rfl).trans t

lemma pair_to_union (ht : Thinning G T) :
    tau ν G ≤ pointProb ν 2 (T ⁻¹' (small S 1 ∪ retained T 2)) := by
  let A := T ⁻¹' (small S 1 ∪ retained T 2)
  let B := T ⁻¹' {c | c.card = 1}
  have h : pointProb ν 2 (A ∪ B) = 1 := by
    apply point_one
    filter_upwards [ae_injective ν 2] with x hx
    have e := card_sample hx
    let c := sample x
    have b : (T c).card ≤ 2 := (card_mono (ht.sub _)).trans_eq e
    rcases lt_trichotomy (T c).card 1 with lt|eq|gt
    · exact Or.inl (Or.inl lt)
    · exact Or.inr eq
    · have full : T c = c := eq_of_subset (ht.sub _) (e.le.trans (by omega))
      exact Or.inl (Or.inr ⟨(congrArg Cloud.card full).trans e,congrArg T full⟩)
  have a : pointProb ν 2 (A ∪ B) ≤ pointProb ν 2 A + pointProb ν 2 B := by
    rw [pointProb,preimage_union]
    exact measureReal_union_le _ _
  have upper : pointProb ν 2 B ≤ 1 - tau ν G := Pair.singleton_upper ν ht
  rw [h] at a
  change tau ν G ≤ pointProb ν 2 A
  linarith

lemma union_loss (hp : Law p) (hq : Law q) (ht : Thinning G T)
    (h : q 1 < p 1 → ν.real (kept T) = 0) :
    delta p q (tau ν G) - q 2 * pointProb ν 2 (retained T 2) ≤ loss ν p q T := by
  let A := small S 1 ∪ retained T 2
  have m : MeasurableSet A := (small_meas S 1).union (retained_meas ht 2)
  have lo (i : ℕ) : incoming ν p T 1 i ≤ p i * pointProb ν i (T ⁻¹' A) :=
    mul_le_mul_of_nonneg_left (point_mono (Set.preimage_mono subset_union_left)) (hp.nonneg i)
  have a := lo 0
  rw [incoming_low ht (by decide)] at a
  have b : excess p q 1 ≤ p 1 * pointProb ν 1 (T ⁻¹' A) := by
    unfold excess
    split
    · rename_i e
      have l := lo 1
      rw [incoming,single_empty ht ν,h e,sub_zero,mul_one] at l
      exact l
    · exact mul_nonneg (hp.nonneg _) measureReal_nonneg
  have c := mul_le_mul_of_nonneg_left (pair_to_union (ν := ν) ht) (hp.nonneg 2)
  have upper := before_bound (fun k => mul_nonneg (hp.nonneg k) (show 0 ≤ pointProb ν k
      (T ⁻¹' A) from measureReal_nonneg)) (process_sum ν hp (m.preimage ht.meas)) 3
  simp only [before_succ,before_zero,zero_add] at upper
  have z : (process ν q).real A = q 0 + q 2 * pointProb ν 2 (retained T 2) := by
    have dj : Disjoint (small S 1) (retained T 2) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      exact (show x.card < 1 from hx).not_ge (by rw [hy.1]; decide)
    have prob := process_probability ν hq
    unfold A
    rw [measureReal_union dj (retained_meas ht 2),cdf ν hq,
      process_support ν hq (retained_meas ht 2) (n := 2) (fun _ h => h.1)]
    simp [before_succ]
  have t := test_loss (η := ν) hp hq ht m
  rw [z] at t
  change p 2 * tau ν G ≤ p 2 * pointProb ν 2 (T ⁻¹' A) at c
  unfold delta
  linarith only [t,upper,a,b,c]

lemma base_lower (hp : Law p) (hq : Law q) (ht : Thinning G T)
    (he : q 2 < p 2) (h : q 1 < p 1 → ν.real (kept T) = 0) :
    basePrice p q (tau ν G) ≤ loss ν p q T := by
  by_cases z : delta p q (tau ν G) ≤ 0
  · rw [basePrice,max_eq_right z,mul_zero]
    exact dist_nonneg
  have pos : 0 < p 2 := (hq.nonneg 2).trans_lt he
  rw [basePrice,max_eq_left (le_of_not_ge z),← div_self pos.ne',← sub_div,
    div_mul_eq_mul_div,div_le_iff₀ pos]
  have a := mul_le_mul_of_nonneg_left (retained_loss (ν := ν) hp hq ht) (hq.nonneg 2)
  have b := mul_le_mul_of_nonneg_left (union_loss hp hq ht h) (sub_nonneg.mpr he.le)
  linarith only [a,b]

theorem price_lower (hp : Law p) (hq : Law q) (ht : Thinning G T)
    (h : q 1 < p 1 → Constant ν T) : price p q (tau ν G) ≤ loss ν p q T := by
  unfold price
  split
  · rename_i he
    split
    · rename_i e
      rcases h e with z|z
      · exact min_le_of_left_le (base_lower hp hq ht he (fun _ => z))
      · exact min_le_of_right_le (high_singleton hp hq ht z)
    · rename_i e
      exact base_lower hp hq ht he (fun a => (e a).elim)
  · exact dist_nonneg

end TV
end EquivariantThinning
