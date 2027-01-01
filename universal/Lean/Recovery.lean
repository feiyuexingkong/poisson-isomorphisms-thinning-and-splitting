module

public import SpaceTime

@[expose] public section

/-!
# Recovering a leaf from allocation records

Compare the deterministic trial count at the root with two actual
space-time counts. A leaf has a random open interval around the fixed
time with no arrivals. Exact agreement follows from monotonicity.
-/
open MeasureTheory ProbabilityTheory Set Filter Function Metric Bornology
open scoped NNReal ENNReal Topology

noncomputable section
namespace UniversalPoisson
namespace Rain
open Config

theorem bracket {v : ℕ → ℝ} {N : ℕ → ℝ → ℕ} {B : ℝ → ℕ} {D : ℕ → ℕ → ℕ}
    (hp : ∀ k, 0 < v k)
    (hc : ∀ t : ℝ, 0 < t → Tendsto (fun k => (N k t:ℝ)/v k) atTop (𝓝 t))
    (hm : ∀ k, Monotone (D k))
    (he : ∀ k t, 0 < t → D k (N k t) = B t)
    {lo r hi : ℝ} (hl : 0 < lo) (hlr : lo < r) (hrh : r < hi)
    (ha : B lo = B r) (hb : B hi = B r) :
    ∀ᶠ k in atTop, D k ⌊r * v k⌋₊ = B r := by
  filter_upwards [(hc lo hl).eventually (gt_mem_nhds hlr),
    (hc hi ((hl.trans hlr).trans hrh)).eventually (lt_mem_nhds hrh)] with k h0 h1
  have hl' : N k lo ≤ ⌊r * v k⌋₊ := Nat.le_floor ((div_lt_iff₀ (hp k)).mp h0).le
  have hr : 0 < r := hl.trans hlr
  have hh : ⌊r * v k⌋₊ < N k hi :=
    (Nat.floor_lt (mul_pos hr (hp k)).le).mpr ((lt_div_iff₀ (hp k)).mp h1)
  have qa := hm k hl'
  have qb := hm k hh.le
  rw [he k lo hl,ha] at qa
  rw [he k hi (hr.trans hrh),hb] at qb
  exact le_antisymm qb qa

variable {E : Type*} [MetricSpace E]

theorem gap {B : Set E} (bb : IsBounded B) {x : Config (E × ℝ)}
    {r : ℝ} (hr : 0 < r) (hn : x ∈ miss (B ×ˢ {r})) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < r ∧ r < hi ∧
        arrivals B lo x = arrivals B r x ∧ arrivals B hi x = arrivals B r x := by
  let S := Prod.snd '' (x.pts ∩ region B (r+1))
  have fin : S.Finite := (x.locallyFinite _ (region_bdd bb (r+1))).image _
  have hnr : r ∈ Sᶜ := by
    rintro ⟨z,hz,he⟩
    have ha : z ∈ x.pts ∩ (B ×ˢ {r}) := ⟨hz.1,hz.2.1,he⟩
    rw [(in_miss x).mp hn] at ha
    exact ha
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp fin.isClosed.isOpen_compl r hnr
  obtain ⟨a,h0,h1⟩ := exists_between (show max 0 (r-ε) < r from max_lt hr (by linarith))
  obtain ⟨b,h2,h3⟩ := exists_between (show r < min (r+1) (r+ε) from
    lt_min (by linarith) (by linarith))
  obtain ⟨ha,ha'⟩ := max_lt_iff.mp h0
  obtain ⟨hb1,hb2⟩ := lt_min_iff.mp h3
  have hgap : x.pts ∩ region B b ⊆ x.pts ∩ region B a := by
    rintro z ⟨hz,hzB,hzt,hb'⟩
    refine ⟨hz,hzB,hzt,le_of_not_gt fun hza => ?_⟩
    have hmem : z.2 ∈ ball r ε := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    exact hb hmem ⟨z,⟨hz,hzB,hzt,hb'.trans hb1.le⟩,rfl⟩
  have hd : arrivals B b x ≤ arrivals B a x :=
    Set.ncard_le_ncard hgap (x.locallyFinite _ (region_bdd bb a))
  have hv := arrivals_mono bb x h1.le
  have hw := arrivals_mono bb x h2.le
  exact ⟨a,b,ha,h1,h2,le_antisymm hv (hw.trans hd),le_antisymm (hd.trans hv) hw⟩

variable [MeasurableSpace E] {η : Measure E} {ρ : Measure (Config (E × ℝ))}

theorem fixed_time (P : Poisson (base η) 1 ρ) {B : Set E} (mb : MeasurableSet B)
    (bb : IsBounded B) (r : ℝ) : ∀ᵐ x ∂ρ, x ∈ miss (B ×ˢ {r}) := by
  have := P.prob
  have hm := mb.prod (measurableSet_singleton r)
  have hb := bb.prod (isBounded_singleton (x := r))
  have he : base η (B ×ˢ {r}) = 0 := by
    rw [base,Measure.prod_prod]
    simp
  rw [ae_iff]
  change ρ (miss (B ×ˢ {r}))ᶜ = 0
  rw [prob_compl_eq_one_sub (measurable_miss hm hb),P.avoid hm hb,measureReal_def,he]
  simp

/-- For a fixed geometry, the assertion is uniform over all valid
prefix allocations, even if they are chosen from the observed process. -/
theorem recover (P : Poisson (base η) 1 ρ) {A : ℕ → Set E}
    (ma : ∀ k, MeasurableSet (A k)) (ba : ∀ k, IsBounded (A k))
    (hg : ∀ k, (2:ℝ)^k ≤ η.real (A k))
    {B : Set E} (mb : MeasurableSet B) (bb : IsBounded B)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂ρ, ∀ D : ℕ → ℕ → ℕ, (∀ k, Monotone (D k)) →
      (∀ k t, 0 < t → D k (arrivals (A k) t x) = arrivals B t x) →
      ∀ᶠ k in atTop, D k ⌊r * η.real (A k)⌋₊ = arrivals B r x := by
  filter_upwards [clock P ma ba hg, fixed_time P mb bb r] with x hx hn D hm he
  obtain ⟨a,b,ha,h1,h2,hu,hv⟩ := gap bb hr hn
  exact bracket (v := fun k => η.real (A k)) (B := fun t => arrivals B t x)
    (N := fun k t => arrivals (A k) t x) (fun k => lt_of_lt_of_le (by positivity) (hg k))
      hx hm he ha h1 h2 hu hv

end Rain
end UniversalPoisson
