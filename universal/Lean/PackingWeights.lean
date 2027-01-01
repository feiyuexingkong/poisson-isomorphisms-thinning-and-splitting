module

public import SiteExistence

@[expose] public section

/-! # A product test over disjoint recognition windows -/
open Set Function Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
namespace UniversalPoisson.Clusters
open Config Sites Codes

variable {d : ℕ} [NeZero d] {r : ℝ≥0} {μ : Measure (Process d)}

def weight (a : ℝ≥0∞) (o : Space d) (x : Process d) : ℝ≥0∞ :=
  if x ∈ hit o then a else 1

def stack (a : ℝ≥0∞) (p : ℕ → Space d) (n : ℕ) (x : Process d) :=
  ∏ i ∈ Finset.range n, weight a (p i) x

theorem weight_meas (a : ℝ≥0∞) (o : Space d) : Measurable (weight a o) :=
  Measurable.ite (hit_meas o) measurable_const measurable_const

theorem stack_meas (a : ℝ≥0∞) (p : ℕ → Space d) (n : ℕ) : Measurable (stack a p n) :=
  Finset.measurable_prod _ (fun _ _ => weight_meas a _)

theorem weight_fixed (a : ℝ≥0∞) {A : Set (Space d)} {o : Space d}
    (h : testBall o ⊆ A) (x : Process d) :
    weight a o (cut A x) = weight a o x := by
  simp only [weight,enlarged h x]

theorem weight_integral (P : Poisson volume r μ) (a : ℝ≥0∞) (o : Space d) :
    (∫⁻ x, weight a o x ∂μ) = a * μ (hit 0) + missRate μ := by
  have e : weight a o = fun x =>
      (hit o).indicator (fun _ => a) x + (hit o)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) x := by
    funext x
    by_cases h : x ∈ hit o <;> simp [weight,h]
  rw [e,lintegral_add_left (measurable_const.indicator (hit_meas o)),
    lintegral_indicator_const (hit_meas o),lintegral_indicator_const (hit_meas o).compl,
    one_mul,hit_stationary P o,rate_eq P]

set_option maxHeartbeats 400000 in
theorem pack_weight (P : Poisson volume r μ) {p : ℕ → Space d}
    (sep : ∀ i j, i < j → 100 ≤ dist (p i) (p j)) (n : ℕ) (a : ℝ≥0∞) :
    (∫⁻ x, stack a p n x ∂μ) = (a * μ (hit 0) + missRate μ) ^ n := by
  have := P.prob
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    let A := ⋃ i < n, testBall (p i)
    have ma : MeasurableSet A := MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => measurableSet_ball
    have ad : Disjoint A (testBall (p n)) := by
      apply disjoint_left.mpr
      intro v h b
      obtain ⟨i,hi,aa⟩ := mem_iUnion₂.mp h
      linarith [mem_ball.mp aa,mem_ball.mp b,dist_triangle (p i) v (p n),
        dist_comm (p i) v,sep i n hi]
    let B := testBall (p n)
    have mb : MeasurableSet B := measurableSet_ball
    have u (x) : stack a p n (cut A x) = stack a p n x := by
      unfold stack
      refine Finset.prod_congr rfl ?_
      intro i hi
      have hsub : testBall (p i) ⊆ A := fun _ hz =>
        mem_iUnion₂.mpr ⟨i,Finset.mem_range.mp hi,hz⟩
      exact weight_fixed a hsub x
    have v (x) : weight a (p n) (cut B x) = weight a (p n) x :=
      weight_fixed a (o := p n) (Subset.refl _) x
    have m := stack_meas a p n
    have l := weight_meas a (p n)
    let f := fun z : Process d × Process d => stack a p n z.1 * weight a (p n) z.2
    have t : Measurable f := (m.comp measurable_fst).mul (l.comp measurable_snd)
    have e := lintegral_map (μ := μ) t ((measurable_cut ma).prodMk (measurable_cut mb))
    unfold f at e
    rw [P.joint ma mb ad,lintegral_prod_mul m.aemeasurable l.aemeasurable,
      lintegral_map m (measurable_cut ma),lintegral_map l (measurable_cut mb)] at e
    simp only [u,v,ih,weight_integral P] at e
    rw [pow_succ,e]
    simp only [stack,Finset.prod_range_succ]

end UniversalPoisson.Clusters
