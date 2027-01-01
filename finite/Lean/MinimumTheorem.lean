module

public import LowAdmits
public import NearIff

@[expose] public section

/-!
# Minimum total intensity and the local characterization

These statements combine the two obstruction equations with actual
measurable partitions. They also give a continuous interval of
admissible totals starting at the minimum.
-/
open MeasureTheory Real Filter Set IIDCloud
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] (ν : Measure S)
  [IsProbabilityMeasure ν] [NullSingletonClass ν] {a b c l0 u v : ℝ}

lemma min_overlap (h : Critical a b) : 2*log 4 ≤ 43/40 * (a+b) := by
  have f := (abs_le.mp (exp_bound (x := 6932/10000) (by norm_num)
    (show 0 < 9 by norm_num))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at f
  have l : log 2 ≤ 6932/10000 := exp_le_exp.mp (by rw [exp_log (by norm_num)]; linarith)
  rw [log_four_eq]
  linarith [(Minimum.critical_total h).1]

lemma min_order (h : Critical a b) : b < a := by
  have q := Minimum.critical_box h
  linarith [q.al,q.bu]

theorem minimum_total_bound (h : Critical a b) (p : Admits ν u v) : a+b ≤ u+v := by
  rcases le_total v u with ord|ord
  · obtain ⟨_,_,_,g⟩ := p.split
    have := process_probability ν (add_pos g.ma g.mb).le
    exact (g.least ord h).1
  rw [add_comm u v]
  obtain ⟨_,_,_,g⟩ := p.swap.split
  have := process_probability ν (add_pos g.ma g.mb).le
  exact (g.least ord h).1

theorem minimum_total_exact (h : Critical a b) :
    IsLeast {l : ℝ | ∃ u v, u+v = l ∧ Admits ν u v} (a+b) := by
  refine ⟨⟨a,b,rfl,Minimum.attained ν h⟩,?_⟩
  rintro l ⟨u,v,rfl,p⟩
  exact minimum_total_bound ν h p

theorem minimum_equality (h : Critical a b) (e : u+v = a+b) :
    Admits ν u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  constructor
  · intro p
    rcases le_total v u with ord|ord
    · exact Or.inl ((Minimum.minimum_unique ν h ord e.le).mp p)
    obtain ⟨r,s⟩ := (Minimum.minimum_unique ν h ord (by linarith)).mp p.swap
    exact Or.inr ⟨s,r⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact Minimum.attained ν h
  · exact (Minimum.attained ν h).swap

theorem minimum_to_diagonal (h : Critical a b) (lo : a+b ≤ l0) (hi : l0 ≤ 2*log 4) :
    ∃ u v : ℝ, u+v = l0 ∧ v < u ∧ Admits ν u v := by
  have p := add_pos (h.pos.trans_le h.ord) h.pos
  have low : 1 ≤ l0/(a+b) := (le_div_iff₀ p).mpr (by linarith)
  have up : l0/(a+b) ≤ 43/40 := (div_le_iff₀ p).mpr (hi.trans (min_overlap h))
  exact ⟨_,_,by rw [← add_mul,mul_div_cancel₀ _ p.ne'],
    mul_lt_mul_of_pos_right (min_order h) (lt_of_lt_of_le zero_lt_one low),
    Minimum.ray_admits ν h low up⟩

theorem minimum_lower_interval (h : Critical a b) (hc : DiagonalRoot c)
    (upper : l0 ≤ 2*c) :
    (∃ u v, u+v = l0 ∧ Admits ν u v) ↔ a+b ≤ l0 := by
  constructor
  · rintro ⟨u,v,rfl,p⟩
    exact minimum_total_bound ν h p
  intro l
  rcases le_total l0 (2*log 4) with low|low
  · obtain ⟨u,v,e,_,p⟩ := minimum_to_diagonal ν h l low
    exact ⟨u,v,e,p⟩
  exact ⟨l0/2,l0/2,by ring,(diagonal_diffuse_iff ν hc).mpr
    (Or.inl ⟨by linarith,by linarith⟩)⟩

theorem minimum_maps (h : Critical a b) :
    ∃ A B : Cloud S → Cloud S, Partitions A B ∧
      (process ν (a+b)).map A = process ν a ∧
      (process ν (a+b)).map B = process ν b :=
  (Minimum.attained ν h).2.2

theorem minimum_and_neighborhood :
    ∃ a b : ℝ, MinimumEquations a b ∧ b < a ∧
      (∀ u v, MinimumEquations u v → u = a ∧ v = b) ∧
      257980624/100000000 < a+b ∧ a+b < 257980625/100000000 ∧
      IsLeast {l : ℝ | ∃ u v, u+v = l ∧ Feasible u v} (a+b) ∧
      (∀ u v, v ≤ u → u+v = a+b → (Feasible u v ↔ u = a ∧ v = b)) ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), Feasible z.1 z.2 ↔
        (z.1+z.2)^2 ≤ exp z.2 * z.1^2 ∧
        exp z.1 + exp z.2 ≤ cosh z.1 * cosh z.2 + 1 + (z.1+z.2)) := by
  obtain ⟨a,b,h,g⟩ := exists_critical
  obtain ⟨l,u⟩ := Minimum.critical_total h
  exact ⟨a,b,h.equations g,g,fun _ _ e => e.critical.unique h,l,u,
    minimum_total_exact uniformInterval h,
    fun _ _ o e => Minimum.minimum_unique uniformInterval h o e.le,
    Minimum.neighborhood uniformInterval h⟩

theorem isolated_but_not_unique :
    (∃ ε : ℝ, 0 < ε ∧ ∀ α : ℝ, 1/2 ≤ α → α < 1/2+ε →
      (Feasible (α*(2*log 4)) ((1-α)*(2*log 4)) ↔ α = 1/2)) ∧
    (∃ u v, u+v = 2*log 4 ∧ v < u ∧ Feasible u v) := by
  obtain ⟨a,b,h,_⟩ := exists_critical
  exact ⟨isolated_equal_proportion,minimum_to_diagonal uniformInterval h
    (by linarith [Lower.log4_lb,(Minimum.critical_total h).2]) le_rfl⟩


theorem minimum_outside_middle (h : Critical a b) (hc : DiagonalRoot c)
    (cut : l0 ≤ 2*c ∨ 2*log 8 ≤ l0) :
    (∃ u v, u+v = l0 ∧ Admits ν u v) ↔ a+b ≤ l0 := by
  rcases cut with lo|hi
  · exact minimum_lower_interval ν h hc lo
  constructor
  · rintro ⟨u,v,rfl,p⟩
    exact minimum_total_bound ν h p
  intro _
  exact ⟨l0/2,l0/2,by ring,(diagonal_diffuse_iff ν hc).mpr (Or.inr (by
    change log 8 ≤ l0/2
    linarith))⟩

lemma middle_left (hc : DiagonalRoot c) : 3586/1000 ≤ 2*c := by
  have e := (abs_le.mp (exp_bound (x := 1793/2000) (by norm_num)
    (show 0 < 12 by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  have l : exp (1793/2000) ≤ 245102/100000 := by linarith
  have u := mul_le_mul l l (exp_pos _).le (by norm_num)
  rw [← exp_add,show (1793:ℝ)/2000+1793/2000 = 1793/1000 by ring] at u
  have h := (hc.test (show (0:ℝ) < 1793/1000 by norm_num)).mp (by linarith)
  linarith

lemma middle_right : 2*log 8 ≤ 4159/1000 := by
  have e := (abs_le.mp (exp_bound (x := 4159/6000) (by norm_num)
    (show 0 < 11 by norm_num))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  have l : log 2 ≤ 4159/6000 := exp_le_exp.mp (by rw [exp_log (by norm_num)]; linarith)
  rw [log_eight_eq]
  linarith

theorem minimum_explicit (h : Critical a b) (cut : l0 ≤ 3586/1000 ∨ 4159/1000 ≤ l0) :
    (∃ u v, u+v = l0 ∧ Admits ν u v) ↔ a+b ≤ l0 := by
  obtain ⟨c,hc,_,_⟩ := diagonal_root
  exact minimum_outside_middle ν h hc
    (cut.imp (fun p => p.trans (middle_left hc)) (fun p => middle_right.trans p))


theorem every_fixed_proportion {α : ℝ} (l : 0 < α) (u : α < 1) :
    ∀ᶠ t : ℝ in atTop, Feasible (α*t) ((1-α)*t) := by
  have ray {x y : ℝ} (py : 0 < y) (p : y ≤ x) :
      ∀ᶠ t : ℝ in atTop, Feasible (x*t) (y*t) := by
    have px := py.trans_le p
    filter_upwards [eventually_ge_atTop ((9/(y/x)^2)/x)] with t ht
    have v : 9/(y/x)^2 ≤ x*t := by
      rw [mul_comm x]
      exact (div_le_iff₀ px).mp ht
    have w := large_split_ray (div_pos py px) ((div_le_one px).mpr p) v
    rwa [← mul_assoc,div_mul_cancel₀ _ px.ne'] at w
  rcases le_total (1-α) α with p|p
  · exact ray (sub_pos.mpr u) p
  exact (ray l p).mono fun _ h => h.swap

theorem isolated_two_sided :
    (∀ᶠ α : ℝ in 𝓝 (1/2 : ℝ),
      Feasible (α*(2*log 4)) ((1-α)*(2*log 4)) ↔ α = 1/2) ∧
    (∃ u v, u+v = 2*log 4 ∧ v < u ∧ Feasible u v) := by
  obtain ⟨⟨ε,p,f⟩,g⟩ := isolated_but_not_unique
  refine ⟨Metric.eventually_nhds_iff.mpr ⟨ε,p,?_⟩,g⟩
  intro α h
  rw [Real.dist_eq,abs_lt] at h
  rcases le_total (1/2) α with l|l
  · exact f α l (by linarith)
  have k := f (1-α) (by linarith) (by linarith)
  rw [sub_sub_cancel] at k
  exact ⟨fun s => by linarith [k.mp s.swap],fun e => (k.mpr (by linarith)).swap⟩

end FinitePoissonSplitting
