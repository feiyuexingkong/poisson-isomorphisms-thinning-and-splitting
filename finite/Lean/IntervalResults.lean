module

public import Process
public import NearBoundary
public import ThresholdSign
public import ThresholdNecessary

@[expose] public section

/-! # The obstructions applied to the unit interval -/
open MeasureTheory Real Filter Set IIDCloud
noncomputable section
namespace FinitePoissonSplitting

variable {a b t u v : ℝ}

theorem Feasible.necessary (h : Feasible a b) : 0 ≤ V a b := by
  have := process_probability uniformInterval (add_pos h.1 h.2.1).le
  obtain ⟨_,_,_,s⟩ := Admits.split uniformInterval h
  exact s.V_nonneg

theorem Feasible.minimum (h : Feasible a b) (ord : b ≤ a) (p : Critical u v) :
    u+v ≤ a+b ∧ (a+b = u+v → a = u ∧ b = v) := by
  have := process_probability uniformInterval (add_pos h.1 h.2.1).le
  obtain ⟨_,_,_,s⟩ := Admits.split uniformInterval h
  exact s.least ord p

theorem Feasible.equal (h : Feasible a a) (p : DiagonalRoot t) :
    a ∈ Icc (log 4) t ∪ Ici (log 8) := by
  have := process_probability uniformInterval (add_pos h.1 h.2.1).le
  obtain ⟨_,_,_,s⟩ := Admits.split uniformInterval h
  exact s.diagonal_necessary p

theorem Feasible.near {α : ℝ} (h : Feasible (α*v) ((1-α)*v))
    (hp : NearBounds α) (ho : 1/2 ≤ α) (hu : UpperRoot α u) :
    v ∈ Icc (lowerEndpoint α) u ∪ Ici (upperStart α) := by
  have := process_probability uniformInterval (add_pos h.1 h.2.1).le
  obtain ⟨_,_,_,s⟩ := Admits.split uniformInterval h
  exact s.near_necessary hp ho hu

theorem Feasible.local_constraints (h : Feasible a b) (ord : b ≤ a) (short : a+b < 3) :
    (a+b)^2 ≤ exp b * a^2 ∧ exp a + exp b ≤ cosh a * cosh b + 1 + (a+b) := by
  have := process_probability uniformInterval (add_pos h.1 h.2.1).le
  obtain ⟨_,_,_,s⟩ := Admits.split uniformInterval h
  exact s.short_obstructions ord short

/-- The subcritical theorem with no auxiliary data or regularity assumptions. -/
theorem subcritical_interval :
    ∃ t : ℝ, ThresholdRoot t ∧ (∀ s, ThresholdRoot s → s = t) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop, ∀ b ≤ t - ε, ¬ Feasible a b) ∧
      (∀ a ≥ 40000, ∀ b ≥ t, 0 < V a b) := by
  obtain ⟨r,p,unique,w⟩ := uniform_subcritical
  refine ⟨r,p,unique,?_,fun _ ha _ hb => p.criterion_positive ha hb⟩
  intro ε hε
  filter_upwards [w ε hε] with a t
  intro b hb h
  exact (t b h.2.1 hb).not_ge h.necessary

theorem diagonal_interval_necessary :
    ∃ t : ℝ, DiagonalRoot t ∧ log 4 < t ∧ t < log 8 ∧
      (∀ u, DiagonalRoot u → u = t) ∧
      ∀ a, Feasible a a → a ∈ Icc (log 4) t ∪ Ici (log 8) := by
  obtain ⟨r,p,u,v⟩ := diagonal_root
  exact ⟨r,p,u,v,fun _ q => q.unique p,fun _ h => h.equal p⟩

theorem near_unit_interval_necessary :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α : ℝ, 1/2 ≤ α → α < 1/2 + ε →
      ∃ u, UpperRoot α u ∧ lowerEndpoint α < u ∧ u < upperStart α ∧
        (∀ w, UpperRoot α w → w = u) ∧
        ∀ v, Feasible (α*v) ((1-α)*v) →
          v ∈ Icc (lowerEndpoint α) u ∪ Ici (upperStart α) := by
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp near_bounds
  refine ⟨ε,hε,fun α hα hu => ?_⟩
  have p : NearBounds α := hp (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hα)]; linarith)
  obtain ⟨r,t,l,g⟩ := p.root
  exact ⟨r,t,l,g,fun _ q => q.unique p.left t,fun _ h => h.near p hα t⟩

theorem minimum_interval_lower :
    ∃ u v : ℝ, Critical u v ∧ v < u ∧
      ∀ a b, Feasible a b → b ≤ a →
        u+v ≤ a+b ∧ (a+b = u+v → a = u ∧ b = v) := by
  obtain ⟨r,s,h,k⟩ := exists_critical
  exact ⟨r,s,h,k,fun _ _ p ord => p.minimum ord h⟩

end FinitePoissonSplitting
