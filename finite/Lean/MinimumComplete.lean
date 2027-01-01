module

public import MinimumTheorem
public import MidAdmits

@[expose] public section

/-!
# The complete half-line of possible totals

The explicit middle interval overlaps both pieces of the exact
equal-rate set. The lower endpoint is attained on every diffuse
standard Borel probability space.
-/
open MeasureTheory Real Set Filter IIDCloud
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν] {a b t : ℝ}

theorem minimum_iff (h : Critical a b) :
    (∃ u v, u+v = t ∧ Admits ν u v) ↔ a+b ≤ t := by
  by_cases outside : t ≤ 3586/1000 ∨ 4159/1000 ≤ t
  · exact minimum_explicit ν h outside
  push Not at outside
  constructor
  · rintro ⟨u,v,rfl,p⟩
    exact minimum_total_bound ν h p
  exact fun _ => ⟨_,_,by ring,middle_interval ν outside.1.le outside.2.le⟩

theorem minimum_exact_set (h : Critical a b) :
    {t : ℝ | ∃ u v, u+v = t ∧ Admits ν u v} = Ici (a+b) :=
  Set.ext fun _ => minimum_iff ν h

theorem minimum_exact_maps (h : Critical a b) :
    (∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u+v = t ∧ ∃ F H : Cloud S → Cloud S, Partitions F H ∧
      (process ν t).map F = process ν u ∧ (process ν t).map H = process ν v) ↔ a+b ≤ t := by
  rw [← minimum_iff ν h]
  constructor
  · rintro ⟨u,v,l,r,rfl,F,H,p,q,w⟩
    exact ⟨u,v,rfl,l,r,F,H,p,q,w⟩
  rintro ⟨u,v,rfl,l,r,F,H,p,q,w⟩
  exact ⟨u,v,l,r,rfl,F,H,p,q,w⟩

/-- Theorem `thm:minimum` with all total intensities, the ordered equality
case and the local criterion in a single statement. -/
theorem minimum_complete :
    ∃ a b : ℝ, MinimumEquations a b ∧ b < a ∧
      (∀ u v, MinimumEquations u v → u = a ∧ v = b) ∧
      257980624/100000000 < a+b ∧ a+b < 257980625/100000000 ∧
      |a - 151434920/100000000| ≤ 1/200000000 ∧
      |b - 106545705/100000000| ≤ 1/200000000 ∧
      (∀ t : ℝ, (∃ u v, u+v = t ∧ Feasible u v) ↔ a+b ≤ t) ∧
      (∀ u v, v ≤ u → u+v = a+b → (Feasible u v ↔ u = a ∧ v = b)) ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), Feasible z.1 z.2 ↔
        (z.1+z.2)^2 ≤ exp z.2 * z.1^2 ∧
        exp z.1 + exp z.2 ≤ cosh z.1 * cosh z.2 + 1 + (z.1+z.2)) := by
  obtain ⟨a,b,e,o,p,l,r,_,u,m⟩ := minimum_and_neighborhood
  have k := Minimum.critical_box e.critical
  refine ⟨a,b,e,o,p,l,r,?_,?_,fun _ => minimum_iff uniformInterval e.critical,u,m⟩
  · rw [abs_le]
    constructor <;> linarith [k.al,k.au]
  rw [abs_le]
  constructor <;> linarith [k.bl,k.bu]

end FinitePoissonSplitting
