module

public import LowerSegment
public import LowerLayers
public import IntervalResults

@[expose] public section

/-!
# Classification of equal-rate deterministic splits

Both closed pieces are realized by actual measurable partitions.
The necessity proof uses only the common conditional position laws.
-/
open MeasureTheory Set Real IIDCloud
noncomputable section
namespace FinitePoissonSplitting

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] (ν : Measure S)
  [IsProbabilityMeasure ν] [NullSingletonClass ν] {c r : ℝ}

theorem lower_diagonal (t : DiagonalRoot r) (l : log 4 ≤ c) (u : c ≤ r) : Feasible c c :=
  (Lower.segment t l u).range.admits uniformInterval

theorem diagonal_diffuse_iff (t : DiagonalRoot r) :
    Admits ν c c ↔ c ∈ Icc (log 4) r ∪ Ici (log 8) := by
  constructor
  · intro h
    have := process_probability ν (add_pos h.1 h.1).le
    obtain ⟨_,_,_,s⟩ := Admits.split ν h
    exact s.diagonal_necessary t
  rintro (⟨l,u⟩|l)
  · exact (Lower.segment t l u).range.admits ν
  rcases le_total c 3 with u|u
  · exact Upper.Range.admits ν ⟨l,u⟩
  exact comparable_split ν ⟨u,u,by linarith,by linarith⟩

theorem diagonal_iff (t : DiagonalRoot r) :
    Feasible c c ↔ c ∈ Icc (log 4) r ∪ Ici (log 8) :=
  diagonal_diffuse_iff uniformInterval t

theorem diagonal_exact_maps (t : DiagonalRoot r) (hc : 0 < c) :
    (∃ A B : Cloud unitInterval → Cloud unitInterval, Partitions A B ∧
      (process uniformInterval (c+c)).map A = process uniformInterval c ∧
      (process uniformInterval (c+c)).map B = process uniformInterval c) ↔
      c ∈ Icc (log 4) r ∪ Ici (log 8) :=
  ⟨fun h => (diagonal_iff t).mp ⟨hc,hc,h⟩,fun h => ((diagonal_iff t).mpr h).2.2⟩

/-- Theorem `thm:main`, including existence and uniqueness of the positive root. -/
theorem diagonal_interval :
    ∃ r : ℝ, 0 < r ∧ exp r = 1+r+r^2 ∧ log 4 < r ∧ r < log 8 ∧
      (∀ s : ℝ, 0 < s → exp s = 1+s+s^2 → s = r) ∧
      ∀ c : ℝ, Feasible c c ↔ c ∈ Icc (log 4) r ∪ Ici (log 8) := by
  obtain ⟨r,t,l,u⟩ := diagonal_root
  exact ⟨r,t.pos,t.eqn,l,u,fun _ p e => DiagonalRoot.unique ⟨p,e⟩ t,fun _ => diagonal_iff t⟩

theorem every_lower_total (t : DiagonalRoot r) {v : ℝ}
    (l : 2*log 4 ≤ v) (u : v ≤ 2*r) : ∃ a b : ℝ, a+b = v ∧ Feasible a b :=
  ⟨v/2,v/2,by ring,lower_diagonal t (by linarith) (by linarith)⟩

end FinitePoissonSplitting
