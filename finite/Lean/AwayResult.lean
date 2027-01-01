module

public import AwayPrice
public import ScaledLaw

@[expose] public section

/-! # Splitting uniformly above a fixed supercritical rate -/
open MeasureTheory Set Filter Function Real PoissonGroups
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Completion


open Roles

variable {a b t ε : ℝ} {s : ℕ → ℝ}

lemma Profile.budget (p : Profile a ε s) (d : Distance t b ε)
    (ha : 100000000 ≤ a) (hab : b ≤ a) :
    Budget (expTerm (a+b)) (target a b) (target b a) (away a b t s) := by
  intro i j hi hj _
  have h : 0 < 1/(4*a) := by
    have : 0 < a := by linarith
    positivity
  have e : Roles.price i (expTerm (a+b) i) (target a b i) (away a b t s i 0) ≤
      1-1/(4*a) := by
    by_cases x : 0 < away a b t s i 0
    · exact (p.row_price d ha hi x).2
    rw [off_price (not_and.mpr fun w => False.elim (x w))]
    have r : 1/(4*a) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have f : Roles.price j (expTerm (a+b) j) (target b a j) (away a b t s 0 j) ≤ 1/(4*a) := by
    by_cases x : 0 < away a b t s 0 j
    · exact (p.col_price ha (by linarith [d.lower]) hab hj x).2
    rw [off_price (not_and.mpr fun w => False.elim (x w))]
    exact h.le
  linarith

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem Profile.admits (p : Profile a ε s) (d : Distance t b ε)
    (ha : 100000000 ≤ a) (hab : b ≤ a) : Admits ν a b := by
  obtain ⟨F,G,r⟩ := realization ν (p.away_law d (by linarith) hab)
    (fun _ hi hu _ => (p.row_price d ha hi hu).1)
    (fun _ hj hv _ => (p.col_price ha (by linarith [d.lower]) hab hj hv).1)
    (p.budget d ha hab)
  exact scaled_maps ν (by linarith) (by linarith [d.lower]) r

theorem uniform_above (pt : ThresholdRoot t) {c : ℝ} (hc : t < c) :
    ∀ᶠ a : ℝ in atTop, ∀ b : ℝ, c ≤ b → b ≤ a → Admits ν a b := by
  let ε := min (1/100) ((c-t)/(6*t))
  have h : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hc)
    (mul_pos (by norm_num) pt.pos))
  have r : ε ≤ 1/100 := min_le_left .. 
  have w : (1+6*ε)*t ≤ c := by
    have p := (le_div_iff₀ (by linarith [pt.pos] : 0 < 6*t)).mp
      (show ε ≤ (c-t)/(6*t) from min_le_right ..)
    linarith
  filter_upwards [profile_exists h r,eventually_ge_atTop (100000000:ℝ)] with a hp ha
  obtain ⟨s,p⟩ := hp
  intro b hb hab
  exact p.admits ν (t := t) ⟨pt,h,r,w.trans hb⟩ ha hab

theorem compact_interval (pt : ThresholdRoot t) {c : ℝ} (hc : t < c) (d : ℝ) :
    ∃ A : ℝ, ∀ a : ℝ, A ≤ a → ∀ b ∈ Icc c d, Admits ν a b := by
  obtain ⟨u,h⟩ := eventually_atTop.1 (uniform_above ν pt hc)
  exact ⟨max u d,fun a ha b hb => h a ((le_max_left ..).trans ha) b hb.1
    (hb.2.trans ((le_max_right ..).trans ha))⟩

end Completion
end FinitePoissonSplitting
