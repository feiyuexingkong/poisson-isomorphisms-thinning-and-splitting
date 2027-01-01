module

public import LowThree
public import LowFour
public import LowFive

@[expose] public section

/-! # Cancellation of the first five position discrepancies -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups Real
open scoped Topology
noncomputable section
namespace FinitePoissonSplitting
namespace Minimum
open Trial Arms

variable {S : Type*} [MeasurableSpace S] {a b t : ℝ} {n : ℕ}

def costL (a b t X Y : ℝ) : ℕ → ℝ
  | 1 => (a+b)*X
  | 2 => -(w a b / y a b)*X - p a b*Y
  | 3 => -(gain a b*diff a b)*X + price a b*Y
  | 4 => -(c4 a b t+2*tilt a b)*X + charge a b*Y
  | 5 => -c5 t*X
  | _ => 0

def costR (a b t X : ℝ) : ℕ → ℝ
  | 1 => -(a+b)*X
  | 2 => (w a b / x a b)*X
  | 4 => c4 a b t*X
  | 5 => c5 t*X
  | _ => 0

lemma costL_zero (hn : 5 < n) (a b t X Y : ℝ) : costL a b t X Y n = 0 := by
  unfold costL
  split <;> first | rfl | omega

lemma costR_zero (hn : 5 < n) (a b t X : ℝ) : costR a b t X n = 0 := by
  unfold costR
  split <;> first | rfl | omega

lemma left_sum (a b t X Y : ℝ) : HasSum (costL a b t X Y) 0 := by
  have h : HasSum (costL a b t X Y) (∑ n ∈ Finset.range 6, costL a b t X Y n) :=
    hasSum_sum_of_ne_finset_zero (f := costL a b t X Y)
      (s := Finset.range 6) (fun n hn => costL_zero (by rw [Finset.mem_range] at hn; omega) _ _ _ _ _)
  convert h using 1
  norm_num [Finset.sum_range_succ,costL,c4,c,diff,gain,price,tilt]
  ring

lemma right_sum (a b t X : ℝ) : HasSum (costR a b t X) 0 := by
  have h : HasSum (costR a b t X) (∑ n ∈ Finset.range 6, costR a b t X n) :=
    hasSum_sum_of_ne_finset_zero (f := costR a b t X)
      (s := Finset.range 6) (fun n hn => costR_zero (by rw [Finset.mem_range] at hn; omega) _ _ _ _)
  convert h using 1
  norm_num [Finset.sum_range_succ,costR,c4,c]
  ring

variable [StandardBorelSpace S] (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem Band.admits (s : Band a b t) : Admits ν a b := by
  let T := s.regular.room.plan
  obtain ⟨F₁,M,h₁⟩ := layer_one ν s T
  obtain ⟨F₂,C,h₂⟩ := layer_two s T M
  obtain ⟨F₃,h₃⟩ := layer_three s T C
  obtain ⟨F₄,h₄⟩ := layer_four s T C
  obtain ⟨F₅,h₅⟩ := layer_five s T M
  have layers (n : ℕ) : ∃ F : Outputs S n, ∀ U, MeasurableSet U →
      leftErr ν T F U = costL a b t (M.bias U) (C.bias (frac a b) U) n ∧
      rightErr ν T F U = costR a b t (M.bias U) n := by
    by_cases high : 5 < n
    · have : NeZero n := ⟨by omega⟩
      obtain ⟨D,R⟩ := realize ν ((s.mass T n).batch S)
      refine ⟨realized D,fun U hu => ?_⟩
      rw [costL_zero high,costR_zero high]
      exact ⟨sub_eq_zero.mpr ((s.mass T n).zero_ordinary R (initial_terminal n)
        (by omega) (b0 T (by omega)) sample hu),
        sub_eq_zero.mpr ((s.mass T n).zero_ordinary R (initial_terminal n).swap
        (by omega) (a0 T (by omega)) (fun _ => ∅) hu)⟩
    interval_cases n
    · refine ⟨trivialLayer S 0,fun U _ => ?_⟩
      have v := tiny_outputs (ν := ν) (a := a) (b := b) (by decide : 0 ≤ 1)
        (total a b T.z) (diagonal T 0) (by omega) U
      exact ⟨sub_eq_zero.mpr v.1,sub_eq_zero.mpr v.2⟩
    · exact ⟨F₁,h₁⟩
    · exact ⟨F₂,h₂⟩
    · exact ⟨F₃,h₃⟩
    · exact ⟨F₄,h₄⟩
    · exact ⟨F₅,h₅⟩
  choose F h using layers
  exact (s.margins_of T).admits F
    (fun U hu => (left_sum a b t (M.bias U) (C.bias (frac a b) U)).congr_fun
      fun n => (h n U hu).1)
    (fun U hu => (right_sum a b t (M.bias U)).congr_fun fun n => (h n U hu).2)

theorem attained (h : Critical a b) : Admits ν a b := by
  have r := (ray_band h le_rfl (by norm_num)).admits ν
  simpa only [mul_one] using r

theorem neighborhood (h : Critical a b) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b),
      Admits ν z.1 z.2 ↔ (z.1+z.2)^2 ≤ exp z.2 * z.1^2 ∧
        exp z.1 + exp z.2 ≤ cosh z.1 * cosh z.2 + 1 + (z.1+z.2) := by
  filter_upwards [local_band h] with z hz
  obtain ⟨s,y⟩ := hz
  constructor
  · intro p
    obtain ⟨_,_,_,w⟩ := p.split
    have := process_probability ν s.pl.le
    exact w.short_obstructions (by linarith [s.loA,s.hiB]) (by linarith [s.l1])
  · rintro ⟨p,g⟩
    exact (y (by rw [D_eq]; linarith) (by rw [gap]; linarith)).admits ν

theorem minimum_unique (h : Critical a b) {u v : ℝ} (ord : v ≤ u)
    (le : u+v ≤ a+b) : Admits ν u v ↔ u = a ∧ v = b := by
  constructor
  · intro p
    obtain ⟨_,_,_,w⟩ := p.split
    have := process_probability ν (add_pos w.ma w.mb).le
    have l := w.least ord h
    exact l.2 (le.antisymm l.1)
  · rintro ⟨rfl,rfl⟩
    exact attained ν h

theorem ray_admits (h : Critical a b) (lo : 1 ≤ t) (hi : t ≤ 43/40) :
    Admits ν (a*t) (b*t) := (ray_band h lo hi).admits ν

end Minimum
end FinitePoissonSplitting
