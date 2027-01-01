module

public import UpperLayers
public import ThreeSplit

@[expose] public section

/-!
# Exact deterministic splitting on the upper diagonal interval

The endpoint contributions at 2 and 3 are cancelled by the signed
success contributions on larger inputs. All sums are absolutely
convergent. No finite linear-program certificate is used here.
-/
open MeasureTheory Set Filter Function Real IIDCloud PoissonGroups
open scoped ENNReal
noncomputable section
namespace FinitePoissonSplitting
namespace Upper
open Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {c : ℝ}

lemma diagonal_sum {t : Table} {q : ℕ → ℝ} (ht : ∀ i j, 0 ≤ t i j)
    (row : ∀ i, HasSum (t i) (q i)) (hq : Summable q)
    {w : ℕ → ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    HasSum (diag (fun i j => t i j * w i)) (∑' i, q i * w i) := by
  have s : Summable (fun z : ℕ × ℕ => t z.1 z.2) := by
    refine (summable_prod_of_nonneg (fun z => ht _ _)).mpr
      ⟨fun i => (row i).summable,hq.congr (fun i => (row i).tsum_eq.symm)⟩
  have r : Summable (fun z : ℕ × ℕ => t z.1 z.2 * w z.1) := by
    refine Summable.of_norm_bounded s fun z => ?_
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (ht _ _)]
    exact mul_le_of_le_one_right (ht _ _) (hw _)
  have h := diag_sum (T := fun i j => t i j * w i) r
  rw [r.tsum_prod] at h
  simpa only [tsum_mul_right,fun i => (row i).tsum_eq] using h

variable [MeasurableEq S] [IsProbabilityMeasure ν]

lemma Range.sum_left (h : Range c) {T : ∀ n, Outputs S n} {A : PairMask ν c}
    (l : ∀ n, LeftLaw A (T n)) {U : Set (Cloud S)} (hu : MeasurableSet U) :
    HasSum (fun n => outcome ν (P c n) (T n).f U)
      (∑' i, Q c i * base ν U i) := by
  have q : Summable (Q c) := (expTerm_summable c).mul_left (exp c)
  have s := diagonal_sum h.nonneg h.row q (base_bound (ν := ν) hu)
  have w := ((single_sum 2 (P c 2)).sub h.testA_sum).mul_right (A.excessIntegral U)
  rw [sub_self,zero_mul] at w
  have d := s.add w
  rw [add_zero] at d
  refine d.congr_fun fun n => ?_
  have e : target ν (slots c n) (initial n) U =
      diag (fun i j => table c i j * base ν U i) n :=
    (initial_terminal n).fold (fun i j => table c i j * base ν U i)
  rw [l n U hu,e]

lemma Range.sum_right (h : Range c) {T : ∀ n, Outputs S n} {B : TripleMask ν c}
    (l : ∀ n, RightLaw B (T n)) {U : Set (Cloud S)} (hu : MeasurableSet U) :
    HasSum (fun n => outcome ν (P c n) (T n).g U)
      (∑' i, Q c i * base ν U i) := by
  have q : Summable (Q c) := (expTerm_summable c).mul_left (exp c)
  have s := diagonal_sum (t := fun i j => table c j i)
    (fun _ _ => h.nonneg _ _) h.col q (base_bound (ν := ν) hu)
  have w := ((single_sum 3 (P c 3)).sub h.testB_sum).mul_right (B.excessIntegral U)
  rw [sub_self,zero_mul] at w
  have d := s.add w
  rw [add_zero] at d
  refine d.congr_fun fun n => ?_
  have e : target ν (slots c n) (terminal n) U =
      diag (fun i j => table c j i * base ν U i) n :=
    (initial_terminal n).swap.fold (fun i j => table c j i * base ν U i)
  rw [l n U hu,e]

lemma map_equal (hc : 0 < c) (F : Cloud S → Cloud S) (mf : Measurable F)
    (law : ∀ U, MeasurableSet U →
      HasSum (fun n => outcome ν (P c n) (F ∘ sample (n := n)) U)
        (∑' i, Q c i * base ν U i)) :
    (process ν (c+c)).map F = process ν c := by
  have := process_probability ν hc.le
  have := process_probability ν (add_pos hc hc).le
  apply Measure.ext
  intro U hu
  rw [Measure.map_apply mf hu]
  suffices e : (process ν (c+c)).real (F ⁻¹' U) = (process ν c).real U by
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      congrArg ENNReal.ofReal e
  have hn := (law U hu).mul_left (exp (-(c+c)))
  have hl : HasSum (fun n => exp (-(c+c)) * (expTerm (c+c) n *
      ∫ x, hit U (F (sample (n := n) x)) ∂iid ν n))
      ((process ν (c+c)).real (F ⁻¹' U)) := by
    refine (process_sum ν (add_pos hc hc).le (mf hu)).congr_fun fun n => ?_
    rw [mul_assoc]
    congr 1
  have he : exp (-(c+c)) * (∑' i, Q c i * base ν U i) =
      (process ν c).real U := by
    rw [← tsum_mul_left,← (process_sum ν hc.le hu).tsum_eq]
    refine tsum_congr fun i => ?_
    change exp (-(c+c)) * (exp c * expTerm c i * base ν U i) =
      exp (-c) * expTerm c i * base ν U i
    rw [← mul_assoc,← mul_assoc,← Real.exp_add,show -(c+c)+c = -c by ring]
  exact (hl.unique hn).trans he

omit [MeasurableEq S] in
theorem Range.admits [StandardBorelSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (h : Range c) : Admits ν c c := by
  obtain ⟨A,B,T,law⟩ := h.layers ν
  let F := assemble (fun n => (T n).f)
  let G := assemble (fun n => (T n).g)
  have mf : Measurable F := (assemble_thinning (fun n => (T n).fr)).meas
  have mg : Measurable G := (assemble_thinning (fun n => (T n).gr)).meas
  have ef (n : ℕ) : F ∘ sample (n := n) = (T n).f :=
    funext (assemble_sample (fun i => (T i).fr))
  have eg (n : ℕ) : G ∘ sample (n := n) = (T n).g :=
    funext (assemble_sample (fun i => (T i).gr))
  have p (d : Cloud S) : Allocated d (F d) (G d) := by
    have s := (T d.card).part (enum (⟨d,rfl⟩ : Class S d.card))
    rw [enum_sample] at s
    exact s
  refine ⟨h.pos,h.pos,F,G,⟨mf,mg,?_,?_⟩,?_,?_⟩
  · exact fun d => Finset.disjoint_left.mpr fun y hy => (p d y).2 hy
  · exact fun d y => (p d y).1
  · apply map_equal h.pos F mf
    intro U hu
    simp only [ef]
    exact h.sum_left (T := T) (A := A) (fun n => (law n).1) hu
  · apply map_equal h.pos G mg
    intro U hu
    simp only [eg]
    exact h.sum_right (T := T) (B := B) (fun n => (law n).2) hu

end Upper

theorem upper_diagonal {c : ℝ} (h : log 8 ≤ c) : Feasible c c := by
  rcases le_total c 3 with l|r
  · exact Upper.Range.admits uniformInterval ⟨h,l⟩
  exact diagonal_three r

theorem upper_diagonal_maps {c : ℝ} (h : log 8 ≤ c) :
    ∃ A B : Cloud unitInterval → Cloud unitInterval, Partitions A B ∧
      (process uniformInterval (c+c)).map A = process uniformInterval c ∧
      (process uniformInterval (c+c)).map B = process uniformInterval c :=
  (upper_diagonal h).2.2

theorem every_total_above_log {t : ℝ} (h : 2*log 8 ≤ t) :
    ∃ a b : ℝ, a+b = t ∧ Feasible a b :=
  ⟨t/2,t/2,by ring,upper_diagonal (by linarith)⟩

end FinitePoissonSplitting
