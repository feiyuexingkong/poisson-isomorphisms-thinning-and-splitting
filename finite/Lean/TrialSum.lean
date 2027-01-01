module

public import UpperSplit

@[expose] public section

/-!
# Summing a family of deterministic layers

Residual terms may involve more than one tested endpoint and the
two output rates need not agree. It suffices that each residual
series sums to zero for every measurable output event.
-/
open MeasureTheory Set Filter Function Real IIDCloud PoissonGroups
open scoped ENNReal
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {a b : ℝ}

def slice (t : Table) (n : ℕ) (k : Slot n) := t k.val (n-k.val)

structure Margins (a b : ℝ) (t : Table) : Prop where
  apos : 0 < a
  bpos : 0 < b
  nonneg : ∀ i j, 0 ≤ t i j
  row : ∀ i, HasSum (t i) (exp b * expTerm a i)
  col : ∀ j, HasSum (fun i => t i j) (exp a * expTerm b j)

variable [MeasurableEq S] [IsProbabilityMeasure ν]

lemma map_from_layers (ha : 0 < a) (hb : 0 < b) (F : Cloud S → Cloud S) (mf : Measurable F)
    (law : ∀ U, MeasurableSet U →
      HasSum (fun n => outcome ν (expTerm (a+b) n) (F ∘ sample (n := n)) U)
        (∑' i, exp b * expTerm a i * base ν U i)) :
    (process ν (a+b)).map F = process ν a := by
  have := process_probability ν ha.le
  have := process_probability ν (add_pos ha hb).le
  apply Measure.ext
  intro U hu
  rw [Measure.map_apply mf hu]
  suffices e : (process ν (a+b)).real (F ⁻¹' U) = (process ν a).real U by
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      congrArg ENNReal.ofReal e
  have hn := (law U hu).mul_left (exp (-(a+b)))
  have hl : HasSum (fun n => exp (-(a+b)) * (expTerm (a+b) n *
      ∫ x, hit U (F (sample (n := n) x)) ∂iid ν n))
      ((process ν (a+b)).real (F ⁻¹' U)) := by
    refine (process_sum ν (add_pos ha hb).le (mf hu)).congr_fun fun n => ?_
    rw [mul_assoc]
    congr 1
  have he : exp (-(a+b)) * (∑' i, exp b * expTerm a i * base ν U i) =
      (process ν a).real U := by
    rw [← tsum_mul_left,← (process_sum ν ha.le hu).tsum_eq]
    refine tsum_congr fun i => ?_
    change exp (-(a+b)) * (exp b * expTerm a i * base ν U i) =
      exp (-a) * expTerm a i * base ν U i
    rw [← mul_assoc,← mul_assoc,← Real.exp_add,show -(a+b)+b = -a by ring]
  exact (hl.unique hn).trans he

variable {t : Table}

omit [MeasurableEq S] in
theorem Margins.admits [StandardBorelSpace S] (h : Margins a b t)
    (T : ∀ n, Outputs S n)
    (l : ∀ U, MeasurableSet U →
      HasSum (fun n => outcome ν (expTerm (a+b) n) (T n).f U -
        target ν (slice t n) (initial n) U) 0)
    (r : ∀ U, MeasurableSet U →
      HasSum (fun n => outcome ν (expTerm (a+b) n) (T n).g U -
        target ν (slice t n) (terminal n) U) 0) :
    Admits ν a b := by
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
  refine ⟨h.apos,h.bpos,F,G,⟨mf,mg,?_,?_⟩,?_,?_⟩
  · exact fun d => Finset.disjoint_left.mpr fun y hy => (p d y).2 hy
  · exact fun d y => (p d y).1
  · apply map_from_layers h.apos h.bpos F mf
    intro U hu
    have s := (l U hu).add (Upper.diagonal_sum h.nonneg h.row
      ((expTerm_summable a).mul_left (exp b)) (base_bound (ν := ν) hu))
    rw [zero_add] at s
    refine s.congr_fun fun n => ?_
    have e : target ν (slice t n) (initial n) U =
        diag (fun i j => t i j * base ν U i) n :=
      (initial_terminal n).fold (fun i j => t i j * base ν U i)
    rw [ef,e,sub_add_cancel]
  · rw [add_comm a b]
    apply map_from_layers h.bpos h.apos G mg
    intro U hu
    have s := (r U hu).add (Upper.diagonal_sum (t := fun i j => t j i)
      (fun _ _ => h.nonneg _ _) h.col ((expTerm_summable b).mul_left (exp a))
      (base_bound (ν := ν) hu))
    rw [zero_add] at s
    refine s.congr_fun fun n => ?_
    have e : target ν (slice t n) (terminal n) U =
        diag (fun i j => t j i * base ν U i) n :=
      (initial_terminal n).swap.fold (fun i j => t j i * base ν U i)
    rw [eg,e,sub_add_cancel,add_comm b a]

omit [MeasurableEq S] in
lemma tiny_target (ν : Measure S) {n : ℕ} (hn : n ≤ 1)
    (t : Table) (d : diag t n = expTerm (a+b) n) (z : n = 1 → t 0 1 = 0)
    (L : Side n) (U : Set (Cloud S)) :
    target ν (slice t n) L U = expTerm (a+b) n * base ν U (L.size (initial n).all) := by
  have vi : (initial n).all.val = n := (initial n).all_size
  have si : slice t n (initial n).all = expTerm (a+b) n := by
    rw [slice,vi,Nat.sub_self,← d]
    interval_cases n
    · simp [diag]
    · norm_num [diag,Finset.sum_range_succ,z rfl]
  unfold target
  rw [Finset.sum_eq_single (initial n).all]
  · rw [si]
  · intro k _ hk
    have r : k.val ≠ n := fun e => hk (Fin.ext (e.trans vi.symm))
    rw [slice,show k.val = 0 by omega,show n-0 = 1 by omega,z (by omega),zero_mul]
  · simp

lemma tiny_outputs {n : ℕ} (hn : n ≤ 1) (t : Table)
    (d : diag t n = expTerm (a+b) n) (z : n = 1 → t 0 1 = 0) (U : Set (Cloud S)) :
    outcome ν (expTerm (a+b) n) (trivialLayer S n).f U = target ν (slice t n) (initial n) U ∧
    outcome ν (expTerm (a+b) n) (trivialLayer S n).g U = target ν (slice t n) (terminal n) U := by
  rw [tiny_target ν hn _ d z,tiny_target ν hn _ d z,(initial n).all_size,
    (initial_terminal n).all_zero]
  refine ⟨rfl,?_⟩
  simp [trivialLayer,outcome,PoissonGroups.base,score,sample_empty]

end Trial
end FinitePoissonSplitting
