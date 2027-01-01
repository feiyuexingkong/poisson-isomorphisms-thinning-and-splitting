module

public import ThreeBase

@[expose] public section

/-!
# Clearing a large axis by four-cell moves

The n-th move charges the pair (n,0,0), (n-1,1,1) and credits
(n,0,1), (n-1,1,0). The four projections are unchanged exactly.
-/

open Real Set Function Filter FinitePoissonSplitting
noncomputable section
namespace PoissonGroups
namespace Three

variable {a b c : ℝ} {m : ℕ} {x : Cell}

def line (j k : ℕ) (v : ℕ → ℝ) (x : Cell) := if x.2 = (j,k) then v x.1 else 0

def cost (a : ℝ) (m n : ℕ) := if m < n then expTerm a n else 0

def axis (a : ℝ) (m : ℕ) (x : Cell) :=
  line 0 1 (cost a m) x + line 1 0 (fun i => cost a m (i+1)) x -
    line 0 0 (cost a m) x - line 1 1 (fun i => cost a m (i+1)) x

lemma cost_pos (ha : 0 < a) (m i : ℕ) : 0 ≤ cost a m i := by
  unfold cost
  split
  · exact (expTerm_pos ha _).le
  exact le_rfl

lemma cost_bound (ha : 0 < a) (m i : ℕ) : cost a m i ≤ expTerm a i := by
  unfold cost
  split
  · exact le_rfl
  exact (expTerm_pos ha _).le

lemma cost_sum (ha : 0 < a) (m : ℕ) : Summable (fun i => cost a m (i+1)) := by
  have h : Summable (cost a m) :=
    Summable.of_nonneg_of_le (cost_pos ha m) (cost_bound ha m) (expTerm_summable a)
  exact h.comp_injective (fun _ _ e => Nat.add_right_cancel e)

lemma line_sum {j k : ℕ} {v : ℕ → ℝ} {f : Cell → ℝ} {s : ℝ}
    (h : HasSum (fun i => v i * f (i,j,k)) s) :
    HasSum (fun x => line j k v x * f x) s := by
  have inj : Injective (fun i : ℕ => (i,j,k)) := fun _ _ e => congrArg Prod.fst e
  refine (inj.hasSum_iff ?_).mp ?_
  · intro x hx
    have ne : x.2 ≠ (j,k) := fun e => hx ⟨x.1,Prod.ext rfl e.symm⟩
    simp [line,ne]
  simpa only [Function.comp_def,line,ite_true] using h

lemma axis_neutral (ha : 0 < a) (m : ℕ) : Neutral (axis a m) := by
  intro p hp f hf
  let q i := cost a m (i+1)
  have s (g : ℕ → Cell) : Summable (fun i => q i * f (p (g i))) := by
    apply Summable.of_norm_bounded (cost_sum ha m)
    intro i
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ q i from cost_pos ha _ _)]
    exact mul_le_of_le_one_right (cost_pos ha _ _) (hf _)
  have hs (j k : ℕ) :
      HasSum (fun x => line j k (cost a m) x * f (p x))
        (∑' i, q i * f (p (i+1,j,k))) := by
    apply line_sum
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one,Finset.sum_singleton,cost,Nat.not_lt_zero,ite_false,
      zero_mul,sub_zero]
    exact (s (fun i => (i+1,j,k))).hasSum
  have hs' (j k : ℕ) :
      HasSum (fun x => line j k q x * f (p x)) (∑' i, q i * f (p (i,j,k))) :=
    line_sum (s (fun i => (i,j,k))).hasSum
  have h := (((hs 0 1).add (hs' 1 0)).sub (hs 0 0)).sub (hs' 1 1)
  have eq : (∑' i, q i * f (p (i+1,0,1))) + (∑' i, q i * f (p (i,1,0))) -
      (∑' i, q i * f (p (i+1,0,0))) - (∑' i, q i * f (p (i,1,1))) = 0 := by
    rcases hp with rfl|rfl|rfl|rfl <;> simp only [first,second,third,total,Nat.zero_add,
      Nat.add_zero] <;> ring
  rw [eq] at h
  simpa only [axis,sub_mul,add_mul] using h

def cycle : Cell ≃ Cell where
  toFun x := (x.2.1,x.2.2,x.1)
  invFun x := (x.2.2,x.1,x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma cycle_total (x : Cell) : total (cycle x) = total x := by
  change x.2.1 + (x.2.2 + x.1) = x.1 + (x.2.1 + x.2.2)
  omega

lemma Neutral.cycle {W : Weight} (h : Neutral W) :
    Neutral (W ∘ Three.cycle) := by
  intro p hp f hf
  have c : Coordinate (p ∘ Three.cycle.symm) := by
    rcases hp with rfl|rfl|rfl|rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (funext fun x => (cycle_total _).symm.trans
        (congrArg total (Three.cycle.apply_symm_apply x)))))
  have l := h _ c f hf
  have e := (Three.cycle.hasSum_iff).mpr l
  simpa only [Function.comp_def,Equiv.symm_apply_apply] using e

end Three
end PoissonGroups
