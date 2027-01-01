module

public import ThreeFunds

@[expose] public section

/-!
# Count plans for three colors

The plan sends small inputs intact to the unmarked color and contains
only proper subsets above the cutoff. Every positive triple of rates
admits such a plan for all sufficiently large common scale factors.
-/

open Real Set Function Filter FinitePoissonSplitting
noncomputable section
namespace PoissonGroups
namespace Three

variable {a b c : ℝ} {m n : ℕ} {x : Cell}

structure Plan (a b c : ℝ) (m : ℕ) where
  W : Weight
  margins : Margins W a b c
  nonneg : ∀ x, 0 ≤ W x
  low : ∀ x, 0 < W x → total x ≤ m → x = (total x,0,0)
  proper : ∀ x, 0 < W x → m < total x → Proper x

def table (a b c : ℝ) (m : ℕ) : Weight := cleared a b c m + change m (base a b c)

lemma table_low (a b c : ℝ) (h : total x ≤ m) :
    table a b c m x = ∑ p ∈ small m, base a b c p * atom (total p,0,0) x := by
  rw [table,Pi.add_apply,cleared_low _ _ _ h,change_small _ h]
  ring

def Funds.plan (h : Funds a b c m) : Plan a b c m where
  W := table a b c m
  margins := (cleared_margins h.pa h.pb h.pc m).add (change_neutral _ _)
  nonneg x := by
    have pos := base_pos h.pa h.pb h.pc
    by_cases hx : total x ≤ m
    · rw [table_low _ _ _ hx]
      refine Finset.sum_nonneg ?_
      intro p _
      exact mul_nonneg (pos p).le (by unfold atom; split <;> norm_num)
    have hi := not_le.mp hx
    rw [table,Pi.add_apply]
    by_cases safe : Edge m x ∧ total x ≤ 2*m+1
    · have reserve := (h.enough x safe.1 safe.2).trans (h.reserve safe.1)
      have pay := change_cost (fun y => (pos y).le) hi
      linarith
    rw [change_high _ hi]
    exact add_nonneg (h.nonneg x) (Finset.sum_nonneg fun p hp =>
      mul_nonneg (pos p).le (high_nonneg (mem_small.mp hp) safe))
  low x positive hx := by
    by_contra ne
    refine positive.ne' ?_
    rw [table_low _ _ _ hx]
    refine Finset.sum_eq_zero ?_
    intro p _
    have bad : x ≠ (total p,0,0) := by rintro rfl; exact ne rfl
    simp [atom,bad]
  proper x positive hx := by
    by_contra bad
    refine positive.ne' ?_
    rw [table,Pi.add_apply,cleared_proper _ _ _ h.m2 hx bad,change_high _ hx]
    simp only [high_improper bad,mul_zero,Finset.sum_const_zero,add_zero]

theorem plan_eventually (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : 2 ≤ m) :
    ∀ᶠ t : ℝ in atTop, Nonempty (Plan (t*a) (t*b) (t*c) m) := by
  filter_upwards [funds_eventually ha hb hc hm] with t h using ⟨h.plan⟩

namespace Plan

variable (T : Plan a b c m)

abbrev Menu (T : Plan a b c m) (n : ℕ) := {x : Cell // total x = n ∧ 0 < T.W x}

instance (n : ℕ) : Fintype (T.Menu n) := by
  have h : {x | total x = n ∧ 0 < T.W x}.Finite :=
    (small n).finite_toSet.subset fun x hx => mem_small.mpr (le_of_eq hx.1)
  exact h.fintype

lemma sum (n : ℕ) : ∑ j : T.Menu n, T.W j.val = expTerm (a+(b+c)) n := by
  let k (i : ℕ) : ℝ := if i = n then 1 else 0
  have bd (i) : ‖k i‖ ≤ 1 := by unfold k; split <;> simp
  have h := T.margins.N k bd
  have eq : ∑' i, expTerm (a+(b+c)) i * k i = expTerm (a+(b+c)) n := by
    rw [tsum_eq_single n]
    · simp [k]
    intro i hi
    simp [k,hi]
  rw [eq,exp_zero,one_mul] at h
  have inj : Injective (fun j : T.Menu n => j.val) := Subtype.val_injective
  have no : ∀ x ∉ range (fun j : T.Menu n => j.val), T.W x * k (total x) = 0 := by
    intro x hx
    by_cases t : total x = n
    · have z : T.W x = 0 := le_antisymm
        (not_lt.mp fun hp => hx ⟨⟨x,t,hp⟩,rfl⟩) (T.nonneg x)
      rw [z,zero_mul]
    simp [k,t]
  have p := (inj.hasSum_iff no).mpr h
  rw [← p.tsum_eq,tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => by
    simp [Function.comp,k,i.property.1]

lemma regroup {f : Cell → ℝ} {s : ℝ}
    (hs : HasSum (fun x => T.W x * f x) s) :
    HasSum (fun n => ∑ j : T.Menu n, T.W j.val * f j.val) s := by
  refine (hs.tsum_fiberwise total).congr_fun ?_
  intro n
  let e : T.Menu n → ↥(total ⁻¹' {n}) := fun j => ⟨j.val,j.property.1⟩
  have inj : Injective e := fun _ _ h => Subtype.ext (congrArg (fun y : ↥(total ⁻¹' {n}) => y.val) h)
  have no : ∀ x ∉ range e, T.W x.val * f x.val = 0 := by
    intro x hx
    have z : T.W x.val = 0 := le_antisymm (not_lt.mp fun hp =>
      hx ⟨⟨x.val,x.property,hp⟩,rfl⟩) (T.nonneg _)
    rw [z,zero_mul]
  have sub := (inj.hasSum_iff no).mp (hasSum_fintype _)
  exact sub.tsum_eq.symm

end Plan
end Three
end PoissonGroups
