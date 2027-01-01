module

public import KeyCode
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.ZMod.Defs

@[expose] public section

/-! # Cyclic inspection avoiding repeated keys -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


open Fin.CommRing
variable {n : ℕ}

def walk (t : Tags (n+1)) (d : ℕ) : Perm (n+1) :=
  ((Tuple.sort t).symm.trans (Equiv.addRight (d : Fin (n+1)))).trans (Tuple.sort t)

lemma walk_apply (t : Tags (n+1)) (d : ℕ) (a : Fin (n+1)) :
    walk t d a = Tuple.sort t ((Tuple.sort t).symm a + (d : Fin (n+1))) := rfl

@[simp] lemma walk_zero (t : Tags (n+1)) (a : Fin (n+1)) : walk t 0 a = a := by
  simp [walk_apply]

lemma walk_add (t : Tags (n+1)) (d e : ℕ) (a : Fin (n+1)) :
    walk t e (walk t d a) = walk t (d+e) a := by
  simp [walk_apply,add_assoc]

lemma sort_fiber (π : Perm n) : MeasurableSet {t : Tags n | π = Tuple.sort t} := by
  simp only [Tuple.eq_sort_iff,ofPred_and]
  apply MeasurableSet.inter
  · change MeasurableSet {t : Tags n | ∀ i j, i ≤ j → t (π i) ≤ t (π j)}
    simp only [ofPred_forall]
    exact .iInter fun _ => .iInter fun _ => .iInter fun _ =>
      measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  · change MeasurableSet {t : Tags n | ∀ i j, i ≤ j → t (π i) = t (π j) → π i ≤ π j}
    rw [ofPred_forall]
    refine .iInter fun i => ?_
    rw [ofPred_forall]
    refine .iInter fun j => ?_
    by_cases hij : i ≤ j
    · by_cases h : π i ≤ π j
      · simp [h]
      · simp only [hij,forall_const,h,imp_false]
        exact (measurableSet_eq_fun (show Measurable (fun t : Tags n => t (π i)) from measurable_pi_apply _) (measurable_pi_apply (π j))).compl
    · simp [hij]

lemma walk_meas (d : ℕ) (a : Fin (n+1)) : Measurable (fun t => walk t d a) := by
  apply measurable_to_countable'
  intro b
  let f (π : Perm (n+1)) := π (π.symm a + (d : Fin (n+1)))
  have h : (fun t => walk t d a) ⁻¹' {b} =
      ⋃ π : Perm (n+1), {t | π = Tuple.sort t} ∩ { _t : Tags (n+1) | f π = b} := by
    ext t
    simp [walk_apply,f]
  rw [h]
  refine .iUnion fun π => (sort_fiber π).inter ?_
  by_cases h : f π = b <;> simp [h]

lemma walk_perm {t : Tags (n+1)} (ht : Injective t) (π : Perm (n+1)) (d : ℕ)
    (a : Fin (n+1)) : π (walk (t ∘ π) d a) = walk t d (π a) := by
  have e (j : Fin (n+1)) : π (Tuple.sort (t ∘ π) j) = Tuple.sort t j :=
    ht (congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := t) (σ := π)) j)
  have u : (Tuple.sort (t ∘ π)).symm a = (Tuple.sort t).symm (π a) := by
    apply (Tuple.sort t).injective
    rw [← e,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [walk_apply,walk_apply,e,u]

theorem walk_ne (t : Tags (n+1)) (a : Fin (n+1)) {d : ℕ} (h : 0 < d) (u : d ≤ n) :
    walk t d a ≠ a := by
  intro e
  have v := congrArg (Tuple.sort t).symm e
  simp only [walk_apply,Equiv.symm_apply_apply,add_eq_left] at v
  have w := congrArg Fin.val v
  rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at w
  exact h.ne' w

lemma rank_sep {t : Tags (n+1)} (ht : Injective t) {i j : Fin (n+1)}
    (h : i.val+1 < j.val) :
    key (skipAt t (Tuple.sort t i)) ≠ key (skipAt t (Tuple.sort t j)) := by
  let b : Fin (n+1) := ⟨i.val+1,by omega⟩
  have l : i < b := Nat.lt_succ_self _
  have r : b < j := h
  have hs := (Tuple.monotone_sort t).strictMono_of_injective
    (ht.comp (Tuple.sort t).injective)
  exact separated (hs l) (hs r)

lemma key_walk_ne {t : Tags (n+1)} (ht : Injective t) (a : Fin (n+1)) {d e : ℕ}
    (hd : d+1 < e) (he : e+1 < n+1) :
    key (skipAt t (walk t d a)) ≠ key (skipAt t (walk t e a)) := by
  let i := (Tuple.sort t).symm a
  have u : (i + (d : Fin (n+1))).val + 1 < (i + (e : Fin (n+1))).val ∨
      (i + (e : Fin (n+1))).val + 1 < (i + (d : Fin (n+1))).val := by
    simp only [Fin.val_add_eq_ite,Fin.val_natCast,Nat.mod_eq_of_lt (show d < n+1 by omega),
      Nat.mod_eq_of_lt (show e < n+1 by omega)]
    split_ifs <;> omega
  rcases u with l|r
  · exact rank_sep ht l
  · exact (rank_sep ht r).symm

end Roles
end FinitePoissonSplitting
