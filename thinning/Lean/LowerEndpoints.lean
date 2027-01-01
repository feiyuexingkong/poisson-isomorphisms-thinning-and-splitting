module

public import UpperEndpoints

@[expose] public section

/-!
# The lower endpoint as the inverse singleton probability
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

variable {m k j : ℕ}

def lower (m : ℕ) (a : ℝ) (k : ℕ) :=
  sInf {x : ℝ | x ∈ Icc 0 1 ∧ pois x 1 = mixed m a k}

lemma monotone_p1 : StrictMonoOn (fun x => pois x 1) (Icc (0:ℝ) 1) :=
  fun _ hy _ hx lt => low_single (hy.1.trans_lt lt) hx.2 lt

lemma upper_mem (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) (hk : 2*k < m) :
    upper m a k ∈ Icc (0:ℝ) 1 :=
  ⟨(upper_pos hm ha l hk).le,(upper_le hm ha hk).trans ((U_lt_self ha).le.trans
    ((small hm l).trans (by norm_num)))⟩

lemma lower_spec (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) (hk : 2*k < m) :
    lower m a k ∈ Icc (0:ℝ) 1 ∧ pois (lower m a k) 1 = mixed m a k := by
  let t := upper m a k
  let g : ℝ → ℝ := fun b => pois b 1
  have m' := upper_mem hm ha l hk
  have c : ContinuousOn g (Icc 0 t) := by
    simp only [g,pois_one]
    fun_prop
  have q : mixed m a k ∈ Icc (g 0) (g t) := by
    exact ⟨by simpa [g] using nonneg_mixed hm ha k,(upper_gaps hm ha l hk).1.le⟩
  obtain ⟨y,h,e⟩ := intermediate_value_Icc m'.1 c q
  have v : y ∈ Icc (0:ℝ) 1 := ⟨h.1,h.2.trans m'.2⟩
  have p : IsLeast {x : ℝ | x ∈ Icc 0 1 ∧ pois x 1 = mixed m a k} y := by
    refine ⟨⟨v,e⟩,?_⟩
    rintro x ⟨hx,kx⟩
    exact (monotone_p1.injOn v hx (e.trans kx.symm)).le
  rw [lower,p.csInf_eq]
  exact p.1

lemma strict_endpoints (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) (hk : 2*k < m) :
    lower m a k < upper m a k := by
  obtain ⟨b,p⟩ := lower_spec hm ha l hk
  exact (monotone_p1.lt_iff_lt b (upper_mem hm ha l hk)).mp
    (p.trans_lt (upper_gaps hm ha l hk).1)

lemma separated (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m) (e : k < j) (hj : 2*j < m) :
    upper m a k < lower m a j := by
  have hk : 2*k < m := by omega
  obtain ⟨b,p⟩ := lower_spec hm ha l hj
  apply (monotone_p1.lt_iff_lt (upper_mem hm ha l hk) b).mp
  have q : mixed m a (k+1) ≤ mixed m a j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast
      (show k+1 ≤ j from e)) (card_pos hm).le) (orbit_pos hm ha 2).le
  exact (upper_gaps hm ha l hk).2.trans_le (q.trans_eq p.symm)

end Tori.Bands
end EquivariantThinning
