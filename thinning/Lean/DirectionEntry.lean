module

public import UpperDirection

@[expose] public section

/-!
# Each band is entered once on a prescribed direction
-/
open Real Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Bands
open Counts TV

variable {a b x v : ℝ}

variable {m k j : ℕ} {f : ℝ → ℝ} {y : ℝ}

def cap (m : ℕ) : ℝ := 1 / m

lemma cap_pos (hm : 2 ≤ m) : 0 < cap m := one_div_pos.mpr (card_pos hm)

lemma cap_small (hm : 2 ≤ m) : cap m ≤ 1/2 := small hm le_rfl

structure Direction (m : ℕ) (f : ℝ → ℝ) : Prop where
  card : 2 ≤ m
  cont : Continuous f
  pos : ∀ x, 0 < x → 0 < f x
  mono : Monotone f
  ratio : ∀ x y, 0 < x → x ≤ y → f y / y ≤ f x / x
  tip : f (cap m) < upper m (cap m) 0

namespace Direction

variable (d : Direction m f)
include d

lemma target_small : f (cap m) < cap m :=
  d.tip.trans ((upper_le d.card (cap_pos d.card) (by have := d.card; omega)).trans_lt
    (U_lt_self (cap_pos d.card)))

lemma target_mem (hx : 0 < x) (t : x ≤ cap m) : f x ∈ Icc (0:ℝ) 1 :=
  ⟨(d.pos _ hx).le,((d.mono t).trans d.target_small.le).trans ((cap_small d.card).trans
    (by norm_num))⟩

lemma below (hk : 2*k < m) : upper m (f (cap m)) k < f (f (cap m)) := by
  let t := f (cap m)
  have p : 0 < t := d.pos _ (cap_pos d.card)
  have y : cap m < 1 := (cap_small d.card).trans_lt (by norm_num)
  have z : t < t / cap m := (lt_div_iff₀ (cap_pos d.card)).mpr
    (mul_lt_of_lt_one_right p y)
  have q : t ≤ f t / t := z.le.trans (d.ratio _ _ p d.target_small.le)
  have l := (le_div_iff₀ p).mp q
  exact (upper_le d.card p hk).trans_lt ((U_upper p.le).trans_lt (show t^2/2 < f t by
    nlinarith only [p,l]))

lemma tip_lt (hk : 2*k < m) : f (cap m) < upper m (cap m) k := by
  by_cases h : k = 0
  · rw [h]
    exact d.tip
  exact (d.tip.trans (separated d.card (cap_pos d.card) le_rfl
    (Nat.pos_of_ne_zero h) hk)).trans (strict_endpoints d.card (cap_pos d.card) le_rfl hk)

lemma enter (hk : 2*k < m) :
    ∃ e, 0 < e ∧ e < cap m ∧ f e = upper m e k := by
  let t := f (cap m)
  have p : 0 < t := d.pos _ (cap_pos d.card)
  have q : ContinuousOn (fun x => upper m x k - f x) (Icc t (cap m)) := by
    refine (ContinuousOn.sub (f := fun x => upper m x k) ?_ d.cont.continuousOn)
    exact (curve_continuous (coefficient_mem d.card hk).1 p.le).congr
      (fun _ h => upper_curve d.card hk (p.le.trans h.1))
  obtain ⟨e,u,w⟩ := intermediate_value_Icc d.target_small.le q
    (show (0:ℝ) ∈ Icc (upper m t k - f t) (upper m (cap m) k - t) from
      ⟨sub_nonpos.mpr (d.below hk).le,sub_nonneg.mpr (d.tip_lt hk).le⟩)
  have eq := (sub_eq_zero.mp w).symm
  refine ⟨e,p.trans_le u.1,lt_of_le_of_ne u.2 ?_,eq⟩
  rintro rfl
  exact (d.tip_lt hk).ne eq

lemma entry_iff (hk : 2*k < m) (hx : 0 < x) (hy : 0 < y) (e : f y = upper m y k) :
    f x ≤ upper m x k ↔ y ≤ x := by
  rcases lt_trichotomy x y with t|rfl|t
  · have z := upper_secant d.card hk hx t
    rw [← e] at z
    exact iff_of_false ((div_lt_div_iff_of_pos_right hx).mp
      (z.trans_le (d.ratio x y hx t.le))).not_ge t.not_ge
  · exact iff_of_true e.le le_rfl
  · have z := upper_secant d.card hk hy t
    rw [← e] at z
    exact iff_of_true ((div_lt_div_iff_of_pos_right hx).mp
      ((d.ratio y x hy t.le).trans_lt z)).le t.le

end Direction

end Tori.Bands
end EquivariantThinning
