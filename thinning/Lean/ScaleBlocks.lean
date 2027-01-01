module

public import TripleResources

@[expose] public section

/-!
# Overlapping blocks of singleton supplies in scale coordinates
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

def innerWidth (m : ℕ) (a : ℝ) := 1/2 + slots m a * (a/m)
def outerWidth (m : ℕ) (a : ℝ) := 1/2 + tail (pois a) 3 / (m * orbit m a 2)

def Block (m : ℕ) (a b : ℝ) (k t : ℕ) :=
  scale m a b - k - t * (a/m) ∈ Icc (0:ℝ) (1/2)

namespace Window
variable (w : Window m a b)
include w

lemma step : a / m ∈ Ioc (0:ℝ) (1/2) := by
  have p : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := w.width; omega)
  exact ⟨div_pos w.pos w.real_card,(div_le_self w.pos.le p).trans (w.small.trans (by norm_num))⟩

lemma block (e : scale m a b ∈ Icc (k:ℝ) (k + innerWidth m a)) :
    ∃ t ≤ slots m a, Block m a b k t := by
  let v := scale m a b - k
  have p : 0 ≤ v := sub_nonneg.mpr e.1
  by_cases q : slots m a * (a/m) ≤ v
  · refine ⟨slots m a,le_rfl,sub_nonneg.mpr q,?_⟩
    have u := e.2
    unfold innerWidth at u
    linarith only [u]
  have l : 0 ≤ v / (a/m) := div_nonneg p w.step.1.le
  let t := ⌊v / (a/m)⌋₊
  have h : (t:ℝ) ≤ v / (a/m) := Nat.floor_le l
  have ht : (t:ℝ) ≤ slots m a := h.trans ((div_le_iff₀ w.step.1).mpr (not_le.mp q).le)
  have vlt := (div_lt_iff₀ w.step.1).mp (Nat.lt_floor_add_one (v / (a/m)))
  change v < ((t:ℝ)+1)*_ at vlt
  exact ⟨t,by exact_mod_cast ht,sub_nonneg.mpr ((le_div_iff₀ w.step.1).mp h),
    (show v - t * (a/m) ≤ 1/2 by linarith only [vlt,w.step.2])⟩

lemma amount (e : Block m a b k t) :
    orbit m b 1 - k * orbit m a 2 - t * orbit m a 3 ∈ Icc 0 (orbit m a 2 / 2) := by
  have p := (orbit_pos w.card w.pos 2).le
  have q : orbit m a 2 * scale m a b = orbit m b 1 := by
    rw [← slot_scale w.card w.pos,pois_one,orbit,pow_one]
    ring
  rw [← q,orbit_succ m a 2]
  exact ⟨by linarith only [mul_nonneg p e.1],
    by linarith only [mul_le_mul_of_nonneg_left e.2 p]⟩

end Window

end EquivariantThinning.Tori.Large
