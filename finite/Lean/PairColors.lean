module

public import RegularMean

@[expose] public section

/-! # Exactly equiprobable colors on an atomless standard Borel space -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {k : ℕ}

def shade (k : ℕ) (u : ℝ) := ⌈(k:ℝ) * wrap u⌉₊

lemma shade_meas (k : ℕ) : Measurable (shade k) :=
  (measurable_const.mul (Measurable.ite (measurableSet_eq_fun measurable_fract measurable_const)
    measurable_const measurable_fract)).nat_ceil

lemma shade_pos (hk : 0 < k) (x : ℝ) : 0 < shade k x :=
  Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hk) (wrap_range x).1)

lemma shade_le (k : ℕ) (x : ℝ) : shade k x ≤ k :=
  Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg k) (wrap_range x).2)

def matched (c : S → ℕ) (x y : S) : ℝ := if c x = c y then 1 else 0

lemma matched_meas {c : S → ℕ} (mc : Measurable c) : Measurable (uncurry (matched c)) :=
  Measurable.ite (measurableSet_eq_fun (mc.comp measurable_fst) (mc.comp measurable_snd))
    measurable_const measurable_const

lemma shade_integral (hk : 0 < k) (u : ℝ) :
    (∫ x, matched (shade k) u x ∂unitLaw) = 1 / (k:ℝ) := by
  let i := shade k u
  have hi : 0 < i := shade_pos hk u
  have ik : i ≤ k := shade_le k u
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  let l : ℝ := ((i-1:ℕ) : ℝ)/k
  let r : ℝ := (i:ℝ)/k
  have left : 0 ≤ l := div_nonneg (Nat.cast_nonneg _) h.le
  have right : r ≤ 1 := (div_le_one h).mpr (Nat.cast_le.mpr ik)
  have e : r-l = 1/(k:ℝ) := by
    unfold r l
    rw [Nat.cast_sub hi,Nat.cast_one]
    ring
  have order := sub_nonneg.mp (e.trans_ge (by positivity))
  have eq (x) : matched (shade k) u x = gate l r (0+x) := by
    have v : wrap x ∈ Ioc l r ↔ shade k u = shade k x := by
      change ((i-1:ℕ) : ℝ)/k < wrap x ∧ wrap x ≤ (i:ℝ)/k ↔ i = ⌈(k:ℝ)*wrap x⌉₊
      rw [eq_comm,Nat.ceil_eq_iff hi.ne',div_lt_iff₀ h,le_div_iff₀ h,mul_comm (k:ℝ)]
    unfold matched gate hit
    simp only [zero_add,Set.indicator,v]
  simp_rw [eq]
  exact (gate_mean left right order 0).trans e

structure Paint (ν : Measure S) (k : ℕ) where
  c : S → ℕ
  meas : Measurable c
  pos : ∀ x, 0 < c x
  le : ∀ x, c x ≤ k
  uniform : ∀ x, (∫ y, matched c x y ∂ν) = 1 / (k:ℝ)

def colors (d : Source ν) (hk : 0 < k) : Paint ν k where
  c := shade k ∘ d.tag
  meas := (shade_meas k).comp d.tag_mp.measurable
  pos _ := shade_pos hk _
  le _ := shade_le _ _
  uniform x := by
    have m : Measurable (matched (shade k) (d.tag x)) :=
      (matched_meas (shade_meas k)).comp measurable_prodMk_left
    exact (pull d.tag_mp m).trans (shade_integral hk _)

namespace Paint
variable (C : Paint ν k)

def same : Graph S where
  edge := matched C.c
  meas := matched_meas C.meas
  symm x y := by simp [matched,eq_comm]
  binary x y := by by_cases h : C.c x = C.c y <;> simp [matched,h]

def unlike : Graph S where
  edge x y := 1-C.same.edge x y
  meas := by
    change Measurable (fun p : S × S => 1 - C.same.edge p.1 p.2)
    exact measurable_const.sub (C.same.proj measurable_fst measurable_snd)
  symm x y := congrArg (1 - ·) (C.same.symm x y)
  binary x y := by rcases C.same.binary x y with h|h <;> simp [h]

lemma same_regular : Regular ν C.same (1/(k:ℝ)) := C.uniform

lemma like (x y) : C.same.edge x y = if C.c x = C.c y then 1 else 0 := rfl

lemma unlike_regular [IsProbabilityMeasure ν] : Regular ν C.unlike (1-1/(k:ℝ)) := by
  intro x
  change (∫ y, 1-C.same.edge x y ∂ν) = _
  have it : Integrable (C.same.edge x) ν := C.same.edge_it (x := fun _ => x) measurable_const measurable_id
  rw [integral_sub (integrable_const _) it,
    integral_const,probReal_univ,one_smul]
  exact congrArg (1-·) (C.same_regular x)

end Paint

end Pairs
end FinitePoissonSplitting
