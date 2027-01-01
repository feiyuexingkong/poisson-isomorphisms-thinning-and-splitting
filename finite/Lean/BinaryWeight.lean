module

public import PairOverlap

@[expose] public section

/-! # A triple choice for a regular bipartite pair event -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {s : ℝ}

def scale (s : ℝ) := 4/((1+s)*(2-s))
def reward (s : ℝ) := 2/(1+s)

namespace Binary
variable (D : Binary ν s)

include D in
lemma scale_bound : 0 ≤ scale s ∧ scale s ≤ 2 := by
  have h : 2 ≤ (1+s)*(2-s) := by nlinarith [D.lo,D.hi]
  unfold scale
  constructor
  · exact div_nonneg (by norm_num) (by linarith)
  · exact (div_le_iff₀ (by linarith)).mpr (by linarith)

include D in
lemma paid : scale s * (1-s/2) = reward s := by
  have a : 0 < 1+s := by linarith [D.lo]
  have b : 0 < 2-s := by linarith [D.hi]
  unfold scale reward
  field_simp
  ring

def unionRate (x y z : S) := D.T.edge x z + D.T.edge y z - D.T.edge x z * D.T.edge y z

def own (x y z : S) :=
  3-2*D.colors.same.edge x z - scale s *
    (D.unionRate x y z + D.colors.same.edge x z * D.overlap x y -
      (D.overlap x z + D.overlap y z)/2)

def cross (x y z : S) :=
  scale s * D.T.edge x y * (1-(D.T.edge x z + D.T.edge y z)/2)

def choose (x y z : S) :=
  if D.colors.c x = D.colors.c y then D.own x y z else D.cross x y z

lemma mono {x y z} (a : D.colors.c x = D.colors.c y) (b : D.colors.c x = D.colors.c z) :
    D.choose x y z = 1 - scale s * (D.overlap x y - (D.overlap x z + D.overlap y z)/2) := by
  simp only [choose,ite_eq_left a,own,D.colors.like x z,ite_eq_left b,unionRate,
    D.off x z b,D.off y z (a.symm.trans b)]
  ring

lemma majority {x y z} (a : D.colors.c x = D.colors.c y) (b : D.colors.c x ≠ D.colors.c z) :
    D.choose x y z = 3 - scale s * D.unionRate x y z := by
  have c : D.colors.c y ≠ D.colors.c z := a.symm.trans_ne b
  simp only [choose,ite_eq_left a,own,D.colors.like x z,ite_eq_right b,D.overlap_off b,
    D.overlap_off c]
  ring

lemma choose_symm (x y z) : D.choose x y z = D.choose y x z := by
  by_cases a : D.colors.c x = D.colors.c y
  · by_cases b : D.colors.c x = D.colors.c z
    · rw [D.mono a b,D.mono a.symm (a.symm.trans b),D.overlap_symm x y]
      ring
    · rw [D.majority a b,D.majority a.symm (a.symm.trans_ne b)]
      unfold unionRate
      ring
  · rw [choose,choose,ite_eq_right a,ite_eq_right (Ne.symm a),cross,cross,D.T.symm x y]
    ring

lemma balance_same {x y z} (h : D.colors.c x = D.colors.c y) :
    D.choose x y z + D.choose y z x + D.choose z x y = 3 := by
  by_cases b : D.colors.c x = D.colors.c z
  · rw [D.mono h b,D.mono (h.symm.trans b) h.symm,D.mono b.symm (b.symm.trans h),
      D.overlap_symm y x,D.overlap_symm z x,D.overlap_symm z y]
    ring
  · rw [D.majority h b]
    have q : D.colors.c y ≠ D.colors.c z := h.symm.trans_ne b
    rw [choose,ite_eq_right q,choose,ite_eq_right (Ne.symm b),cross,cross,
      D.off y x h.symm,D.off x y h,D.T.symm z y,D.T.symm z x]
    unfold unionRate
    ring

lemma balance (x y z) :
    D.choose x y z + D.choose y z x + D.choose z x y = 3 := by
  by_cases h : D.colors.c x = D.colors.c y
  · exact D.balance_same h
  by_cases b : D.colors.c x = D.colors.c z
  · linarith [D.balance_same (z := y) b.symm]
  · linarith [D.balance_same (z := x) (D.two h b)]

variable [IsProbabilityMeasure ν]

lemma choose_nonneg (x y z) : 0 ≤ D.choose x y z := by
  have cs := D.scale_bound
  by_cases a : D.colors.c x = D.colors.c y
  · by_cases b : D.colors.c x = D.colors.c z
    · rw [D.mono a b]
      have h : D.overlap x y - (D.overlap x z + D.overlap y z)/2 ≤ 1/2 := by
        have u := D.overlap_high x y
        by_cases l : s ≤ 1/2
        · linarith [D.overlap_pos x z,D.overlap_pos y z]
        · linarith [D.overlap_low b,D.overlap_low (a.symm.trans b)]
      linarith [mul_le_mul_of_nonneg_left h cs.1]
    · rw [D.majority a b]
      have h : D.unionRate x y z ≤ 1 := by
        unfold unionRate
        nlinarith [(D.T.b x z).2,(D.T.b y z).2]
      linarith [mul_le_mul_of_nonneg_left h cs.1]
  · rw [choose,ite_eq_right a,cross]
    exact mul_nonneg (mul_nonneg cs.1 (D.T.b _ _).1)
      (by linarith [(D.T.b x z).2,(D.T.b y z).2])

lemma choose_meas : Measurable (wt D.choose) := by
  have o (i j : Fin 3) : Measurable (fun x : Tuple S 3 => D.overlap (x i) (x j)) :=
    D.overlap_meas.comp (f := fun x : Tuple S 3 => (x i,x j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have c (i : Fin 3) : Measurable (fun x : Tuple S 3 => D.colors.c (x i)) :=
    D.colors.meas.comp (measurable_pi_apply _)
  have u : Measurable (wt D.unionRate) :=
    ((D.T.at_index 0 2).add (D.T.at_index 1 2)).sub
      ((D.T.at_index 0 2).mul (D.T.at_index 1 2))
  have v : Measurable (wt D.own) :=
    (measurable_const.sub (measurable_const.mul (D.colors.same.at_index 0 2))).sub
      (measurable_const.mul ((u.add ((D.colors.same.at_index 0 2).mul (o 0 1))).sub
        (((o 0 2).add (o 1 2)).div_const 2)))
  have b : Measurable (wt D.cross) :=
    (measurable_const.mul (D.T.at_index 0 1)).mul
      (measurable_const.sub (((D.T.at_index 0 2).add (D.T.at_index 1 2)).div_const 2))
  exact Measurable.ite (measurableSet_eq_fun (c 0) (c 1)) v b

end Binary

end Pairs
end FinitePoissonSplitting
