module

public import Partner

@[expose] public section

/-!
# Two zero-mean corrections for a matching
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow TV

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

def delta (x y : I) :=
  if x = y then 0 else if F.edge x y then -1 else F.ratio y

def gamma (x y : I) :=
  if x = y then -F.ratio y else if F.edge x y then F.own y else 0

def cycle (x y z : I) :=
  if y = z then 1 + F.delta x y
  else if F.edge y z then 1 - (F.delta x y + F.delta x z) / 2
  else 1 + (F.gamma x y + F.gamma x z) / 2

lemma delta_term (x y) :
    F.w x * F.delta x y =
      (F.w x - (if x = y then F.w x else 0) - (if F.edge x y then F.w x else 0)) *
        F.ratio y - (if F.edge x y then F.w x else 0) := by
  by_cases e : x = y
  · subst x
    simp [delta,F.irrefl]
  · by_cases a : F.edge x y <;> simp [delta,e,a]

lemma gamma_term (x y) :
    F.w x * F.gamma x y =
      (if F.edge x y then F.w x else 0) * F.own y -
        (if x = y then F.w x else 0) * F.ratio y := by
  by_cases e : x = y
  · subst x
    simp [gamma,F.irrefl]
  · by_cases a : F.edge x y <;> simp [gamma,e,a]

variable {F}

lemma Matching.delta_mean (m : F.Matching) (a : F.FullTest) (y) :
    ∑ x, F.w x * F.delta x y = 0 := by
  have b := m.ratio_mass a y
  rw [mul_comm] at b
  simp only [F.delta_term,Finset.sum_sub_distrib,← Finset.sum_mul,F.total,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact sub_eq_zero.mpr b

lemma gamma_mean (F : Family I S) (y) :
    ∑ x, F.w x * F.gamma x y = 0 := by
  simp only [F.gamma_term,Finset.sum_sub_distrib,← Finset.sum_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change F.neighborMass y * F.own y - F.w y * F.ratio y = 0
  rw [own,ratio]
  ring

lemma Matching.delta_range (m : F.Matching) (a : F.FullTest) (x y) :
    -1 ≤ F.delta x y ∧ F.delta x y ≤ 1 := by
  obtain ⟨l,r⟩ := m.ratio_unit a y
  unfold delta
  split_ifs <;> constructor <;> linarith

lemma Matching.gamma_bound (m : F.Matching) (a : F.FullTest) (x y) : -1 ≤ F.gamma x y := by
  have b := (m.ratio_unit a y).2
  unfold gamma
  split
  · linarith
  split
  · rename_i e
    rw [m.own_eq (F.symm e)]
    linarith only [(m.ratio_unit a x).1]
  · norm_num

end Family
end Tori
end EquivariantThinning
