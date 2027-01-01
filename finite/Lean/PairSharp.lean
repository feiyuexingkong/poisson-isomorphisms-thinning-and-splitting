module

public import PairColors
public import PairBuild

@[expose] public section

/-! # Sharpness at the discrete ratios by equal colors -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν] {k : ℕ}

namespace Paint
variable (C : Paint ν k)

/-- Weight three on the unique matching pair and one on any pair in the two tied cases. -/
def weight (x y z : S) :=
  1 + 2*C.same.edge x y - C.same.edge x z - C.same.edge y z

omit [IsProbabilityMeasure ν] in
lemma weight_nonneg (x y z) : 0 ≤ C.weight x y z := by
  by_cases a : C.c x = C.c z
  · by_cases b : C.c y = C.c z
    · norm_num [weight,like,a,b]
    · norm_num [weight,like,a,b,Ne.symm b]
  · unfold weight
    rw [C.like x z,ite_eq_right a]
    linarith [(C.same.b x y).1,(C.same.b y z).2]

def preferred : Choice ν C.unlike (1-1/(k:ℝ)) (3-2/(k:ℝ)) (-2) where
  W := C.weight
  nonneg := C.weight_nonneg
  regular := C.unlike_regular
  meas := ((measurable_const.add (measurable_const.mul
    (C.same.at_index 0 1))).sub (C.same.at_index 0 2)).sub (C.same.at_index 1 2)
  symmetric x y z := by rw [weight,weight,C.same.symm x y]; ring
  balance x y z := by
    unfold weight
    rw [C.same.symm y x,C.same.symm z x,C.same.symm z y]
    ring
  mass := by ring
  law x y := by
    have it (x) : Integrable (C.same.edge x) ν := C.same.edge_it measurable_const measurable_id
    have s : Integrable (fun z => 1 + 2*C.same.edge x y - C.same.edge x z) ν :=
      (integrable_const _).sub (it x)
    unfold weight
    rw [integral_sub s (it y),integral_sub (integrable_const _) (it x),integral_const,
      probReal_univ,one_smul]
    change 1+2*C.same.edge x y-C.same.degree ν x-C.same.degree ν y =
      3-2/(k:ℝ)+ -2*(1-C.same.edge x y)
    rw [C.same_regular x,C.same_regular y]
    ring

end Paint

theorem sharp_ratio [StandardBorelSpace S] [NullSingletonClass ν]
    (hk : 3 ≤ k) {p : ℝ} (eq : p = (k:ℝ)/(k+1)) :
    ∃ F G, CountSplit ν p F G ∧ (input ν p).map G = targetB ν p ∧
      tv ((input ν p).map F) (targetA ν p) = loss p := by
  have l : (3:ℝ) ≤ k := by exact_mod_cast hk
  have u : 0 < (k:ℝ) := by linarith
  have v : 0 < (k:ℝ)+1 := by positivity
  have a : 2/3 < p := by rw [eq,lt_div_iff₀ v]; linarith
  have h : Range p := ⟨by linarith,by rw [eq,div_lt_one v]; linarith⟩
  have e : rho p = 1-1/(k:ℝ) := by
    rw [rho,eq]
    field_simp
    ring
  let C := colors (source ν) (k := k) (by omega)
  have d := C.preferred
  rw [← e] at d
  exact d.toSharp h a

end Pairs
end FinitePoissonSplitting
