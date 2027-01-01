module

public import TripleCorrection

@[expose] public section

/-!
# Conservation of the input mass in the triple cycle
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

lemma cycle_sym (x y z) : F.cycle x y z = F.cycle x z y := by
  by_cases p : y = z
  · rw [p]
  · by_cases e : F.edge y z
    · simp [cycle,p,(Ne.symm p),e,F.symm e,add_comm]
    · simp [cycle,p,(Ne.symm p),e,mt F.symm e,add_comm]

lemma cycle_repeat (x y) :
    F.cycle x x y + F.cycle x y x + F.cycle y x x = 3 := by
  rw [F.cycle_sym x y x]
  by_cases e : x = y
  · subst y
    norm_num [cycle,delta]
  by_cases h : F.edge x y
  · norm_num [cycle,delta,h,e,(Ne.symm e),F.symm h]
  · simp [cycle,delta,gamma,e,(Ne.symm e),h,mt F.symm h]
    ring

variable {F}

lemma Matching.cycle_edge (m : F.Matching) {x y z : I} (e : F.edge x y)
    (a : x ≠ z) (b : y ≠ z) :
    F.cycle x y z + F.cycle y z x + F.cycle z x y = 3 := by
  have s := F.edge_ne e
  have u : ¬ F.edge x z := fun k => b (m e k)
  have v : ¬ F.edge y z := fun k => a (m (F.symm e) k)
  simp [cycle,delta,gamma,s,s.symm,a,b,(Ne.symm a),(Ne.symm b),e,F.symm e,
    u,v,mt F.symm u,mt F.symm v,m.own_eq e,m.own_eq (F.symm e)]
  ring

lemma Matching.cycle_sum (m : F.Matching) (x y z) :
    F.cycle x y z + F.cycle y z x + F.cycle z x y = 3 := by
  by_cases a : x = y
  · subst y
    exact F.cycle_repeat x z
  by_cases b : y = z
  · subst z
    linarith only [F.cycle_repeat y x]
  by_cases c : z = x
  · subst z
    linarith only [F.cycle_repeat x y]
  by_cases e : F.edge x y
  · exact m.cycle_edge e (Ne.symm c) b
  by_cases d : F.edge y z
  · linarith only [m.cycle_edge d (Ne.symm a) c]
  by_cases h : F.edge z x
  · linarith only [m.cycle_edge h (Ne.symm b) a]
  norm_num [cycle,gamma,e,d,h,mt F.symm e,mt F.symm d,mt F.symm h,
    a,b,c,(Ne.symm a),(Ne.symm b),(Ne.symm c)]

end Family
end Tori
end EquivariantThinning
