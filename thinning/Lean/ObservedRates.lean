module

public import PairCriterion
public import ProfileComparison

@[expose] public section

/-!
# Reading the entire label distribution of a pair rule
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

open IIDCloud

variable {f : LabelRule S 2}

def readEvents (f : LabelRule S 2) (z : Option I) :=
  (f ∘ Cube.duo) ⁻¹' F.observed {z}

lemma readPartition (f : LabelRule S 2) (i j : I) (m : Measurable f) :
    ∑ z, ((F.comp i).prod (F.comp j)).real (F.readEvents f z) = 1 := by
  have p (x : S × S) (z : Option I) : x ∈ F.readEvents f z ↔ F.read f x.1 x.2 = z := by
    simp [readEvents,observed,read]
  have d : UniqueCell (F.readEvents f) :=
    fun x z y h k => ((p x z).mp h).symm.trans ((p x y).mp k)
  have a (z) : MeasurableSet (F.readEvents f z) :=
    (F.observed_meas {z}).preimage (m.comp MeasurableEquiv.finTwoArrow.symm.measurable)
  have c : ⋃ z, F.readEvents f z = univ := by ext x; simp [p]
  rw [← measureReal_iUnion_fintype d.disjoint a,c]
  simp [Measure.real]

variable {F}

lemma observed_routing (h : PairOutput F.G f) :
    ∃ d M, F.Good d ∧ F.Routed d M ∧ ∀ z, load M z = mass F.law f (F.observed {z}) := by
  obtain ⟨d,g,r⟩ := read_decisions h
  let M : Matrix I := fun e z => F.w e.1 * F.w e.2 *
    ((F.comp e.1).prod (F.comp e.2)).real (F.readEvents f z)
  refine ⟨d,M,g,⟨?_,?_,?_⟩,?_⟩
  · exact fun _ _ => mul_nonneg (mul_pos (F.pos _) (F.pos _)).le measureReal_nonneg
  · rintro ⟨i,j⟩
    simp only [M,← Finset.mul_sum,F.readPartition _ _ _ h.1.meas,mul_one]
    rfl
  · rintro ⟨i,j⟩ z bad
    have t : F.readEvents f z =ᵐ[(F.comp i).prod (F.comp j)] ∅ := by
      filter_upwards [F.pair_support i j] with x hx
      refine iff_of_false (fun u => bad ?_) (notMem_empty _)
      have q : F.read f x.1 x.2 = z := Finset.mem_singleton.mp u
      have e := r x.1 x.2
      rwa [hx.1,hx.2,q] at e
    simp only [M,measureReal_congr t,measureReal_empty,mul_zero]
  · intro z
    rw [F.pair_eval h.1.meas (F.observed_meas _),load,Fintype.sum_prod_type]
    rfl

lemma observed_rates (h : PairOutput F.G f) :
    ∃ r, F.Rates r ∧ (∀ i, F.amount r i = mass F.law f (F.observed {some i})) ∧
      mass F.law f (F.observed {none}) = 1 - ∑ i, F.amount r i := by
  obtain ⟨d,M,g,t,u⟩ := observed_routing h
  refine ⟨_,t.rates g,fun i => (t.amount_eq g i).trans (u _),?_⟩
  have p := t.load_total
  rw [Fintype.sum_option] at p
  simp only [t.amount_eq g,← u]
  exact eq_sub_iff_add_eq.mpr p

end Family
end Tori
end EquivariantThinning
