module

public import PalmReverse
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.MeasuredSets

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


open ProbabilityTheory

namespace Line

variable {A : Type*} [MeasurableSpace A] (F : Measure A) [IsProbabilityMeasure F]

lemma cylinder_indep {s t : Finset ℤ} {B : Set (s → A)} {E : Set (t → A)}
    (hB : MeasurableSet B) (hE : MeasurableSet E) {n : ℤ}
    (h : ∀ i ∈ s, ∀ j ∈ t, i ≠ n + j) :
    iid F (cylinder s B ∩ roll n ⁻¹' cylinder t E) =
      iid F (cylinder s B) * iid F (cylinder t E) := by
  let T := t.image (n + ·)
  have hd : Disjoint s T := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi'
    exact h _ hi _ hj rfl
  let f (i : ℤ) (x : Series A) := x i
  have ind : iIndepFun f (iid F) :=
    iIndepFun_infinitePi (P := fun _ : ℤ => F) (X := fun _ => id) (fun _ => measurable_id)
  let r (x : T → A) : t → A :=
    fun i => x ⟨n + i, Finset.mem_image.mpr ⟨i,i.2,rfl⟩⟩
  have mr : Measurable r := Measurable.of_eval fun _ => measurable_pi_apply _
  have a := ind.indepFun_finset s T hd (fun i => measurable_pi_apply i)
  have b : IndepFun (s.restrict : Series A → (s → A))
      (fun x : Series A => t.restrict (roll n x)) (iid F) := a.comp measurable_id mr
  have c := b.measure_inter_preimage_eq_mul B E hB hE
  change iid F (cylinder s B ∩ roll n ⁻¹' cylinder t E) =
    iid F (cylinder s B) * iid F (roll n ⁻¹' cylinder t E) at c
  rw [c,(iid_invariant F n).measure_preimage (hE.cylinder t).nullMeasurableSet]


open scoped symmDiff

lemma approx {B : Set (Series A)} (hB : MeasurableSet B) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ s : Finset ℤ, ∃ C : Set (s → A), MeasurableSet C ∧
      iid F (cylinder s C ∆ B) < ε := by
  have hu : (univ : Set (Series A)) ∈ measurableCylinders (fun _ : ℤ => A) :=
    univ_mem_measurableCylinders _
  obtain ⟨t,ht,hl⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := iid F)
    (isSetRing_measurableCylinders (α := fun _ : ℤ => A))
    ⟨{univ},countable_singleton _,singleton_subset_iff.mpr hu,by simp⟩
    generateFrom_measurableCylinders.symm hB he
  obtain ⟨s,C,hC,rfl⟩ := (mem_measurableCylinders t).mp ht
  exact ⟨s,C,hC,hl⟩

private lemma add_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B C : Set X} {ε : ℝ≥0∞} (h : μ (C ∆ B) < ε) : μ B ≤ μ C + ε := by
  rw [add_comm,← tsub_le_iff_right]
  rw [symmDiff_comm] at h
  exact le_measure_symmDiff.trans h.le

private lemma far (s t : Finset ℤ) (N : ℤ) :
    ∃ n : ℤ, N < n ∧ ∀ i ∈ s, ∀ j ∈ t, i ≠ n+j := by
  obtain ⟨a,ha⟩ := s.finite_toSet.bddAbove
  obtain ⟨b,hb⟩ := t.finite_toSet.bddBelow
  refine ⟨max N (a-b) + 1, by omega, ?_⟩
  intro i hi j hj
  have hia : i ≤ a := ha hi
  have hbj : b ≤ j := hb hj
  omega

/-- No independence requirement on the rooted event. Two arbitrary
positive-probability Borel events can occur arbitrarily far apart. -/
lemma overlap {B E : Set (Series A)} (hB : MeasurableSet B) (hE : MeasurableSet E)
    (pB : iid F B ≠ 0) (pE : iid F E ≠ 0) (N : ℤ) :
    ∃ n : ℤ, N < n ∧ ∃ x ∈ B, roll n x ∈ E := by
  let p := iid F B * iid F E
  have hp : p ≠ 0 := mul_ne_zero pB pE
  have hfin : p ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  let e := p / 2 / 2 / 2
  have he : 0 < e := by
    exact ENNReal.half_pos (ENNReal.half_pos (ENNReal.half_pos hp).ne').ne'
  obtain ⟨s,C,mC,aC⟩ := approx F hB he
  obtain ⟨t,D,mD,aD⟩ := approx F hE he
  obtain ⟨n,hn,hst⟩ := far s t N
  refine ⟨n,hn,?_⟩
  by_contra! h
  have sub : cylinder s C ∩ roll n ⁻¹' cylinder t D ⊆
      (cylinder s C ∆ B) ∪ roll n ⁻¹' (cylinder t D ∆ E) := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inr (Or.inl ⟨hx.2,h x hxB⟩)
    · exact Or.inl (Or.inl ⟨hx.1,hxB⟩)
  have bound : iid F (cylinder s C) * iid F (cylinder t D) ≤ e+e := by
    rw [← cylinder_indep F mC mD hst]
    exact (measure_mono sub).trans ((measure_union_le _ _).trans
      (add_le_add aC.le (((iid_invariant F n).measure_preimage_le _).trans aD.le)))
  have h1 (U : Set (Series A)) : iid F U ≤ 1 := prob_le_one
  have b : p ≤ e+e+(e+e) := by
    calc
      p ≤ (iid F (cylinder s C) + e) * iid F E :=
        mul_le_mul_left (add_error aC) _
      _ ≤ iid F (cylinder s C) * (iid F (cylinder t D) + e) + e * 1 := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_right (add_error aD) _) (mul_le_mul_right (h1 _) _)
      _ ≤ (e + e + 1 * e) + e := by
        rw [mul_add,mul_one]
        exact add_le_add_left (add_le_add bound (mul_le_mul_left (h1 _) _)) _
      _ = _ := by rw [one_mul,add_assoc (e+e)]
  simp only [e,ENNReal.add_halves] at b
  exact (ENNReal.half_lt_self hp hfin).not_ge b

def Spans (E : Set (Series A)) (x : Series A) : Prop :=
  (∀ i : ℤ, ∃ j : ℤ, i < j ∧ roll j x ∈ E) ∧
  (∀ i : ℤ, ∃ j : ℤ, j < i ∧ roll j x ∈ E)

/-- A positive-probability event of the two-sided independent record is
seen unboundedly often in both directions, without a finite-range assumption. -/
theorem iid_spans {E : Set (Series A)} (hE : MeasurableSet E) (pE : iid F E ≠ 0) :
    ∀ᵐ x ∂iid F, Spans E x := by
  apply Filter.Eventually.and
  · rw [ae_all_iff]
    intro i
    let B := (⋃ j : {j : ℤ // i < j}, roll j ⁻¹' E)ᶜ
    have mB : MeasurableSet B := by
      apply MeasurableSet.compl
      apply MeasurableSet.iUnion
      intro j
      exact roll_meas j hE
    have hz : iid F B = 0 := by
      by_contra h
      obtain ⟨n,hn,x,hx,h'⟩ := overlap F mB hE h pE i
      exact hx (mem_iUnion.mpr ⟨⟨n,hn⟩,h'⟩)
    exact (show ∀ᵐ x ∂iid F, x ∈ Bᶜ by rw [ae_iff]; simpa using hz).mono fun x hx => by
      obtain ⟨j,hj⟩ := mem_iUnion.mp (not_not.mp hx)
      exact ⟨j,j.2,hj⟩
  · rw [ae_all_iff]
    intro i
    let B := (⋃ j : {j : ℤ // j < i}, roll j ⁻¹' E)ᶜ
    have mB : MeasurableSet B := by
      apply MeasurableSet.compl
      apply MeasurableSet.iUnion
      intro j
      exact roll_meas j hE
    have hz : iid F B = 0 := by
      by_contra h
      obtain ⟨n,hn,x,hx,h'⟩ := overlap F hE mB pE h (-i)
      exact h' (mem_iUnion.mpr ⟨⟨-n,by omega⟩,by change roll (-n) (roll n x) ∈ E; rwa [roll_neg]⟩)
    exact (show ∀ᵐ x ∂iid F, x ∈ Bᶜ by rw [ae_iff]; simpa using hz).mono fun x hx => by
      obtain ⟨j,hj⟩ := mem_iUnion.mp (not_not.mp hx)
      exact ⟨j,j.2,hj⟩

end Line
end RenewalSymmetry.Palm
