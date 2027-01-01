module

public import CompactSplit

@[expose] public section

/-!
# Rigidity of measurable subdivisions of a block

Suppose every piece of a countable subdivision retains all its points
whenever its own count is at most m. On a mixed sample of size m+1 this
would force all points to be retained. Testing only the first two labels
contradicts the strict conditional retention bound.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups

variable {S I : Type*} [MeasurableSpace S] {ν : Measure S} [MeasurableEq S]
  [IsProbabilityMeasure ν] {a : ℝ}

omit [IsProbabilityMeasure ν] in
lemma process_to_iid (ha : 0 < a) {p : Cloud S → Prop} (h : ∀ᵐ c ∂process ν a, p c)
    (n : ℕ) : ∀ᵐ x ∂iid ν n, p (sample x) := by
  unfold process at h
  have hc := Measure.ae_sum_iff.mp h n
  have hn := (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos (-a)) (expTerm_pos ha n))).ne'
  exact ae_of_ae_map measurable_sample.aemeasurable ((Measure.ae_ennreal_smul_measure_iff hn).mp hc)

namespace Pieces

variable {m : ℕ} {F : Cloud S → Cloud S} {r : S → I}

def piece (r : S → I) (k : I) := {z | r z = k}

def intact (P : Set S) (m : ℕ) (F : Cloud S → Cloud S) (c : Cloud S) :=
  count P c ≤ m → count P (F c) = count P c

omit [MeasurableEq S] in
lemma intact_meas {P : Set S} (hp : MeasurableSet P) (m : ℕ) (mf : Measurable F) :
    MeasurableSet {c | intact P m F c} := by
  have e : {c | intact P m F c} = {c | count P c ≤ m}ᶜ ∪
      {c | count P (F c) = count P c} := by
    ext
    simp only [mem_union,mem_compl_iff,mem_ofPred_eq,intact]
    tauto
  rw [e]
  exact (measurableSet_le (measurable_count hp) measurable_const).compl.union
    (measurableSet_eq_fun ((measurable_count hp).comp mf) (measurable_count hp))

omit [MeasurableSpace S] [MeasurableEq S] in
lemma mixed_all {c : Cloud S} (h : ∀ k, intact (piece r k) m F c)
    (hs : F c ⊆ c) (hn : c.card = m+1) {x y : S}
    (hx : x ∈ c.pts) (hy : y ∈ c.pts) (hne : r x ≠ r y) : F c = c := by
  classical
  apply Cloud.ext
  apply Finset.Subset.antisymm hs
  intro z hz
  let P := piece r (r z)
  have lt : count P c ≤ m := by
    have le : count P c ≤ c.card := Finset.card_filter_le _ _
    have ne : count P c ≠ c.card := by
      intro e
      have all : ∀ w ∈ c.pts, w ∈ P := Finset.card_filter_eq_iff.mp e
      exact hne ((show r x = r z from all x hx).trans (show r y = r z from all y hy).symm)
    omega
  have eq : ((F c).pts.filter (· ∈ P)) = c.pts.filter (· ∈ P) :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hs) (h (r z) lt).ge
  have mem : z ∈ c.pts.filter (· ∈ P) := Finset.mem_filter.mpr ⟨hz,rfl⟩
  rw [← eq] at mem
  exact (Finset.mem_filter.mp mem).1

variable [NullSingletonClass ν]

lemma strict_mixing {q : ℝ} (hm : 2 ≤ m) (hq : q < 1)
    (he : Entire ν 1 q (F ∘ sample (n := m+1))) (hs : ∀ c, F c ⊆ c)
    (h : ∀ᵐ c ∂process ν a, ∀ k, intact (piece r k) m F c)
    (ha : 0 < a) {k : I} (mk : MeasurableSet (piece r k))
    (pk : 0 < ν (piece r k)) : ν (piece r k)ᶜ = 0 := by
  by_contra hn
  let i : Fin (m+1) := ⟨0,by omega⟩
  let j : Fin (m+1) := ⟨1,by omega⟩
  let p : Fin (m+1) := ⟨2,by omega⟩
  have hij : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have hip : i ≠ p := by unfold i p; simp
  have hjp : j ≠ p := by unfold j p; simp
  let U := piece r k
  let D : Set (Tuple S (m+1)) := (fun x => (x i,x j)) ⁻¹' (U ×ˢ Uᶜ)
  have mp := mp_pair ν hij
  have md : MeasurableSet D := mp.measurable (mk.prod mk.compl)
  have test : hit D ∈ Tests (Fin (m+1)) S := by
    refine ⟨hit_meas md,hit_norm _,p,?_⟩
    intro x y eq
    change (D.indicator (fun _ => (1:ℝ))) x = (D.indicator (fun _ => (1:ℝ))) y
    have e : x ∈ D ↔ y ∈ D := by
      simp only [D,mem_preimage,mem_prod,eq i hip,eq j hjp]
    by_cases hx : x ∈ D
    · simp [hx,e.mp hx]
    simp [hx,mt e.mpr hx]
  have pos : 0 < (iid ν (m+1)).real D := by
    have eq : (iid ν (m+1)).real D = (ν.prod ν).real (U ×ˢ Uᶜ) := by
      rw [← mp.map_eq,measureReal_def,measureReal_def,
        Measure.map_apply mp.measurable (mk.prod mk.compl)]
    rw [eq,measureReal_prod_prod]
    exact mul_pos (ENNReal.toReal_pos pk.ne' (measure_ne_top _ _))
      (ENNReal.toReal_pos hn (measure_ne_top _ _))
  have e : (fun x : Tuple S (m+1) => hit {y | (F ∘ sample) y = sample y} x * hit D x)
      =ᵐ[iid ν (m+1)] hit D := by
    filter_upwards [process_to_iid ha h (m+1),ae_injective ν (m+1)] with x hx inj
    by_cases hd : x ∈ D
    · have ne : r (x i) ≠ r (x j) := fun hxy =>
        hd.2 (show r (x j) = k from hxy.symm.trans hd.1)
      have full := mixed_all hx (hs _) (card_sample inj)
        ((mem_sample inj).mpr ⟨i,rfl⟩) ((mem_sample inj).mpr ⟨j,rfl⟩) ne
      have mem : x ∈ {y : Tuple S (m+1) | (F ∘ sample) y = sample y} := full
      rw [hit,indicator_of_mem mem,one_mul]
    simp [hit,hd]
  have z := he _ test
  rw [integral_congr_ae e,one_mul,show ∫ x, hit D x ∂iid ν (m+1) = (iid ν (m+1)).real D
    from integral_indicator_one md] at z
  exact (ne_of_gt (mul_lt_of_lt_one_left pos hq)) z

theorem constant_of_intact [Countable I] {q : ℝ} (hm : 2 ≤ m) (hq : q < 1)
    (he : Entire ν 1 q (F ∘ sample (n := m+1))) (hs : ∀ c, F c ⊆ c)
    (ha : 0 < a) (mr : ∀ k, MeasurableSet (piece r k))
    (h : ∀ k, ∀ᵐ c ∂process ν a, intact (piece r k) m F c) :
    ∃ k, ∀ᵐ z ∂ν, r z = k := by
  have cov : ⋃ k, piece r k = univ :=
    eq_univ_of_forall fun z => mem_iUnion.mpr ⟨r z,rfl⟩
  obtain ⟨k,hk⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (show ν (⋃ k, piece r k) ≠ 0 by rw [cov,measure_univ]; exact one_ne_zero)
  exact ⟨k,ae_iff.mpr (strict_mixing hm hq he hs (ae_all_iff.mpr h) ha (mr k) hk)⟩

end Pieces
end PoissonGroups
