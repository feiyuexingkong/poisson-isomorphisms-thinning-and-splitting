module

public import PalmIndependence

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

variable {A : Type*}

def successor (E : Set (Series A)) (x : Series A) : ℤ :=
  pick (fun i => 0 < i ∧ roll i x ∈ E ∧ ∀ j, 0 < j → roll j x ∈ E → i ≤ j)

def reach (len : A → ℝ) (E : Set (Series A)) (x : Series A) := pos len x (successor E x)

def trigger (E : Set (Series A)) : Set (State A) := Prod.fst ⁻¹' E

variable {E : Set (Series A)} {len : A → ℝ} {x : Series A}

lemma successor_eq {n : ℤ} (h : 0 < n) (hi : roll n x ∈ E)
    (hmin : ∀ j, 0 < j → roll j x ∈ E → n ≤ j) : successor E x = n := by
  apply pick_eq _ ⟨h,hi,hmin⟩
  exact ⟨n,⟨h,hi,hmin⟩,fun j hj => le_antisymm (hj.2.2 _ h hi) (hmin _ hj.1 hj.2.1)⟩

lemma Spans.roll (hx : Spans E x) (n : ℤ) : Spans E (Line.roll n x) := by
  constructor
  · intro i
    obtain ⟨j,hj,hm⟩ := hx.1 (i+n)
    exact ⟨j-n,by omega, by rwa [roll_add, add_sub_cancel]⟩
  · intro i
    obtain ⟨j,hj,hm⟩ := hx.2 (i+n)
    exact ⟨j-n,by omega, by rwa [roll_add, add_sub_cancel]⟩

lemma Spans.next (hx : Spans E x) :
    0 < successor E x ∧ Line.roll (successor E x) x ∈ E ∧
      ∀ j, 0 < j → Line.roll j x ∈ E → successor E x ≤ j := by
  obtain ⟨n,⟨hn,he⟩,hu⟩ := Int.exists_least_of_bdd
    (P := fun n => 0 < n ∧ Line.roll n x ∈ E) ⟨0,fun _ h => h.1.le⟩ (hx.1 0)
  have hm := fun j hj hj' => hu j ⟨hj,hj'⟩
  rw [successor_eq hn he hm]
  exact ⟨hn,he,hm⟩

lemma reach_pos (hx : Spans E x) (hg : Good len x) : 0 < reach len E x :=
  by simpa only [pos_zero,reach] using hg.mono hx.next.1

lemma Spans.follow (hx : Spans E x) (i : ℤ) :
    let k := i+successor E (Line.roll i x)
    Line.roll k x ∈ E ∧ ∀ j, i < j → Line.roll j x ∈ E → k ≤ j := by
  obtain ⟨_,hn,hu⟩ := (hx.roll i).next
  refine ⟨by rwa [← roll_add],fun j hj hj' => ?_⟩
  have h := hu (j-i) (by omega) (by rwa [roll_add,add_sub_cancel])
  omega

lemma tiles_selected (hg : Good len x) (hx : Spans E x) (r : ℝ) :
    ∃! i, roll i x ∈ E ∧ -(pos len x i - r) ∈ Ico 0 (reach len E (roll i x)) := by
  obtain ⟨l,hl,_⟩ := hg.tile r
  obtain ⟨k,hk,hk'⟩ := hx.2 l
  obtain ⟨i,⟨hi,he⟩,hm⟩ := Int.exists_greatest_of_bdd
    (P := fun j => j ≤ l ∧ roll j x ∈ E) ⟨l,fun _ h => h.1⟩ ⟨k,hk.le,hk'⟩
  have eq (j : ℤ) : -(pos len x j - r) ∈ Ico 0 (reach len E (roll j x)) ↔
      j ≤ l ∧ l < j + successor E (roll j x) := by
    rw [neg_sub,mem_Ico,reach,pos_roll,sub_nonneg,sub_lt_sub_iff_right]
    exact ⟨fun h => ⟨by
      have := hg.mono.lt_iff_lt.mp (h.1.trans_lt hl.2)
      omega,hg.mono.lt_iff_lt.mp (hl.1.trans_lt h.2)⟩,
      fun h => ⟨(hg.mono.monotone h.1).trans hl.1,
        hl.2.trans_le (hg.mono.monotone (by omega))⟩⟩
  have ub : l < i + successor E (roll i x) := by
    by_contra! h
    have := hm _ ⟨h,(hx.follow i).1⟩
    have := (hx.roll i).next.1
    omega
  refine ⟨i,⟨he,(eq i).mpr ⟨hi,ub⟩⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  obtain ⟨hj1,hj2⟩ := (eq j).mp hj'
  refine le_antisymm (hm _ ⟨hj1,hj⟩) (le_of_not_gt ?_)
  intro h
  exact hj2.not_ge (((hx.follow j).2 _ h he).trans hi)

variable [MeasurableSpace A]

def pointed (F : Measure A) (E : Set (Series A)) := normalize ((iid F).restrict E)

lemma successor_meas (hE : MeasurableSet E) : Measurable (successor E) := by
  apply pick_meas
  intro i
  change MeasurableSet ({_x : Series A | 0 < i} ∩ (roll i ⁻¹' E ∩
    {x | ∀ j, 0 < j → roll j x ∈ E → i ≤ j}))
  refine MeasurableSet.inter ?_ (MeasurableSet.inter (roll_meas i hE) ?_)
  · by_cases h : 0 < i <;> simp [h]
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    by_cases h : 0 < j
    · by_cases h' : i ≤ j
      · simp [h']
      simp only [h,h',true_implies,imp_false]
      exact (roll_meas j hE).compl
    · simp [h]

lemma reach_meas (hl : Measurable len) (hE : MeasurableSet E) : Measurable (reach len E) := by
  have hm : Measurable fun p : Series A × ℤ => pos len p.1 p.2 :=
    measurable_from_prod_countable_left fun i => pos_meas hl i
  exact hm.comp (measurable_id.prodMk (successor_meas hE))

lemma trigger_meas (hE : MeasurableSet E) : MeasurableSet (trigger E) :=
  measurable_fst hE

theorem covers_renewal {F : Measure A} [IsProbabilityMeasure F] (hl : Measurable len)
    (hp : ∀ᵐ a ∂F, 0 < len a) (hE : MeasurableSet E) (pE : iid F E ≠ 0) :
    (system hl).Covers (renewal F len) (trigger E) (fun p => reach len E p.1) := by
  apply suspend_ae (iid F) (roof_meas hl)
  filter_upwards [good_ae hl (iid_invariant F) (iid_roof hp),iid_spans F hE pE] with x hx hy
  intro r _
  have hr (i : ℤ) : (system hl).root (x,r) i = (roll i x,0) :=
    translate_point (p := (x,r)) hx i
  simp only [hr]
  exact tiles_selected hx hy r

end Line
end RenewalSymmetry.Palm
