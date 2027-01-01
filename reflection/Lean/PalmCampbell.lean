module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm

/-! Point averaging on the line. The enumeration may choose a different
index zero after translating the sample. The underlying record is retained. -/

variable {X : Type*} [MeasurableSpace X]

structure Points (X : Type*) [MeasurableSpace X] where
  shift : ℝ → X → X
  atIndex : X → ℤ → ℝ
  shift_meas : Measurable (Function.uncurry shift)
  point_meas : ∀ i, Measurable fun x => atIndex x i

namespace Points

variable (D : Points X) (P : Measure X)

/-- A rooted sample retains every part of the record. -/
def root (x : X) (i : ℤ) := D.shift (D.atIndex x i) x

@[fun_prop] lemma root_meas (i : ℤ) : Measurable (fun x => D.root x i) :=
  D.shift_meas.comp ((D.point_meas i).prodMk measurable_id)

@[fun_prop] lemma shift_const (s : ℝ) : Measurable (D.shift s) :=
  D.shift_meas.comp (measurable_const.prodMk measurable_id)

/-- Equivariance of the point set up to reindexing. Both laws need only
hold on the full-measure set supporting the process. -/
def Equivariant : Prop :=
  ∀ᵐ x ∂P, (∀ s t, D.shift t (D.shift s x) = D.shift (s + t) x) ∧
    D.shift 0 x = x ∧
    ∀ s, ∃ e : Equiv.Perm ℤ, ∀ i, D.atIndex (D.shift s x) (e i) = D.atIndex x i - s

def Stationary : Prop := ∀ s, MeasurePreserving (D.shift s) P P

/-- Unnormalized Palm measure, counting the points in one unit interval. -/
def raw : Measure X :=
  Measure.sum fun i : ℤ =>
    (P.restrict {x | D.atIndex x i ∈ Ico (0:ℝ) 1}).map (fun x => D.root x i)

def intensity := D.raw P univ

def typical : Measure X := (D.intensity P)⁻¹ • D.raw P

def gate (a : ℝ) (b : ℝ≥0∞) := if a ∈ Ico (0:ℝ) 1 then b else 0

@[fun_prop] lemma gate_meas {Y : Type*} [MeasurableSpace Y] {f : Y → ℝ} {g : Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => gate (f x) (g x) :=
  Measurable.ite (hf measurableSet_Ico) hg measurable_const

lemma gate_integral (a : ℝ) (b : ℝ≥0∞) : ∫⁻ s : ℝ, gate (a-s) b = b := by
  have h : ∫⁻ s : ℝ, gate s b = b := by
    simpa [gate, indicator, Real.volume_Ico] using
      (lintegral_indicator_const (μ := (volume : Measure ℝ))
        (measurableSet_Ico (a := (0:ℝ)) (b := 1)) b)
  rw [lintegral_sub_left_eq_self (fun s => gate s b), h]

lemma raw_integral {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂D.raw P =
      ∫⁻ x, ∑' i, gate (D.atIndex x i) (f (D.root x i)) ∂P := by
  rw [raw, lintegral_sum_measure, lintegral_tsum]
  · refine tsum_congr fun i => ?_
    have m : MeasurableSet {x | D.atIndex x i ∈ Ico (0:ℝ) 1} := (D.point_meas i) measurableSet_Ico
    rw [lintegral_map hf (D.root_meas i), ← lintegral_indicator m]
    exact lintegral_congr fun x => by simp only [indicator, mem_ofPred_eq, gate]
  · intro i
    exact (gate_meas (D.point_meas i) (hf.comp (D.root_meas i))).aemeasurable


/-- Average over points by translating the observation interval.
No independence of the record and the locations is needed. -/
theorem campbell [SFinite P] (hs : D.Stationary P) (he : D.Equivariant P)
    {q : ℝ × X → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ x, ∑' i, q (D.atIndex x i, D.root x i) ∂P) =
      ∫⁻ x, ∫⁻ y : ℝ, q (y,x) ∂volume ∂D.raw P := by
  have hm : Measurable fun x => ∫⁻ y : ℝ, q (y,x) :=
    Measurable.lintegral_prod_right (by exact hq.comp measurable_swap)
  let A (x : X) (s : ℝ) (i : ℤ) :=
    gate (D.atIndex x i) (q (D.atIndex x i + s, D.root x i))
  let B (x : X) (s : ℝ) (i : ℤ) :=
    gate (D.atIndex x i - s) (q (D.atIndex x i, D.root x i))
  have ma (i : ℤ) : Measurable (fun z : X × ℝ => A z.1 z.2 i) :=
    gate_meas ((D.point_meas i).comp measurable_fst)
      (hq.comp ((((D.point_meas i).comp measurable_fst).add measurable_snd).prodMk
        ((D.root_meas i).comp measurable_fst)))
  have mb (i : ℤ) : Measurable (fun z : X × ℝ => B z.1 z.2 i) :=
    gate_meas (((D.point_meas i).comp measurable_fst).sub measurable_snd)
      (hq.comp (((D.point_meas i).prodMk (D.root_meas i)).comp measurable_fst))
  have aux (s : ℝ) : (∫⁻ x, ∑' i, A x s i ∂P) = ∫⁻ x, ∑' i, B x s i ∂P := by
    have m : Measurable (fun x => ∑' i, A x s i) :=
      Measurable.tsum fun i => (ma i).comp (measurable_id.prodMk measurable_const)
    rw [← (hs s).lintegral_comp m]
    apply lintegral_congr_ae
    filter_upwards [he] with x hx
    obtain ⟨e,ee⟩ := hx.2.2 s
    rw [← e.tsum_eq (A (D.shift s x) s)]
    refine tsum_congr fun i => ?_
    simp only [A,B,root,ee,hx.1,sub_add_cancel,add_sub_cancel]
  rw [D.raw_integral P hm]
  calc
    _ = ∫⁻ x, ∫⁻ s : ℝ, ∑' i, B x s i ∂volume ∂P := by
      refine lintegral_congr fun x => ?_
      rw [lintegral_tsum (f := fun i s => B x s i) (fun i => ((mb i).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
      exact tsum_congr fun i => (gate_integral _ _).symm
    _ = ∫⁻ x, ∫⁻ s : ℝ, ∑' i, A x s i ∂volume ∂P := by
      rw [lintegral_lintegral_swap (Measurable.tsum mb).aemeasurable,
        lintegral_lintegral_swap (f := fun x s => ∑' i, A x s i) (Measurable.tsum ma).aemeasurable]
      exact lintegral_congr fun s => (aux s).symm
    _ = _ := by
      refine lintegral_congr fun x => ?_
      rw [lintegral_tsum (f := fun i s => A x s i) (fun i => ((ma i).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
      refine tsum_congr fun i => ?_
      by_cases hi : D.atIndex x i ∈ Ico (0:ℝ) 1
      · simp only [A,gate,hi,↓reduceIte]
        exact lintegral_add_left_eq_self (fun s => q (s,D.root x i)) _
      · simp only [A,gate,hi,↓reduceIte,lintegral_zero]

lemma typical_probability (h0 : D.intensity P ≠ 0) (ht : D.intensity P ≠ ∞) :
    IsProbabilityMeasure (D.typical P) := by
  constructor
  rw [typical, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 ht

lemma raw_eq (h0 : D.intensity P ≠ 0) (ht : D.intensity P ≠ ∞) :
    D.raw P = D.intensity P • D.typical P := by
  rw [typical, smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul]

end Points
end RenewalSymmetry.Palm
