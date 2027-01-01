module

public import TripleRates

@[expose] public section

/-! # The two laws of a tested pair and the remaining singleton -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {α β N : ℝ}
  {U : Set (Cloud S)} {e f : Port 2 3} {d : Port 1 3} {A B C : Fin 3 → ℝ}

lemma Moment.sum3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : Ω → ℝ} {g : Fin 3 → Ω → ℝ} {s : Fin 3 → ℝ}
    (h : ∀ i, Moment μ r (g i) (s i)) :
    Moment μ r (fun x => ∑ i, g i x) (∑ i, s i) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).plus (h 1)).plus (h 2)

lemma norm_one_mul {a b : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans (by simp)

namespace PairTypes
variable [IsProbabilityMeasure ν] (D : PairTypes ν α β)

def gain (M : Fin 3 → Fin 3 → ℝ) (e f : Port 2 3) (x : Tuple S 3) :=
  ∑ i, ∑ j, M i j * ((D.mask i).view e x * (D.mask j).view f x)

lemma gain_meas (M : Fin 3 → Fin 3 → ℝ) (e f : Port 2 3) : Measurable (D.gain M e f) :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (((D.mask i).view_meas e).mul ((D.mask j).view_meas f))

lemma gain_nonneg {M : Fin 3 → Fin 3 → ℝ} (h : ∀ i j, 0 ≤ M i j)
    (e f : Port 2 3) (x : Tuple S 3) : 0 ≤ D.gain M e f x :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (h _ _)
    (mul_nonneg ((D.mask i).view_bounds _ _).1 ((D.mask j).view_bounds _ _).1)

lemma gain_mean {r : Tuple S 3 → ℝ} (h : Contest α β N A B)
    (C u : Fin 3 → ℝ) (hm : ∀ i j, Moment (iid ν 3) r
      (fun x => (D.mask i).view e x * (D.mask j).view f x) (freq α β j * u i)) :
    Moment (iid ν 3) r (D.gain (send α β N A B C) e f) (∑ i, C i * u i) := by
  unfold gain
  apply Moment.sum3
  intro i
  have t := Moment.sum3 fun j => (hm i j).scale (send α β N A B C i j)
  refine t.changeValue ?_
  rw [← h.send_mean C i,avg,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [MeasurableEq S]

lemma seen (hu : MeasurableSet U) (ef : ∀ i, e i ≠ f 1) (i j : Fin 3) :
    Moment (iid ν 3) (fun x => score U (x ∘ e))
      (fun x => (D.mask i).view e x * (D.mask j).view f x)
      (freq α β j * (freq α β i * base ν U 2 + (D.mask i).excessIntegral U)) := by
  let r (x : Tuple S 3) := (D.mask i).view e x * score U (x ∘ e)
  have m : Measurable r := ((D.mask i).view_meas _).mul ((score_meas hu).comp (proj_meas e))
  have b : ∀ x, ‖r x‖ ≤ 1 := fun x => norm_one_mul ((D.mask i).view_norm _ _) (score_bound U _)
  have o : Omits (f 1) r :=
    proj_omits (r := fun x => hit (D.mask i).E x * score U x) e ef
  have h := (D.mask j).hidden_mean f m b o
  have q : ∫ x, r x ∂iid ν 3 = freq α β i * base ν U 2 + (D.mask i).excessIntegral U :=
    (D.mask i).seen_score _ hu
  rw [q] at h
  constructor
  · exact integral_bdd_mul (((D.mask i).view_meas _).mul ((D.mask j).view_meas _))
      (fun x => norm_one_mul ((D.mask i).view_norm _ _) ((D.mask j).view_norm _ _))
      ((score_meas hu).comp (proj_meas e)) (fun _ => score_bound _ _)
  · refine Eq.trans ?_ h
    exact integral_congr_ae (ae_of_all _ fun x => by unfold r; ring)

lemma unseen (hu : MeasurableSet U) (fe : ∀ i, f i ≠ e 1)
    (de : ∀ i, d i ≠ e 1) (df : ∀ i, d i ≠ f 0) (i j : Fin 3) :
    Moment (iid ν 3) (fun x => score U (x ∘ d))
      (fun x => (D.mask i).view e x * (D.mask j).view f x)
      (freq α β j * (freq α β i * base ν U 1)) := by
  let r (x : Tuple S 3) := (D.mask j).view f x * score U (x ∘ d)
  have m : Measurable r := ((D.mask j).view_meas _).mul ((score_meas hu).comp (proj_meas d))
  have b : ∀ x, ‖r x‖ ≤ 1 := fun x => norm_one_mul ((D.mask j).view_norm _ _) (score_bound U _)
  have o : Omits (e 1) r := by
    intro x y he
    exact congrArg₂ (· * ·)
      (proj_omits (r := hit (D.mask j).E) f fe x y he)
      (proj_omits (r := score U) d de x y he)
  have h := (D.mask i).hidden_mean e m b o
  have q : ∫ x, r x ∂iid ν 3 = freq α β j * base ν U 1 := (D.mask j).hidden_score _ _ hu df
  rw [q] at h
  constructor
  · exact integral_bdd_mul (((D.mask i).view_meas _).mul ((D.mask j).view_meas _))
      (fun x => norm_one_mul ((D.mask i).view_norm _ _) ((D.mask j).view_norm _ _))
      ((score_meas hu).comp (proj_meas d)) (fun _ => score_bound _ _)
  · simp only [mul_assoc]
    exact h.trans (by ring)

def bias (C : Fin 3 → ℝ) (U : Set (Cloud S)) := ∑ i, C i * (D.mask i).excessIntegral U

lemma pair_gain (h : Contest α β N A B) (C : Fin 3 → ℝ)
    (hu : MeasurableSet U) (ef : ∀ i, e i ≠ f 1) :
    (∫ x, D.gain (send α β N A B C) e f x * score U (x ∘ e) ∂iid ν 3) =
      avg α β C * base ν U 2 + D.bias C U := by
  have r := D.gain_mean h C (fun i => freq α β i * base ν U 2 + (D.mask i).excessIntegral U)
    (D.seen hu ef)
  refine r.value.trans ?_
  rw [avg,Finset.sum_mul,bias,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma single_gain (h : Contest α β N A B) (C : Fin 3 → ℝ)
    (hu : MeasurableSet U) (fe : ∀ i, f i ≠ e 1)
    (de : ∀ i, d i ≠ e 1) (df : ∀ i, d i ≠ f 0) :
    (∫ x, D.gain (send α β N A B C) e f x * score U (x ∘ d) ∂iid ν 3) =
      avg α β C * base ν U 1 := by
  have r := D.gain_mean h C (fun i => freq α β i * base ν U 1) (D.unseen hu fe de df)
  refine r.value.trans ?_
  rw [avg,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end PairTypes
end Trial
end FinitePoissonSplitting
