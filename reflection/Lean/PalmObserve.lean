module

public import PalmConfig

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm

namespace Config
open Packet Line
open scoped Classical

/-- Forget interval labels and the distinguished index. On sequences that
do not represent a line, use the empty configuration. -/
def observe (p : State ℝ) : Config where
  pts := if Good id p.1 then range (point id p) else ∅
  finite n := by
    by_cases h : Good id p.1
    · simp only [h,↓reduceIte]
      apply ((h.finite p.2 n).image (point id p)).subset
      rintro _ ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
    · simp [h]

variable {p q : State ℝ} {t : ℝ}

lemma mem_observe (hp : Good id p.1) :
    t ∈ (observe p).pts ↔ ∃ i, point id p i = t := by
  simp [observe,hp,mem_range]

lemma observe_count (p : State ℝ) (k : ℕ) (B : Set ℝ) :
    (count B (shell k (observe p)) : ℝ≥0∞) =
       if Good id p.1 then ∑' i : ℤ, if ringNo (point id p i) = k ∧ point id p i ∈ B
         then (1:ℝ≥0∞) else 0 else 0 := by
  by_cases hp : Good id p.1
  · rw [ite_eq_left hp]
    let s := {i : ℤ | ringNo (point id p i) = k ∧ point id p i ∈ B}
    have hs : s.Finite := (hp.finite p.2 k).subset fun i hi =>
      (ringNo_le _ _).mp hi.1.le
    have e : (shell k (observe p)).pts.filter (· ∈ B) = hs.toFinset.image (point id p) := by
      ext t
      rw [Finset.mem_filter,mem_shell,mem_observe hp,Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨i,rfl⟩,h⟩,hb⟩
        exact ⟨i,hs.mem_toFinset.mpr ⟨h,hb⟩,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨⟨i,rfl⟩,(hs.mem_toFinset.mp hi).1⟩,(hs.mem_toFinset.mp hi).2⟩
    have he (i : ℤ) (hi : i ∉ hs.toFinset) :
        (if ringNo (point id p i) = k ∧ point id p i ∈ B then (1:ℝ≥0∞) else 0) = 0 :=
      ite_eq_right (fun h => hi (hs.mem_toFinset.mpr h))
    rw [tsum_eq_sum he, count,e,Finset.card_image_of_injective _ (point_strict hp).injective]
    have one : ∀ i ∈ hs.toFinset,
        (if ringNo (point id p i) = k ∧ point id p i ∈ B then (1:ℝ≥0∞) else 0) = 1 :=
      fun _ hi => ite_eq_left (hs.mem_toFinset.mp hi)
    rw [Finset.sum_congr rfl one]
    simp
  · have h : (shell k (observe p)).pts = ∅ := by
      ext t
      simp [mem_shell,observe,hp]
    simp [hp,count,h]

lemma observe_meas : Measurable observe := by
  apply meas_iff.mpr
  intro k
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  rintro ⟨B,mB⟩
  change Measurable (fun p => count B (shell k (observe p)))
  have m : Measurable (fun p => (count B (shell k (observe p)) : ℝ≥0∞)) := by
    simp_rw [observe_count]
    apply Measurable.ite (measurable_fst (good_meas measurable_id)) _ measurable_const
    apply Measurable.tsum
    intro i
    have m := point_meas (len := @id ℝ) measurable_id i
    exact Measurable.ite ((measurableSet_eq_fun (ringNo_meas.comp m) measurable_const).inter
      (m mB)) measurable_const measurable_const
  simpa using m.ennreal_toReal.nat_floor

lemma move_valid (hp : Valid id p) (s : ℝ) : Valid id (translate id s p) :=
  center_valid (p := (p.1,p.2+s)) hp.1

lemma mirror_valid (hp : Valid id p) : Valid id (reflect id id p) :=
  reflect_valid hp.1 (fun _ => rfl)

lemma observe_move (hp : Valid id p) (s : ℝ) :
    observe (translate id s p) = move s (observe p) := by
  apply Config.ext
  ext t
  change t ∈ (observe (translate id s p)).pts ↔ t + s ∈ (observe p).pts
  rw [mem_observe (move_valid hp s).1,mem_observe hp.1]
  let j := index id (p.1,p.2+s)
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i+j, sub_eq_iff_eq_add.mp (by
      rw [← shift_indices (len := id) p s (i+j)]
      simpa [j] using hi)⟩
  · rintro ⟨i,hi⟩
    exact ⟨i-j,(shift_indices p s i).trans (sub_eq_iff_eq_add.mpr hi)⟩

lemma observe_mirror (hp : Valid id p) :
    observe (reflect id id p) = mirror (observe p) := by
  apply Config.ext
  ext t
  change t ∈ (observe (reflect id id p)).pts ↔ -t ∈ (observe p).pts
  rw [mem_observe (mirror_valid hp).1,mem_observe hp.1]
  let j := index id (turn id p)
  have e : ∀ i, point id (reflect id id p) (-i - j) = -point id p i :=
    reflect_point (fun _ => rfl) p
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨-(i+j), ?_⟩
    have h := e (-(i+j))
    rw [neg_neg,add_sub_cancel_right,hi] at h
    rw [h,neg_neg]
  · rintro ⟨i,hi⟩
    exact ⟨-i-j,(e i).trans (by rw [hi,neg_neg])⟩

end Config
end RenewalSymmetry.Palm
