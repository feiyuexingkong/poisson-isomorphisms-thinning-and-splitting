module

public import PalmObserve

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm

namespace Config
open Line

variable {p q : State ℝ} {n k : ℕ} {i : ℤ}

lemma same_of_agree (hp : Valid id p) (hq : Valid id q) (h : Agree id n p q) :
    same n (observe p) (observe q) := by
  intro t ht
  rw [mem_observe hp.1,mem_observe hq.1]
  exact h t ht none

lemma same.points (h : same n (observe p) (observe q)) (hp : Valid id p) (hq : Valid id q)
    (hi : point id p i ∈ Icc (-(n:ℝ)) n) : ∃ j, point id q j = point id p i :=
  (mem_observe hq.1).mp ((h _ hi).mp ((mem_observe hp.1).mpr ⟨i,rfl⟩))

lemma same.symm {x y : Config} (h : same n x y) : same n y x := fun _ ht => (h _ ht).symm

/-- Two observed consecutive points enclose the same interval, even in
a different valid realization. In particular the length and midpoint agree. -/
lemma same.neighbors (h : same n (observe p) (observe q)) (hp : Valid id p) (hq : Valid id q)
    (hl : -(n:ℝ) ≤ point id p i) (hr : point id p (i+1) ≤ n) :
    ∃ j, mid id q j = mid id p i ∧ q.1 j = p.1 i := by
  have sp := point_strict (p := p) hp.1
  have sq := point_strict (p := q) hq.1
  have si := sp (show i < i+1 by omega)
  obtain ⟨j,hj⟩ := h.points hp hq ⟨hl,si.le.trans hr⟩
  obtain ⟨m,hm⟩ := h.points hp hq ⟨hl.trans si.le,hr⟩
  have jm : j < m := sq.lt_iff_lt.mp (by rw [hj,hm]; exact si)
  have l := sq (show j < j+1 by omega)
  have u := (sq.monotone (show j+1 ≤ m by omega)).trans_eq hm
  obtain ⟨b,hb⟩ := h.symm.points hq hp ⟨(hl.trans_eq hj.symm).trans l.le,u.trans hr⟩
  have ib : i < b := sp.lt_iff_lt.mp (by rw [hb,← hj]; exact l)
  have e : point id q (j+1) = point id p (i+1) :=
    le_antisymm u ((sp.monotone (by omega : i+1 ≤ b)).trans_eq hb)
  refine ⟨j,by rw [mid,mid,hj,e],?_⟩
  rw [point_step,point_step,hj] at e
  exact add_left_cancel e

lemma same.mids (h : same n (observe p) (observe q)) (hp : Valid id p) (hq : Valid id q)
    {l r : ℤ} (hl : -(n:ℝ) ≤ point id p l) (hr : point id p r ≤ n)
    (h1 : point id p l < -(k:ℝ)) (h2 : (k:ℝ) < point id p r)
    (hi : mid id p i ∈ Icc (-(k:ℝ)) k) :
    ∃ j, mid id q j = mid id p i ∧ q.1 j = p.1 i := by
  have sp := point_strict (p := p) hp.1
  have mi := mid_inside (p := p) hp.1 i
  have il : l < i+1 := sp.lt_iff_lt.mp ((h1.trans_le hi.1).trans mi.2)
  have ir : i < r := sp.lt_iff_lt.mp (mi.1.trans (hi.2.trans_lt h2))
  exact h.neighbors hp hq (hl.trans (sp.monotone (by omega))) ((sp.monotone (by omega)).trans hr)

def readRadius (k : ℕ) (p : State ℝ) :=
  radius id p (left id k p) (right id k p)

lemma readRadius_meas (k : ℕ) : Measurable (readRadius k) :=
  radius_meas measurable_id measurable_id (left_meas measurable_id k) (right_meas measurable_id k)

/-- It takes just the neighboring points beyond the requested window to
recover every whole-interval record whose midpoint belongs to that window. -/
theorem agree_of_same (hp : Valid id p) (hq : Valid id q)
    (h : same (readRadius k p) (observe p) (observe q)) : Agree id k p q := by
  let l := left id k p
  let r := right id k p
  obtain ⟨_,_,hl,hr⟩ := handles_window hp k
  obtain ⟨sl,sr⟩ := radius_bounds id p l r
  have lr : point id p l ≤ point id p r := ((hl.trans_le (by simp)).trans hr).le
  obtain ⟨a,ha⟩ := h.points hp hq ⟨sl,lr.trans sr⟩
  obtain ⟨b,hb⟩ := h.points hp hq ⟨sl.trans lr,sr⟩
  intro t ht v
  cases v with
  | none =>
    rw [has,has,← mem_observe hp.1,← mem_observe hq.1]
    exact h _ ⟨sl.trans (hl.le.trans ht.1),ht.2.trans (hr.le.trans sr)⟩
  | some v =>
    constructor
    · rintro ⟨i,rfl,rfl⟩
      exact h.mids hp hq sl sr hl hr ht
    · rintro ⟨i,rfl,rfl⟩
      exact h.symm.mids hq hp (sl.trans_eq ha.symm) (hb.trans_le sr)
        (ha.trans_lt hl) (hr.trans_eq hb.symm) ht

lemma observe_inj : InjOn observe {p | Valid id p} := by
  intro p hp q hq he
  have a (k : ℕ) : Agree id k p q := agree_of_same hp hq (by rw [he];exact fun _ _ => Iff.rfl)
  have b (l r : ℤ) (hl : l ≤ 0) (hr : 0 < r) : Block id l r p q :=
    (a (radius id p l r)).block hp hq hl hr
      (radius_bounds id p l r).1 (radius_bounds id p l r).2
  apply Prod.ext
  · funext j
    exact (b (min j 0) (max j 0 + 1) (by omega) (by omega)).2 j ⟨by omega,by omega⟩
  · simpa [point] using (b 0 1 le_rfl (by decide)).1 0 ⟨le_rfl,by decide⟩

end Config
end RenewalSymmetry.Palm
