module

public import PalmAgreement

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

variable {A : Type*} {len : A → ℝ} {p q : State A} {n : ℕ} {l r : ℤ}

/-- A contiguous run of whole intervals with both exterior endpoints. -/
def Block (len : A → ℝ) (l r : ℤ) (p q : State A) : Prop :=
  (∀ i ∈ Icc l r, point len p i = point len q i) ∧ ∀ i ∈ Ico l r, p.1 i = q.1 i

lemma Block.symm (h : Block len l r p q) : Block len l r q p :=
  ⟨fun i hi => (h.1 i hi).symm,fun i hi => (h.2 i hi).symm⟩

lemma Block.mid_eq (h : Block len l r p q) (i : ℤ) (hi : i ∈ Ico l r) :
    mid len p i = mid len q i := by
  rw [mem_Ico] at hi
  rw [mid,mid,h.1 i ⟨hi.1,hi.2.le⟩,h.1 (i+1) ⟨by omega,by omega⟩]

lemma Agree.point_exists (h : Agree len n p q) {i : ℤ}
    (hi : point len p i ∈ Icc (-(n:ℝ)) n) : ∃ j, point len q j = point len p i :=
  (h _ hi none).mp ⟨i,rfl⟩

lemma Agree.zero (h : Agree len n p q) (hp : Valid len p) (hq : Valid len q)
    (hl : -(n:ℝ) ≤ point len p 0) : point len p 0 = point len q 0 := by
  have p0 := zero_interval hp
  have q0 := zero_interval hq
  have sp := point_strict (p := p) hp.1
  have sq := point_strict (p := q) hq.1
  have a : point len p 0 ≤ point len q 0 := by
    obtain ⟨j,hj⟩ := h.point_exists ⟨hl,p0.1.trans (by positivity)⟩
    have hj' : j < 1 := sq.lt_iff_lt.mp (hj.trans_lt (p0.1.trans_lt q0.2))
    exact hj.symm.trans_le (sq.monotone (by omega))
  refine le_antisymm a ?_
  obtain ⟨j,hj⟩ := h.symm.point_exists ⟨hl.trans a,q0.1.trans (by positivity)⟩
  have hj' : j < 1 := sp.lt_iff_lt.mp (hj.trans_lt (q0.1.trans_lt p0.2))
  exact hj.symm.trans_le (sp.monotone (by omega))

lemma Agree.succ (h : Agree len n p q) (hp : Good len p.1) (hq : Good len q.1)
    {i : ℤ} (hl : -(n:ℝ) ≤ point len p i) (hr : point len p (i+1) ≤ n)
    (e : point len p i = point len q i) : point len p (i+1) = point len q (i+1) := by
  have sp := point_strict (p := p) hp
  have sq := point_strict (p := q) hq
  have p' := sp (show i < i+1 by omega)
  have q' := sq (show i < i+1 by omega)
  obtain ⟨j,hj⟩ := h.point_exists ⟨hl.trans p'.le,hr⟩
  have ij : i < j := sq.lt_iff_lt.mp (by rw [hj,← e]; exact p')
  have a : point len q (i+1) ≤ point len p (i+1) := (sq.monotone (by omega : i+1 ≤ j)).trans_eq hj
  obtain ⟨k,hk⟩ := h.symm.point_exists ⟨(hl.trans_eq e).trans q'.le,a.trans hr⟩
  have ik : i < k := sp.lt_iff_lt.mp (by rw [hk,e]; exact q')
  exact le_antisymm ((sp.monotone (by omega : i+1 ≤ k)).trans_eq hk) a

lemma Agree.pred (h : Agree len n p q) (hp : Good len p.1) (hq : Good len q.1)
    {i : ℤ} (hl : -(n:ℝ) ≤ point len p (i-1)) (hr : point len p i ≤ n)
    (e : point len p i = point len q i) : point len p (i-1) = point len q (i-1) := by
  have sp := point_strict (p := p) hp
  have sq := point_strict (p := q) hq
  have p' := sp (show i-1 < i by omega)
  have q' := sq (show i-1 < i by omega)
  obtain ⟨j,hj⟩ := h.point_exists ⟨hl,p'.le.trans hr⟩
  have ji : j < i := sq.lt_iff_lt.mp (by rw [hj,← e]; exact p')
  have a : point len p (i-1) ≤ point len q (i-1) := hj.symm.trans_le (sq.monotone (by omega))
  obtain ⟨k,hk⟩ := h.symm.point_exists ⟨hl.trans a,q'.le.trans (e.symm.trans_le hr)⟩
  have ki : k < i := sp.lt_iff_lt.mp (by rw [hk,e]; exact q')
  exact le_antisymm a (hk.symm.trans_le (sp.monotone (by omega)))

theorem Agree.block (h : Agree len n p q) (hp : Valid len p) (hq : Valid len q)
    (l0 : l ≤ 0) (r0 : 0 < r) (hl : -(n:ℝ) ≤ point len p l) (hr : point len p r ≤ n) :
    Block len l r p q := by
  have sp := (point_strict (p := p) hp.1).monotone
  have eq (i : ℤ) (hi : i ∈ Icc l r) : point len p i = point len q i := by
    rw [mem_Icc] at hi
    induction i using Int.inductionOn' (b := 0) with
    | zero => exact h.zero hp hq (hl.trans (sp l0))
    | succ i hi' ih =>
      exact h.succ hp.1 hq.1 (hl.trans (sp (by omega))) ((sp hi.2).trans hr)
        (ih ⟨by omega,by omega⟩)
    | pred i hi' ih =>
      exact h.pred hp.1 hq.1 (hl.trans (sp hi.1)) ((sp (by omega)).trans hr)
        (ih ⟨by omega,by omega⟩)
  refine ⟨eq,fun i hi => ?_⟩
  rw [mem_Ico] at hi
  have mi := mid_inside (p := p) hp.1 i
  have m : mid len p i ∈ Icc (-(n:ℝ)) n :=
    ⟨(hl.trans (sp hi.1)).trans mi.1.le,
      (mi.2.le.trans (sp (by omega : i+1 ≤ r))).trans hr⟩
  have me : mid len p i = mid len q i := by
    rw [mid,mid,eq i ⟨hi.1,hi.2.le⟩,eq (i+1) ⟨by omega,by omega⟩]
  obtain ⟨j,hj,ha⟩ : ∃ j, mid len q j = mid len p i ∧ q.1 j = p.1 i :=
    (h _ m (some (p.1 i))).mp ⟨i,rfl,rfl⟩
  have ji : j = i := (mid_strict (p := q) hq.1).injective (hj.trans me)
  rw [ji] at ha
  exact ha.symm

lemma Block.one_side (b : Block len l r p q) (hp : Good len p.1)
    (hl : point len p l < -(n:ℝ)) (hr : (n:ℝ) < point len p r)
    (t : ℝ) (ht : t ∈ Icc (-(n:ℝ)) n) (a : Option A) :
    has len p t a → has len q t a := by
  have lo := hl.trans_le ht.1
  have hi := ht.2.trans_lt hr
  have sp := point_strict (p := p) hp
  cases a with
  | none =>
    rintro ⟨i,rfl⟩
    exact ⟨i,(b.1 i ⟨(sp.lt_iff_lt.mp lo).le,(sp.lt_iff_lt.mp hi).le⟩).symm⟩
  | some a =>
    rintro ⟨i,rfl,rfl⟩
    have mi := mid_inside (p := p) hp i
    have il : l < i+1 := sp.lt_iff_lt.mp (lo.trans mi.2)
    have ir : i < r := sp.lt_iff_lt.mp (mi.1.trans hi)
    have ii : i ∈ Ico l r := ⟨by omega,ir⟩
    exact ⟨i,(b.mid_eq i ii).symm,(b.2 i ii).symm⟩

theorem agree_of_block (b : Block len l r p q) (hp : Good len p.1) (hq : Good len q.1)
    (hl : point len p l < -(n:ℝ)) (hr : (n:ℝ) < point len p r) : Agree len n p q := by
  have h : l ≤ r := (point_strict (p := p) hp).le_iff_le.mp
    ((hl.trans_le (by simp)).trans hr).le
  exact fun t ht a => ⟨b.one_side hp hl hr t ht a,
    b.symm.one_side hq ((b.1 l ⟨le_rfl,h⟩).symm.trans_lt hl)
      (hr.trans_eq (b.1 r ⟨h,le_rfl⟩)) t ht a⟩

end Line
end RenewalSymmetry.Palm
