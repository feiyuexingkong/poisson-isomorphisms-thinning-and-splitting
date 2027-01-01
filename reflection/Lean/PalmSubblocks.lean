module

public import PalmEdges

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

open RenewalSymmetry.Segment (Piece stitch offset duration offset_mono offset_zero
  offset_step offset_pred stitch_point stitch_pos stitch_roll offset_roll cover)

variable {A : Type*} {len : A → ℝ} {E : Set (Series A)}
  {p q : State (Piece A)} {l r : ℤ}

lemma pos_on {x y : Series A} (len : A → ℝ) (hl : l ≤ 0) (hr : 0 ≤ r)
    (e : ∀ i ∈ Ico l r, x i = y i) (i : ℤ) (hi : i ∈ Icc l r) :
    pos len x i = pos len y i := by
  rw [mem_Icc] at hi
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i h ih =>
    rw [pos_succ,pos_succ,e i ⟨by omega,by omega⟩,ih ⟨by omega,by omega⟩]
  | pred i h ih =>
    rw [pos_pred,pos_pred,e (i-1) ⟨by omega,by omega⟩,ih ⟨by omega,by omega⟩]

lemma offset_on {x y : Series (Piece A)} (hl : l ≤ 0) (hr : 0 ≤ r)
    (e : ∀ i ∈ Ico l r, x i = y i) (i : ℤ) (hi : i ∈ Icc l r) :
    offset x i = offset y i := by
  rw [mem_Icc] at hi
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i h ih =>
    rw [offset_step,offset_step,e i ⟨by omega,by omega⟩,ih ⟨by omega,by omega⟩]
  | pred i h ih =>
    rw [offset_pred,offset_pred,e (i-1) ⟨by omega,by omega⟩,ih ⟨by omega,by omega⟩]

lemma stitch_on {x y : Series (Piece A)} (hl : l ≤ 0) (hr : 0 ≤ r)
    (e : ∀ i ∈ Ico l r, x i = y i)
    (k : ℤ) (hk : k ∈ Ico (offset x l) (offset x r)) : stitch x k = stitch y k := by
  obtain ⟨i,hi,hj⟩ := cover x k
  have li := (offset_mono x).lt_iff_lt.mp (hk.1.trans_lt hj)
  have ir := (offset_mono x).lt_iff_lt.mp (hi.trans_lt hk.2)
  have he := e i ⟨by omega,ir⟩
  have ho := offset_on hl hr e i ⟨by omega,ir.le⟩
  rw [offset_step] at hj
  have h' : offset y i ≤ k ∧ k < offset y (i+1) := by
    rw [offset_step,← ho,← he]
    exact ⟨hi,hj⟩
  have ix := (Segment.which_iff x k i).mpr ⟨hi,by rwa [offset_step]⟩
  have iy := (Segment.which_iff y k i).mpr h'
  simp only [stitch,ix,iy,ho,he]

lemma expand_block (hp : p ∈ Admitted len E) (hq : q ∈ Admitted len E)
    (hl : l ≤ 0) (hr : 0 < r) (b : Block (duration len) l r p q) :
    Block len (edge len p l) (edge len p r) (expand len p) (expand len q) := by
  have eq : p.2 = q.2 := by simpa [point] using b.1 0 ⟨hl,hr.le⟩
  have e := stitch_on hl hr.le b.2
  have ll : offset p.1 l ≤ 0 := by simpa using (offset_mono p.1).monotone hl
  have rr : offset p.1 1 ≤ offset p.1 r := (offset_mono p.1).monotone (by omega)
  have rr' : 0 ≤ offset p.1 r := by simpa using (offset_mono p.1).monotone hr.le
  have m := pos_on len ll rr' e
  let k := index len (stitch p.1,p.2)
  have a := edge_root hp
  simp only [edge,offset_zero,zero_sub] at a
  change -k ≤ 0 ∧ 0 < offset p.1 1 - k at a
  have hk : index len (stitch q.1,q.2) = k := by
    apply index_eq (p := (stitch q.1,q.2)) hq.1.1
    change q.2 ∈ Ico (pos len (stitch q.1) k) (pos len (stitch q.1) (k+1))
    rw [← eq,← m k ⟨by omega,by omega⟩,← m (k+1) ⟨by omega,by omega⟩]
    exact index_hit (p := (stitch p.1,p.2)) hp.1.1
  have me := m k ⟨by omega,by omega⟩
  change Block len (offset p.1 l-k) (offset p.1 r-k) _ _
  constructor
  · intro i hi
    rw [mem_Icc] at hi
    have ei := m (k+i) ⟨by omega,by omega⟩
    change point len (change len k (stitch p.1,p.2)) i =
      point len (change len (index len (stitch q.1,q.2)) (stitch q.1,q.2)) i
    simp only [hk,point,change,pos_roll,ei,eq,me]
  · intro i hi
    rw [mem_Ico] at hi
    simp only [expand,center,change,hk,roll]
    exact e (k+i) ⟨by omega,by omega⟩

end Line
end RenewalSymmetry.Palm
