module

public import PalmExpansionLaw

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

open RenewalSymmetry.Segment (Piece stitch offset duration offset_mono offset_zero
  offset_step offset_pred stitch_point stitch_pos stitch_roll offset_roll cover duration_meas
  duration_reflected stitch_meas)

variable {A : Type*} {len : A → ℝ} {E : Set (Series A)}
  {p q : State (Piece A)} {l r i : ℤ}

/-- Position in the expanded indexing of a segment boundary. -/
def edge (len : A → ℝ) (p : State (Piece A)) (i : ℤ) : ℤ :=
  offset p.1 i - index len (stitch p.1,p.2)

lemma edge_strict (len : A → ℝ) (p : State (Piece A)) : StrictMono (edge len p) :=
  fun _ _ h => sub_lt_sub_right (offset_mono p.1 h) _

lemma edge_point (len : A → ℝ) (p : State (Piece A)) (i : ℤ) :
    point len (expand len p) (edge len p i) = point (duration len) p i := by
  simp only [point,edge,expand,center,change,pos_roll,add_sub_cancel,stitch_pos]
  abel

lemma edge_step (len : A → ℝ) (p : State (Piece A)) (i : ℤ) :
    edge len p (i+1) = edge len p i + ((p.1 i).1:ℤ) + 2 := by
  rw [edge,offset_step,edge]
  omega

lemma edge_record (len : A → ℝ) (p : State (Piece A)) (i : ℤ) (j : Fin ((p.1 i).1+2)) :
    (expand len p).1 (edge len p i + (j.val:ℤ)) = (p.1 i).2 j := by
  simp only [edge,expand,center,change,roll,← add_assoc,add_sub_cancel,stitch_point]

lemma edge_root (h : p ∈ Admitted len E) : edge len p 0 ≤ 0 ∧ 0 < edge len p 1 := by
  have a := zero_interval (expand_valid h)
  have b := zero_interval (admitted_valid h)
  have m := point_strict (p := expand len p) (expand_valid h).1
  have u : edge len p 0 < 1 := m.lt_iff_lt.mp (by rw [edge_point];exact b.1.trans_lt a.2)
  exact ⟨by omega,m.lt_iff_lt.mp (by rw [edge_point];exact a.1.trans_lt b.2)⟩

lemma edge_test (h : p ∈ Admitted len E) (j : ℤ) :
    roll j (expand len p).1 ∈ E ↔ j ∈ range (edge len p) := by
  rw [expand,center,change,roll_add,h.1.2]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,by rw [edge,hk,add_sub_cancel_left]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,by rw [edge,add_sub_cancel]⟩

lemma piece_equal {a b : Piece A} (h : a.1 = b.1)
    (e : ∀ (j : Fin (a.1+2)) (k : Fin (b.1+2)), j.val = k.val → a.2 j = b.2 k) : a = b := by
  obtain ⟨n,u⟩ := a
  obtain ⟨m,v⟩ := b
  change n = m at h
  subst m
  exact congrArg (fun z => (⟨n,z⟩ : Piece A)) (funext fun j => e j j rfl)

/-- Matching two indexed ordered subsets only requires an observed
interval bracketing the same origin. -/
lemma align {f g : ℤ → ℤ} (a : StrictMono f) (b : StrictMono g)
    (z : f 0 ≤ 0 ∧ 0 < f 1) (w : g 0 ≤ 0 ∧ 0 < g 1)
    (hl : l ≤ 0) (hr : 0 < r)
    (e : ∀ i ∈ Icc (f l) (f r), i ∈ range f ↔ i ∈ range g)
    (i : ℤ) (hi : i ∈ Icc l r) : f i = g i := by
  have ab (j : ℤ) (h : j ∈ Icc l r) : ∃ k, g k = f j :=
    (e _ ⟨a.monotone h.1,a.monotone h.2⟩).mp ⟨j,rfl⟩
  have ba (j : ℤ) (h : g j ∈ Icc (f l) (f r)) : ∃ k, f k = g j :=
    (e _ h).mpr ⟨j,rfl⟩
  rw [mem_Icc] at hi
  induction i using Int.inductionOn' (b := 0) with
  | zero =>
    obtain ⟨j,hj⟩ := ab 0 ⟨hl,hr.le⟩
    have h1 : j < 1 := b.lt_iff_lt.mp (hj.trans_lt (z.1.trans_lt w.2))
    have x : f 0 ≤ g 0 := hj.symm.trans_le (b.monotone (by omega))
    obtain ⟨k,hk⟩ := ba 0 ⟨(a.monotone hl).trans x,
      w.1.trans (z.2.le.trans (a.monotone (by omega)))⟩
    have h2 : k < 1 := a.lt_iff_lt.mp (hk.trans_lt (w.1.trans_lt z.2))
    exact le_antisymm x (hk.symm.trans_le (a.monotone (by omega)))
  | succ i h ih =>
    have ei := ih ⟨by omega,by omega⟩
    obtain ⟨j,hj⟩ := ab _ hi
    have h1 : i < j := b.lt_iff_lt.mp (by rw [hj,← ei];exact a (by omega))
    have x : g (i+1) ≤ f (i+1) := (b.monotone (by omega : i+1 ≤ j)).trans_eq hj
    obtain ⟨k,hk⟩ := ba (i+1) ⟨((a.monotone (by omega : l ≤ i)).trans_eq ei).trans
      (b.monotone (by omega)),x.trans (a.monotone hi.2)⟩
    have h2 : i < k := a.lt_iff_lt.mp (by rw [hk,ei];exact b (by omega))
    exact le_antisymm ((a.monotone (by omega : i+1 ≤ k)).trans_eq hk) x
  | pred i h ih =>
    have ei := ih ⟨by omega,by omega⟩
    obtain ⟨j,hj⟩ := ab _ hi
    have h1 : j < i := b.lt_iff_lt.mp (by rw [hj,← ei];exact a (by omega))
    have x : f (i-1) ≤ g (i-1) := hj.symm.trans_le (b.monotone (by omega))
    obtain ⟨k,hk⟩ := ba (i-1) ⟨(a.monotone hi.1).trans x,
      ((b.monotone (by omega : i-1 ≤ i)).trans_eq ei.symm).trans (a.monotone (by omega))⟩
    have h2 : k < i := a.lt_iff_lt.mp (by rw [hk,ei];exact b (by omega))
    exact le_antisymm x (hk.symm.trans_le (a.monotone (by omega)))

lemma compress_block {d : ℕ} (test : FiniteTest E d)
    (hp : p ∈ Admitted len E) (hq : q ∈ Admitted len E)
    (hl : l ≤ 0) (hr : 0 < r)
    (b : Block len (edge len p l - d) (edge len p r + d + 1)
      (expand len p) (expand len q)) :
    Block (duration len) l r p q := by
  have e (i : ℤ) (hi : i ∈ Icc (edge len p l) (edge len p r)) :
      i ∈ range (edge len p) ↔ i ∈ range (edge len q) := by
    rw [← edge_test hp,← edge_test hq]
    apply test
    intro k hk
    rw [mem_Icc] at hi hk
    exact b.2 (i+k) (by rw [mem_Ico];omega)
  have a := align (edge_strict len p) (edge_strict len q) (edge_root hp) (edge_root hq) hl hr e
  have between (i : ℤ) (hi : i ∈ Icc l r) : edge len p i ∈ Icc (edge len p l) (edge len p r) :=
    ⟨(edge_strict len p).monotone hi.1,(edge_strict len p).monotone hi.2⟩
  constructor
  · intro i hi
    have hb := between i hi
    rw [mem_Icc] at hb
    rw [← edge_point len p,← edge_point len q,← a _ hi]
    exact b.1 _ (by rw [mem_Icc];omega)
  intro i hi
  rw [mem_Ico] at hi
  have h0 := a i ⟨hi.1,hi.2.le⟩
  have h1 := a (i+1) ⟨by omega,by omega⟩
  rw [edge_step,edge_step] at h1
  apply piece_equal (by omega)
  intro j k ej
  rw [← edge_record len p,← edge_record len q,← h0,← ej]
  have bl := (between i ⟨hi.1,hi.2.le⟩).1
  have br := (between (i+1) ⟨by omega,by omega⟩).2
  rw [edge_step] at br
  exact b.2 _ (by rw [mem_Ico];omega)

end Line
end RenewalSymmetry.Palm
