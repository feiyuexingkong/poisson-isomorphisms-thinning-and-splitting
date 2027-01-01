module

public import ScaleLengths

@[expose] public section

/-!
# A length lower bound from disjoint blocks and containment of the first merged interval
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

open Real Large
namespace Regime
variable (r : Regime m a) {w : ℝ}
include r

lemma half_le : ((m / 2 : ℕ) : ℝ) ≤ endpoint m a :=
  le_trans (by simpa using (Nat.cast_div_le (m := m) (n := 2) (α := ℝ))) r.top_bounds.1

lemma endpoint_nonneg : 0 ≤ endpoint m a := le_trans (by positivity) r.half_le

lemma menu_finite : volume (menu m a) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono r.menu_subset) (by rw [Real.volume_Icc]; finiteness)).ne

lemma menu_block (e : 2*k < m) (v : scale m a b ∈ Icc (k:ℝ) (k + innerWidth m a))
    (u : b ∈ Icc 0 (U a)) : b ∈ menu m a := by
  rw [r.menu_eq]
  exact feasible_block _ ⟨r.size,r.pos,r.tiny,u.1,u.2⟩ e v

lemma lower_length (hw : w ∈ Icc (0:ℝ) 1) (l : w ≤ innerWidth m a) :
    ((m / 2 : ℕ) : ℝ) * (cost m a * w) ≤ volume.real (menu m a) := by
  let s : Fin (m/2) → ℝ := fun i => i.val
  let f := fun i => Ico (back m a (s i)) (back m a (s i+w))
  have p (i) : 0 ≤ s i := Nat.cast_nonneg _
  have t (i) : s i ≤ s i+w := le_add_of_nonneg_right hw.1
  have q (i) : s i+w ≤ endpoint m a := by
    have h : s i+1 ≤ ((m/2:ℕ):ℝ) := by
      unfold s
      exact_mod_cast i.isLt
    exact (add_le_add_right hw.2 _).trans (h.trans r.half_le)
  have u (i) := r.back_spec (show s i ∈ Icc 0 (endpoint m a) from ⟨p i,(t i).trans (q i)⟩)
  have v (i) := r.back_spec (show s i+w ∈ Icc 0 (endpoint m a) from ⟨(p i).trans (t i),q i⟩)
  have sub : ⋃ i, f i ⊆ menu m a := by
    apply iUnion_subset
    intro i b hb
    have y : b ∈ Icc 0 (U a) := ⟨(u i).1.1.trans hb.1,hb.2.le.trans (v i).1.2⟩
    apply r.menu_block (k := i.val) (by have := i.isLt; omega) _ y
    constructor
    · exact (u i).2.symm.le.trans (r.order.monotoneOn (u i).1 y hb.1)
    · exact (r.order.monotoneOn y (v i).1 hb.2.le).trans
        ((v i).2.le.trans (add_le_add_right l _))
  have dis {i j : Fin (m/2)} (h : i < j) : Disjoint (f i) (f j) := by
    have g : s i + 1 ≤ s j := by
      unfold s
      exact_mod_cast (show i.val + 1 ≤ j.val from h)
    have z := (r.back_le ⟨(p i).trans (t i),q i⟩
      ⟨p j,(t j).trans (q j)⟩).mpr ((add_le_add_right hw.2 _).trans g)
    exact Set.disjoint_left.mpr fun _ x y => x.2.not_ge (z.trans y.1)
  have d : Pairwise (Function.onFun Disjoint f) := by
    intro i j h
    exact (lt_or_gt_of_ne h).elim dis (fun v => (dis v).symm)
  refine le_trans ?_ (measureReal_mono sub r.menu_finite)
  rw [measureReal_iUnion_fintype d (fun _ => measurableSet_Ico)]
  have g (i : Fin (m/2)) : cost m a * w ≤ volume.real (f i) := by
    rw [show f i = Ico _ _ from rfl,Real.volume_real_Ico]
    have h := (r.length_bounds (p i) (q i) (t i)).1
    rw [add_sub_cancel_left] at h
    exact h.trans (le_max_left _ _)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => g i)

lemma lower_menu : ((m / 2 : ℕ) : ℝ) * (cost m a * min 1 (innerWidth m a)) ≤
    volume.real (menu m a) := by
  have p := r.pos
  refine r.lower_length ⟨le_min zero_le_one ?_,min_le_left _ _⟩ (min_le_right _ _)
  unfold innerWidth
  positivity

lemma merged (h : 1 ≤ innerWidth m a) :
    Icc 0 (back m a ((m / 2 : ℕ) : ℝ)) ⊆ menu m a := by
  intro b e
  have v := r.back_spec (show ((m / 2 : ℕ) : ℝ) ∈ Icc 0 (endpoint m a)
    from ⟨by positivity,r.half_le⟩)
  have u : b ∈ Icc 0 (U a) := ⟨e.1,e.2.trans v.1.2⟩
  have z := (r.order.monotoneOn u v.1 e.2).trans v.2.le
  let s := scale m a b
  let k := min ⌊s⌋₊ (m/2-1)
  apply r.menu_block (k := k) (by have := r.size; unfold k; omega) _ u
  have p : 0 ≤ s := scale_nonneg r.card r.pos e.1
  constructor
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le p)
  · have l : s ≤ (k:ℝ) + 1 := by
      rcases le_total ⌊s⌋₊ (m/2-1) with l | l
      · rw [show k = ⌊s⌋₊ from min_eq_left l]
        exact (Nat.lt_floor_add_one s).le
      · rw [show k = m/2-1 from min_eq_right l,← Nat.cast_succ,Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by have := r.size; omega : 1 ≤ m/2)]
        exact z
    exact l.trans (add_le_add_right h _)

end Regime

end Tori.Circles
end EquivariantThinning
