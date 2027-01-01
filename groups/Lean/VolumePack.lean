module

public import PatternChoice

@[expose] public section

/-!
# Volumes and finite packings of balls
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
namespace Scene
variable (S : Scene η)


def vol (s : ℝ) := η.real (closedBall S.o s)

lemma vol_nonneg (s : ℝ) : 0 ≤ S.vol s := measureReal_nonneg

variable [BorelSpace E]

lemma vol_at (x : E) (s : ℝ) : η.real (closedBall x s) = S.vol s := by
  obtain ⟨g,hg,rfl⟩ := S.trans x
  have e : g ⁻¹' closedBall (g S.o) s = closedBall S.o s := by
    ext z
    rw [mem_preimage,mem_closedBall,mem_closedBall,g.isometry.dist_eq]
  exact ((S.preserve g hg).measureReal_preimage measurableSet_closedBall.nullMeasurableSet).symm.trans
    (congrArg _ e)

def pack (s : ℝ) (T : Finset E) :=
  (T : Set E).PairwiseDisjoint (fun x => closedBall x s)

def cover (s : ℝ) (T : Finset E) := ⋃ x ∈ T, closedBall x s

lemma cover_upper (s : ℝ) (T : Finset E) :
    η.real (cover s T) ≤ T.card * S.vol s := by
  simpa only [cover,S.vol_at,Finset.sum_const,nsmul_eq_mul] using
    (measureReal_biUnion_finset_le (μ := η) T fun x => closedBall x s)

variable [ProperSpace E] [IsFiniteMeasureOnCompacts η]

omit [BorelSpace E] in
lemma vol_mono : Monotone S.vol :=
  fun _ _ h => measureReal_mono (closedBall_subset_closedBall h) (isCompact_closedBall _ _).measure_lt_top.ne

lemma cover_measure (s : ℝ) {T : Finset E} (h : pack s T) :
    η.real (cover s T) = T.card * S.vol s := by
  rw [cover,measureReal_biUnion_finset h (fun _ _ => measurableSet_closedBall)
    (fun _ _ => (isCompact_closedBall _ _).measure_lt_top.ne)]
  simp only [S.vol_at,Finset.sum_const,nsmul_eq_mul]

variable [η.IsOpenPosMeasure]

omit [BorelSpace E] in
lemma vol_pos {s : ℝ} (hs : 0 < s) : 0 < S.vol s :=
  ENNReal.toReal_pos (measure_closedBall_pos η S.o hs).ne' (isCompact_closedBall _ _).measure_lt_top.ne

omit [η.IsOpenPosMeasure] in
lemma pack_bound {s t : ℝ} {T : Finset E} (h : pack s T)
    (b : (T : Set E) ⊆ closedBall S.o t) :
    T.card * S.vol s ≤ S.vol (t+s) := by
  rw [← S.cover_measure s h]
  refine measureReal_mono ?_ (isCompact_closedBall _ _).measure_lt_top.ne
  intro z hz
  obtain ⟨x,hx,hz⟩ := mem_iUnion₂.mp hz
  exact mem_closedBall.mpr ((dist_triangle _ x _).trans (by
    linarith [mem_closedBall.mp hz,mem_closedBall.mp (b hx)]))

omit [BorelSpace E] [ProperSpace E] [IsFiniteMeasureOnCompacts η] [η.IsOpenPosMeasure]
    [MeasurableSpace E] in
lemma pack_insert [DecidableEq E] {s : ℝ} (hs : 0 ≤ s) {T : Finset E}
    (h : pack s T) {x : E} (h0 : x ∉ cover (2*s) T) : x ∉ T ∧ pack s (insert x T) := by
  refine ⟨fun hx => h0 (mem_iUnion₂.mpr ⟨x,hx,mem_closedBall_self (by positivity)⟩),?_⟩
  rw [pack,Finset.coe_insert,Set.pairwiseDisjoint_insert]
  refine ⟨h,fun y hy _ => Set.disjoint_left.mpr fun z hx hz => ?_⟩
  apply h0
  exact mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr (by
    linarith [mem_closedBall.mp hx,mem_closedBall.mp hz,dist_triangle x z y,dist_comm x z])⟩

theorem net {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∃ T : Finset E, pack s T ∧ (T : Set E) ⊆ closedBall S.o t ∧
      closedBall S.o t ⊆ cover (2*s) T ∧ S.vol t ≤ T.card * S.vol (2*s) := by
  classical
  let valid (n : ℕ) := ∃ T : Finset E, pack s T ∧
    (T : Set E) ⊆ closedBall S.o t ∧ T.card = n
  have hz : valid 0 := ⟨∅,by simp [pack],by simp,rfl⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (S.vol (t+s) / S.vol s)
  have bound (n) (h : valid n) : n ≤ N := by
    obtain ⟨T,ht,hb,rfl⟩ := h
    exact_mod_cast ((le_div_iff₀ (S.vol_pos hs)).mpr (S.pack_bound ht hb)).trans hN.le
  obtain ⟨T,ht,hb,he⟩ := Nat.findGreatest_spec (Nat.zero_le N) hz
  have hcover : closedBall S.o t ⊆ cover (2*s) T := by
    intro x hx
    by_contra no
    obtain ⟨h0,hi⟩ := pack_insert hs.le ht no
    have above : valid (T.card+1) := ⟨insert x T,hi,
      by rw [Finset.coe_insert]; exact insert_subset hx hb,Finset.card_insert_of_notMem h0⟩
    exact Nat.findGreatest_is_greatest (by rw [← he]; omega) (bound _ above) above
  refine ⟨T,ht,hb,hcover,(measureReal_mono hcover ?_).trans (S.cover_upper _ _)⟩
  exact ((isBounded_biUnion_finset T).mpr (fun _ _ => isBounded_closedBall)).measure_lt_top.ne

omit [BorelSpace E] [IsFiniteMeasureOnCompacts η] [η.IsOpenPosMeasure] in
theorem far_pack [NoncompactSpace E] {s : ℝ} (hs : 0 < s) (t : ℝ) (n : ℕ) :
    ∃ T : Finset E, pack s T ∧ (∀ x ∈ T, t < dist x S.o) ∧ T.card = n := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp [pack],by simp,rfl⟩
  | succ n ih =>
    obtain ⟨T,ht,hb,he⟩ := ih
    have b : IsBounded (cover (2*s) T) :=
      (isBounded_biUnion_finset T).mpr fun _ _ => isBounded_closedBall
    obtain ⟨R,hR⟩ := b.subset_closedBall S.o
    obtain ⟨x,hx⟩ := distant S.o (max R t)
    rw [dist_comm,max_lt_iff] at hx
    obtain ⟨h0,hi⟩ := pack_insert hs.le ht (x := x)
      (fun m => hx.1.not_ge (mem_closedBall.mp (hR m)))
    refine ⟨insert x T,hi,?_,by rw [Finset.card_insert_of_notMem h0,he]⟩
    intro y hy
    exact (Finset.mem_insert.mp hy).elim (fun e => e.symm ▸ hx.2) (hb y)

theorem vol_unbounded [NoncompactSpace E] (u : ℝ) : ∃ t : ℝ, u < S.vol t := by
  have h := S.vol_pos (show (0:ℝ)<1 by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (u / S.vol 1)
  obtain ⟨T,ht,_,he⟩ := S.far_pack (by norm_num : (0:ℝ)<1) 0 n
  obtain ⟨R,hR⟩ := T.finite_toSet.isBounded.subset_closedBall S.o
  refine ⟨R+1,lt_of_lt_of_le ?_ (S.pack_bound ht hR)⟩
  rw [he]
  exact (div_lt_iff₀ h).mp hn

end Scene
end Homogeneous
