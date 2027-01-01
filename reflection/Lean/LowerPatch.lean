module

public import HazardSmooth

@[expose] public section

/-! A compact minorization for a first-hit distribution. -/

open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Hazard

namespace Patch

variable {u v c : ℝ} {A B : Measure ℝ}
def slab (u v c : ℝ) := ENNReal.ofReal c • (volume : Measure ℝ).restrict (Ioo u v)
def bump (u v c x : ℝ) := max 0 (min c (min (x-u) (v-x)))
def base (u v c : ℝ) := (volume : Measure ℝ).withDensity
  (fun x => ENNReal.ofReal (bump u v c x))

lemma cont (u v c : ℝ) : Continuous (bump u v c) := by unfold bump; fun_prop

lemma law (u v c : ℝ) : PDF (base u v c) (bump u v c) :=
  ⟨(cont _ _ _).measurable,fun _ => le_max_left _ _,rfl⟩

lemma bump_le (hc : 0 < c) (x : ℝ) : bump u v c x ≤ c :=
  max_le hc.le (min_le_left _ _)

lemma base_le (hc : 0 < c) : base u v c ≤ slab u v c := by
  have gr : PDF (volume : Measure ℝ) (fun _ => 1) :=
    ⟨measurable_const,fun _ => zero_le_one,by
      simp only [ENNReal.ofReal_one]; exact withDensity_one.symm⟩
  have hh := (gr.restrict (measurableSet_Ioo (a := u) (b := v))).smul hc.le
  unfold base slab
  rw [hh.law]
  apply withDensity_mono
  refine Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal ?_
  by_cases hx : x ∈ Ioo u v
  · rw [indicator_of_mem hx,mul_one]
    exact bump_le hc x
  rw [indicator_of_notMem hx,mul_zero]
  unfold bump
  apply max_le le_rfl
  by_cases h : x ≤ u
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (sub_nonpos.mpr h))
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    (sub_nonpos.mpr (le_of_not_gt (fun a => hx ⟨lt_of_not_ge h,a⟩))))

lemma positive (hc : 0 < c) {x : ℝ} (hx : x ∈ Ioo u v) : 0 < bump u v c x :=
  (lt_min hc (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))).trans_le (le_max_right _ _)

lemma grow {a b : ℝ} (ab : a < b) (uv : u < v) (hc : 0 < c)
    {P : Measure ℝ} {f : ℝ → ℝ} {C : ℝ} (hf : PDF P f) (bdd : ∀ t, f t ≤ C)
    (pos : ∀ x ∈ Ioo a b, 0 < f x) [IsFiniteMeasure (slab u v c)]
    (t : ℝ) (ht : t ∈ Ioo (a+u) (b+v)) : 0 < blend (slab u v c) f t := by
  unfold blend
  rw [integral_pos_iff_support_of_nonneg (fun _ => hf.nonneg _) (hf.shift bdd _)]
  let H := Ioo (max u (t-b)) (min v (t-a))
  have hm : max u (t-b) < min v (t-a) :=
    max_lt (lt_min uv (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
  have sub : H ⊆ support (fun y => f (t-y)) := by
    intro y hy
    exact (pos (t-y) ⟨by linarith [(lt_min_iff.mp hy.2).2],by linarith [(max_lt_iff.mp hy.1).2]⟩).ne'
  have sub' : H ⊆ Ioo u v :=
    fun _ hy => ⟨(max_lt_iff.mp hy.1).1,(lt_min_iff.mp hy.2).1⟩
  refine lt_of_lt_of_le ?_ (measure_mono sub)
  rw [slab,smul_apply,smul_eq_mul,Measure.restrict_eq_self _ sub']
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne'
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hm)).ne'

lemma process (uv : u < v) (hc : 0 < c) (ha : slab u v c ≤ A)
    (hb : slab u v c ≤ B) [IsFiniteMeasure A] [IsFiniteMeasure B] (n : ℕ) :
    ∃ (P : Measure ℝ) (g : ℝ → ℝ) (C : ℝ), IsFiniteMeasure P ∧ P ≤ terms A B n ∧
      PDF P g ∧ Continuous g ∧ (∀ x, g x ≤ C) ∧
      ∀ x ∈ Ioo ((n+1:ℝ)*u) ((n+1:ℝ)*v), 0 < g x := by
  have := isFiniteMeasure_of_le A ha
  induction n with
  | zero =>
    have h : base u v c ≤ A := (base_le hc).trans ha
    exact ⟨_,_,c,isFiniteMeasure_of_le _ h,h,law u v c,cont _ _ _,bump_le hc,
      by simpa using (fun x hx => positive (x := x) (u := u) (v := v) hc hx)⟩
  | succ n ih =>
    obtain ⟨P,g,C,_,dom,p,t,b,z⟩ := ih
    have tc : Continuous (blend (slab u v c) g) := blend_continuous t (p.norm_le b)
    have lo : slab u v c ∗ P ≤ terms A B (n+1) := by
      rw [terms,Measure.conv_comm (slab u v c) P]
      unfold Measure.conv
      exact Measure.map_mono (Measure.prod_mono dom hb) (by fun_prop)
    refine ⟨_,_,_,inferInstanceAs (IsFiniteMeasure (slab u v c ∗ P)),lo,
      p.convolution b tc.measurable,tc,p.blend_bound b,?_⟩
    intro x hx
    apply grow (mul_lt_mul_of_pos_left uv (by positivity : 0 < (n:ℝ)+1)) uv hc p b z
    simpa [Nat.cast_succ, add_mul] using hx

lemma cover {w y : ℝ} (hu : 0 < u) (hv : u < v) (hw : u*v/(v-u) < w)
    (hy : w ≤ y) :
    y ∈ Ioo (((⌊y/v⌋₊:ℝ)+1)*u) (((⌊y/v⌋₊:ℝ)+1)*v) := by
  have vp := hu.trans hv
  have pos : 0 < v-u := sub_pos.mpr hv
  have yy : u*v/(v-u) < y := hw.trans_le hy
  have yp : 0 < y := lt_trans (by positivity) yy
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.floor_le (div_nonneg yp.le vp.le)) 1) hu.le) ?_,
    (div_lt_iff₀ vp).mp (Nat.lt_floor_add_one (y/v))⟩
  have h := (div_lt_iff₀ pos).mp yy
  field_simp
  nlinarith

lemma dominated {P : ℕ → Measure ℝ} {g : ℕ → ℝ → ℝ}
    (p : ∀ n, PDF (P n) (g n)) (dom : ∀ n, P n ≤ terms A B n)
    (N : Finset ℕ) {K : Set ℝ} (mk : MeasurableSet K) {ε : ℝ}
    (b : ∀ y ∈ K, ε ≤ ∑ n ∈ N, g n y) :
    ENNReal.ofReal ε • (volume : Measure ℝ).restrict K ≤ firstLaw A B := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, firstLaw, Measure.sum_apply_of_countable]
  refine le_trans ?_ (le_trans (Finset.sum_le_sum (fun i (_ : i ∈ N) => dom i s))
    (sum_le_tsum N))
  have t : ENNReal.ofReal ε * volume (s ∩ K) = ∫⁻ _ in s ∩ K, ENNReal.ofReal ε := by
    rw [lintegral_const,Measure.restrict_apply_univ]
  rw [t]
  calc
    _ ≤ ∫⁻ y in s ∩ K, ∑ n ∈ N, ENNReal.ofReal (g n y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hs.inter mk)] with y hy
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (p i).nonneg y)]
      exact ENNReal.ofReal_le_ofReal (b y hy.2)
    _ = ∑ n ∈ N, P n (s ∩ K) := by
      rw [lintegral_finsetSum N (fun i _ => (p i).measurable.ennreal_ofReal)]
      exact Finset.sum_congr rfl fun i _ => by rw [(p i).law,withDensity_apply _ (hs.inter mk)]
    _ ≤ _ := Finset.sum_le_sum (fun _ _ => measure_mono inter_subset_left)

end Patch

/-- On every compact subinterval of some final ray the first-success law
dominates a positive multiple of Lebesgue measure. -/
theorem compact_lower {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B]
    {u v c : ℝ} (hu : 0<u) (hv : u<v) (hc : 0<c)
    (ha : ENNReal.ofReal c • volume.restrict (Ioo u v) ≤ A)
    (hb : ENNReal.ofReal c • volume.restrict (Ioo u v) ≤ B) :
    ∃ w : ℝ, 0<w ∧ ∀ x : ℝ, w<x → ∃ ε : ℝ, 0<ε ∧
      ENNReal.ofReal ε • volume.restrict (Icc w x) ≤ firstLaw A B := by
  choose P g C _ dom p t _ pos using Patch.process hv hc ha hb
  have vp := hu.trans hv
  have dv := sub_pos.mpr hv
  let w := u*v/(v-u)+1
  have hw : u*v/(v-u) < w := lt_add_one _
  refine ⟨w,lt_trans (by positivity) hw,fun x hx => ?_⟩
  let N := Finset.range (⌊x/v⌋₊+1)
  have cc : Continuous (fun y => ∑ n ∈ N, g n y) := by fun_prop
  have pp : ∀ y ∈ Icc w x, 0 < ∑ n ∈ N, g n y := by
    intro y hy
    apply Finset.sum_pos' (fun n _ => (p n).nonneg y)
    exact ⟨⌊y/v⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right hy.2 vp.le))),pos _ _ (Patch.cover hu hv hw hy.1)⟩
  obtain ⟨ε,he,b⟩ := isCompact_Icc.exists_forall_le' cc.continuousOn pp
  exact ⟨ε,he,Patch.dominated p dom N measurableSet_Icc b⟩

end RenewalSymmetry.Hazard
