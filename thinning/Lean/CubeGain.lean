module

public import CubeWave
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Purifying a density with a single objective

The normalized alternating difference gives a square in the gain formula.
The box probability bound makes this gain uniform over all invariant sets
of mass bounded away from zero.
-/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Cube

variable {I S : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace S]
variable {μ : I → Measure S} [∀ i, IsProbabilityMeasure (μ i)]
variable {E : Set (I → S)} {f : (I → S) → ℝ}

variable {G : Set (S ≃ᵐ S)}

lemma gain_identity (me : MeasurableSet E) (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1) :
    ∫ p, wave E f p * change f p ∂twice μ =
      N I * ∫ x, perturb μ E f x * f x ∂Measure.pi μ := by
  rw [perturb_test me mf bf mf bf]
  have wi := Boxes.int_bdd (μ := twice μ) (wave_meas me mf) (wave_bound bf)
  have ig (w : Word I) :
      Integrable (fun p => wave E f p * (parity w * f (turn w p).1)) (twice μ) := by
    apply wi.mul_bdd (measurable_const.mul
      (mf.comp (measurable_turn w).fst)).aestronglyMeasurable (c := 1)
    filter_upwards with p
    change ‖parity w * f (turn w p).1‖ ≤ 1
    rw [norm_mul,Real.norm_eq_abs,parity_abs,one_mul]
    exact bf _
  have eq (w : Word I) :
      (∫ p, wave E f p * (parity w * f (turn w p).1) ∂twice μ) =
        ∫ p, wave E f p * f p.1 ∂twice μ := by
    rw [← int_turn μ w (fun p => wave E f p * f p.1)]
    apply integral_congr_ae
    filter_upwards with p
    rw [wave_turn]
    ring
  simp only [change,Finset.mul_sum]
  rw [integral_finsetSum _ (fun w _ => ig w)]
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N]

lemma int_change (me : MeasurableSet E) (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun p => wave E f p * change f p) (twice μ) :=
  (Boxes.int_bdd (wave_meas me mf) (wave_bound bf)).mul_bdd
    (change_meas mf).aestronglyMeasurable (ae_of_all _ (change_bound bf))

omit [MeasurableSpace S] in
lemma gain_square {p : Twins I S} (he : p ∈ full E) :
    N I * (wave E f p * change f p) = change f p ^ 2 := by
  simp only [wave,flag,indicator_of_mem he,one_mul]
  rw [← mul_assoc,mul_div_cancel₀ _ (length_pos I).ne',sq]


lemma gain_bound (me : MeasurableSet E) (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    a * ((twice μ).real (full E) - (twice μ).real {p | change f p ^ 2 ≤ a}) ≤
      N I ^ 2 * ∫ x, perturb μ E f x * f x ∂Measure.pi μ := by
  let B := {p | change f p ^ 2 ≤ a}
  let W := full E \ B
  have mb : MeasurableSet B := measurableSet_le ((change_meas mf).pow_const _) measurable_const
  have mw : MeasurableSet W := (full_meas me).diff mb
  have sub : full E ⊆ W ∪ B := by
    intro p hp
    by_cases hb : p ∈ B
    · exact Or.inr hb
    · exact Or.inl ⟨hp,hb⟩
  have lm := (measureReal_mono (μ := twice μ) sub).trans (measureReal_union_le _ _)
  have bound : a * (twice μ).real W ≤ N I * ∫ p, wave E f p * change f p ∂twice μ := by
    rw [← Boxes.flag_int W mw,← integral_const_mul,← integral_const_mul]
    apply integral_mono ((Boxes.int_bdd (flag_meas mw) (flag_bound _)).const_mul _)
       ((int_change me mf bf).const_mul _)
    intro p
    change a * flag W p ≤ N I * (wave E f p * change f p)
    by_cases hp : p ∈ W
    · rw [gain_square hp.1]
      simp only [flag,indicator_of_mem hp,mul_one]
      exact (lt_of_not_ge hp.2).le
    · by_cases he : p ∈ full E
      · rw [gain_square he]
        simp only [flag,indicator_of_notMem hp,mul_zero]
        exact sq_nonneg _
      · simp [wave,flag,hp,he]
  rw [gain_identity me mf bf,← mul_assoc,← sq] at bound
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr lm) ha.le).trans bound


lemma local_gain (hG : ∀ g ∈ G, ∀ i, MeasurePreserving g (μ i) (μ i))
    (mf : Measurable f) (bf : ∀ p, ‖f p‖ ≤ 1) (sf : Invariant G f)
    (nz : ∀ᵐ p ∂twice μ, change f p ≠ 0) :
    Purify.LocalGain (Measure.pi μ) (action I G) (Tests I S) f := by
  intro δ hd
  by_cases top : δ = ∞
  · refine ⟨1,zero_lt_one,?_⟩
    intro E _ _ h
    exact False.elim (not_lt_of_ge le_top (top ▸ h))
  have pos := ENNReal.toReal_pos hd.ne' top
  have pn := length_pos I
  let m := 2^Fintype.card I
  have pd : 0 < δ.toReal ^ m / 2 := by positivity
  obtain ⟨a,ha,sm⟩ := Boxes.small_ball (change_meas mf) nz _ pd
  refine ⟨a*(δ.toReal ^ m / 2) / (N I ^ 2),by positivity,?_⟩
  intro E me se big
  have st : Stable G E := fun g hg x => se _ ⟨g,hg,rfl⟩ x
  refine ⟨perturb μ E f,perturb_meas me mf,perturb_bound me mf bf,
    fun _ hx => perturb_off hx,?_,fun _ hk => zero_test me mf bf hk,?_⟩
  · rintro _ ⟨g,hg,rfl⟩ x
    exact perturb_move hG st sf g hg x
  · have bd : δ.toReal ≤ (Measure.pi μ).real E :=
      ENNReal.toReal_mono (measure_ne_top _ _) big.le
    have lower := (pow_le_pow_left₀ pos.le bd m).trans (full_mass me)
    have hcut : δ.toReal ^ m / 2 ≤ (twice μ).real (full E) -
        (twice μ).real {p | change f p ^ 2 ≤ a} := by linarith
    apply (div_le_iff₀ (sq_pos_of_pos pn)).mpr
    rw [mul_comm _ (N I ^ 2)]
    exact (mul_le_mul_of_nonneg_left hcut ha.le).trans (gain_bound me mf bf ha)

/-- The indicator has precisely the requested deletion marginals.
There is no restriction on the signs of the bounded tests. -/
def Cuts (μ : I → Measure S) (G : Set (S ≃ᵐ S)) :=
  ∀ B : Set (I → S), MeasurableSet B → Stable G B →
  ∀ h : (I → S) → ℝ, Measurable h → Invariant G h →
    (∀ x, 0 ≤ h x ∧ h x ≤ 1) → (∀ x ∉ B, h x = 0) →
  ∃ D ⊆ B, MeasurableSet D ∧ Stable G D ∧
    ∀ k : (I → S) → ℝ, Measurable k → (∃ i, Omits i k) →
      (∃ C : ℝ, ∀ x, ‖k x‖ ≤ C) →
        ∫ x, flag D x * k x ∂Measure.pi μ = ∫ x, h x * k x ∂Measure.pi μ

theorem cuts_of_change (hG : ∀ g ∈ G, ∀ i, MeasurePreserving g (μ i) (μ i))
    (mf : Measurable f) (bf : ∀ p, ‖f p‖ ≤ 1) (sf : Invariant G f)
    (nz : ∀ᵐ p ∂twice μ, change f p ≠ 0) : Cuts μ G := by
  intro B _mb _sb h mh sh bh off
  have feasible : h ∈ Purify.Feasible (Measure.pi μ) (action I G) B (Tests I S) h := by
    refine ⟨mh,bh,off,?_,fun _ _ => rfl⟩
    rintro _ ⟨g,hg,rfl⟩ x
    exact sh g hg x
  have ti (k : (I → S) → ℝ) (hk : k ∈ Tests I S) : Integrable k (Measure.pi μ) :=
    Boxes.int_bdd hk.1 hk.2.1
  obtain ⟨D,sub,md,sd,law⟩ :=
    Purify.cut_of_local_gain (Boxes.int_bdd mf bf) ti feasible (local_gain hG mf bf sf nz)
  refine ⟨D,sub,md,fun g hg x => sd _ ⟨g,hg,rfl⟩ x,?_⟩
  rintro k mk ⟨i,hi⟩ ⟨C,hC⟩
  let L := max C 1
  have pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have normed : (fun x => k x / L) ∈ Tests I S := by
    refine ⟨mk.div_const _,?_,i,fun x y hy => congrArg (· / L) (hi x y hy)⟩
    intro x
    rw [norm_div,Real.norm_eq_abs L,abs_of_pos pos]
    exact (div_le_one pos).mpr ((hC x).trans (le_max_left _ _))
  have eq := law _ normed
  simp only [← mul_div_assoc,integral_div] at eq
  exact (div_left_inj₀ pos.ne').mp eq


end Cube
end EquivariantThinning
