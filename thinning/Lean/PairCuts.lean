module

public import Rectangles

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Boxes
variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
variable {G : Set (S ≃ᵐ S)} {f : S × S → ℝ} {E : Set (S × S)}

abbrev four (μ : Measure S) := (μ.prod μ).prod (μ.prod μ)

def change (f : S × S → ℝ) (p : Quad S) :=
  f p.1 + f p.2 - f (cross p).1 - f (cross p).2

def wave (E : Set (S × S)) (f : S × S → ℝ) (p : Quad S) :=
  flag (rect E) p * (change f p / 4)

def perturb (μ : Measure S) (E : Set (S × S)) (f : S × S → ℝ) (x : S × S) :=
  ∫ y, wave E f (x,y) ∂μ.prod μ

lemma cross_meas : Measurable (@cross S) :=
  (measurable_fst.fst.prodMk measurable_snd.snd).prodMk
    (measurable_snd.fst.prodMk measurable_fst.snd)

lemma change_meas (mf : Measurable f) : Measurable (change f) :=
  (((mf.comp measurable_fst).add (mf.comp measurable_snd)).sub
    (mf.comp cross_meas.fst)).sub (mf.comp cross_meas.snd)

lemma wave_meas (me : MeasurableSet E) (mf : Measurable f) : Measurable (wave E f) :=
  (flag_meas (rect_meas me)).mul ((change_meas mf).div_const _)

omit [MeasurableSpace S] in
lemma wave_bound (bf : ∀ x, ‖f x‖ ≤ 1) (p : Quad S) : ‖wave E f p‖ ≤ 1 := by
  have h (x : S × S) := abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (bf x))
  by_cases hp : p ∈ rect E
  · simp only [wave,flag,indicator_of_mem hp,one_mul,Real.norm_eq_abs,change]
    apply abs_le.mpr
    constructor <;> linarith [h p.1,h p.2,h (cross p).1,h (cross p).2]
  · simp [wave,flag,hp]

lemma perturb_meas (me : MeasurableSet E) (mf : Measurable f) :
    Measurable (perturb μ E f) :=
  (wave_meas me mf).stronglyMeasurable.integral_prod_right'.measurable

lemma perturb_bound (me : MeasurableSet E) (mf : Measurable f)
    (bf : ∀ x, ‖f x‖ ≤ 1) (x : S × S) : ‖perturb μ E f x‖ ≤ 1 := by
  have hi : Integrable (fun y => wave E f (x,y)) (μ.prod μ) :=
    int_bdd ((wave_meas me mf).comp measurable_prodMk_left) (fun _ => wave_bound bf _)
  calc
    _ ≤ ∫ y, ‖wave E f (x,y)‖ ∂μ.prod μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : S × S, (1:ℝ) ∂μ.prod μ :=
      integral_mono hi.norm (integrable_const _) (fun _ => wave_bound bf _)
    _ = 1 := by simp

omit [IsProbabilityMeasure μ] in
lemma perturb_off {x : S × S} (h : x ∉ E) : perturb μ E f x = 0 := by
  simp [perturb,wave,flag,rect,h]

lemma perturb_stable (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (se : Stable G E) (sf : ∀ g ∈ G, ∀ x y, f (g x,g y) = f (x,y))
    (g : S ≃ᵐ S) (hg : g ∈ G) (x : S × S) :
    perturb μ E f (g x.1,g x.2) = perturb μ E f x := by
  have mp : MeasurePreserving (⇑(g.prodCongr g)) (μ.prod μ) (μ.prod μ) :=
    (hG g hg).prod (hG g hg)
  unfold perturb
  rw [← mp.integral_comp' (fun y => wave E f ((g x.1,g x.2),y))]
  apply integral_congr_ae
  filter_upwards with y
  change wave E f ((g x.1,g x.2),(g y.1,g y.2)) = _
  have h : ((g x.1,g x.2),(g y.1,g y.2)) ∈ rect E ↔ (x,y) ∈ rect E := by
    simp only [rect,mem_ofPred_eq,cross,se g hg]
  by_cases hr : (x,y) ∈ rect E
  · simp [wave,flag,h.mpr hr,hr,change,cross,sf g hg]
  · simp [wave,flag,hr,mt h.mp hr]

omit [MeasurableSpace S] in
lemma wave_swap (p : Quad S) : wave E f p.swap = wave E f p := by
  have h : p.swap ∈ rect E ↔ p ∈ rect E := by
    simp only [rect,mem_ofPred_eq,cross,Prod.fst_swap,Prod.snd_swap]
    tauto
  by_cases hp : p ∈ rect E
  · simp only [wave,flag,indicator_of_mem (h.mpr hp),indicator_of_mem hp,change,cross,
      Prod.fst_swap,Prod.snd_swap]
    ring
  · simp [wave,flag,hp,mt h.mp hp]

omit [MeasurableSpace S] in
lemma wave_cross (p : Quad S) : wave E f (cross p) = -wave E f p := by
  have h : cross p ∈ rect E ↔ p ∈ rect E := by
    simp only [rect,mem_ofPred_eq,cross]
    tauto
  by_cases hp : p ∈ rect E
  · simp only [wave,flag,indicator_of_mem (h.mpr hp),indicator_of_mem hp]
    unfold change cross
    ring
  · simp [wave,flag,hp,mt h.mp hp]

lemma int_cross (k : Quad S → ℝ) :
    ∫ p, k (cross p) ∂four μ = ∫ p, k p ∂four μ :=
  (preserve_cross μ).integral_comp
    (MeasurableEquiv.ofInvolutive cross (fun _ => rfl) cross_meas).measurableEmbedding k

lemma perturb_test (me : MeasurableSet E) (mf : Measurable f)
    (bf : ∀ x, ‖f x‖ ≤ 1) {k : S × S → ℝ} (mk : Measurable k) (bk : ∀ x, ‖k x‖ ≤ 1) :
    ∫ x, perturb μ E f x * k x ∂μ.prod μ =
      ∫ p, wave E f p * k p.1 ∂four μ := by
  have hi : Integrable (fun p => wave E f p * k p.1) (four μ) :=
    (int_bdd (wave_meas me mf) (wave_bound bf)).mul_bdd
      (mk.comp measurable_fst).aestronglyMeasurable (ae_of_all _ (fun p => bk p.1))
  rw [integral_prod _ hi]
  simp only [perturb,integral_mul_const]

lemma zero_fst (me : MeasurableSet E) (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1)
    {A : Set S} (ma : MeasurableSet A) :
    ∫ x, perturb μ E f x * flag A x.1 ∂μ.prod μ = 0 := by
  rw [perturb_test (k := fun x => flag A x.1) me mf bf ((flag_meas ma).comp measurable_fst) (fun _ => flag_bound _ _)]
  have eq := int_cross (μ := μ) (fun p => wave E f p * flag A p.1.1)
  simp only [wave_cross,show ∀ p : Quad S, (cross p).1.1 = p.1.1 from fun p => rfl,
      neg_mul,integral_neg] at eq
  linarith

lemma zero_snd (me : MeasurableSet E) (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1)
    {A : Set S} (ma : MeasurableSet A) :
    ∫ x, perturb μ E f x * flag A x.2 ∂μ.prod μ = 0 := by
  rw [perturb_test (k := fun x => flag A x.2) me mf bf ((flag_meas ma).comp measurable_snd) (fun _ => flag_bound _ _)]
  have eq := int_cross (μ := μ) (fun p => wave E f p.swap * flag A p.swap.1.2)
  rw [integral_prod_swap (fun p => wave E f p * flag A p.1.2)] at eq
  simp only [wave_swap,wave_cross,
      show ∀ p : Quad S, (cross p).swap.1.2 = p.1.2 from fun p => rfl,
      neg_mul,integral_neg] at eq
  linarith

/-- Alternating four corners converts the integral to a nonnegative square. -/
lemma gain_identity (me : MeasurableSet E) (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1) :
    ∫ p, wave E f p * change f p ∂four μ =
      4 * ∫ x, perturb μ E f x * f x ∂μ.prod μ := by
  have wi := int_bdd (μ := four μ) (wave_meas me mf) (wave_bound bf)
  have ig (k : Quad S → S × S) (mk : Measurable k) :
      Integrable (fun p => wave E f p * f (k p)) (four μ) :=
    wi.mul_bdd (mf.comp mk).aestronglyMeasurable (ae_of_all _ (fun p => bf _))
  have a := ig Prod.fst measurable_fst
  have b := ig Prod.snd measurable_snd
  have c := ig (fun p => (cross p).1) cross_meas.fst
  have d := ig (fun p => (cross p).2) cross_meas.snd
  have ab : Integrable (fun p => wave E f p * f p.1 + wave E f p * f p.2) (four μ) :=
    a.add b
  have abc : Integrable (fun p =>
      wave E f p * f p.1 + wave E f p * f p.2 - wave E f p * f (cross p).1) (four μ) :=
    ab.sub c
  have sw : (∫ p, wave E f p * f p.2 ∂four μ) = ∫ p, wave E f p * f p.1 ∂four μ := by
    have h := integral_prod_swap (μ := μ.prod μ) (ν := μ.prod μ)
      (fun p => wave E f p * f p.1)
    simp only [wave_swap,Prod.fst_swap] at h
    exact h
  have ca := int_cross (μ := μ) (fun p => wave E f p * f p.1)
  have db := int_cross (μ := μ) (fun p => wave E f p * f p.2)
  simp only [wave_cross,neg_mul,integral_neg] at ca db
  rw [perturb_test me mf bf mf bf]
  simp only [change,mul_sub,mul_add]
  rw [integral_sub abc d,integral_sub ab c,integral_add a b]
  linarith

lemma int_change (me : MeasurableSet E) (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun p => wave E f p * change f p) (four μ) := by
  apply (int_bdd (wave_meas me mf) (wave_bound bf)).mul_bdd
    (change_meas mf).aestronglyMeasurable (c := 4)
  filter_upwards with p
  have h (x : S × S) := abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (bf x))
  rw [Real.norm_eq_abs]
  unfold change
  apply abs_le.mpr
  constructor <;> linarith [h p.1,h p.2,h (cross p).1,h (cross p).2]

lemma small_ball {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {z : X → ℝ} (mz : Measurable z)
    (nz : ∀ᵐ x ∂ν, z x ≠ 0) (d : ℝ) (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ ν.real {x | z x ^ 2 ≤ a} < d := by
  let B := fun n => {x : X | z x ^ 2 ≤ Purify.margin n}
  have mb (n : ℕ) : MeasurableSet (B n) :=
    measurableSet_le (mz.pow_const _) measurable_const
  have hl : ∀ᵐ x ∂ν, Tendsto (fun n => flag (B n) x) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [nz] with x hx
    have h := (tendsto_order.mp Purify.margin_zero).2 (z x ^ 2) (sq_pos_of_ne_zero hx)
    apply EventuallyEq.tendsto
    filter_upwards [h] with n hn
    exact indicator_of_notMem (show x ∉ B n from not_le.mpr hn) _
  have cv := tendsto_integral_of_dominated_convergence (F := fun n => flag (B n))
    (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (fun n => (flag_meas (mb n)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all ν (flag_bound _)) hl
  rw [integral_zero] at cv
  obtain ⟨n,hn⟩ := ((tendsto_order.mp cv).2 d hd).exists
  rw [flag_int _ (mb n)] at hn
  exact ⟨Purify.margin n,(Purify.margin_bounds n).1,hn⟩

lemma gain_bound (me : MeasurableSet E) (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    a * (((four μ).real (rect E)) - (four μ).real {p | change f p ^ 2 ≤ a}) ≤
      16 * ∫ x, perturb μ E f x * f x ∂μ.prod μ := by
  let B := {p | change f p ^ 2 ≤ a}
  let W := rect E \ B
  have mb : MeasurableSet B := measurableSet_le ((change_meas mf).pow_const _) measurable_const
  have mw : MeasurableSet W := (rect_meas me).diff mb
  have sub : rect E ⊆ W ∪ B := by
    intro p hp
    by_cases hb : p ∈ B
    · exact Or.inr hb
    · exact Or.inl ⟨hp,hb⟩
  have lm := (measureReal_mono (μ := four μ) sub).trans (measureReal_union_le _ _)
  have bound : a * (four μ).real W ≤ 4 * ∫ p, wave E f p * change f p ∂four μ := by
    rw [← flag_int W mw,← integral_const_mul,← integral_const_mul]
    apply integral_mono ((int_bdd (flag_meas mw) (flag_bound _)).const_mul _)
       ((int_change me mf bf).const_mul _)
    intro p
    change a * flag W p ≤ 4 * (wave E f p * change f p)
    by_cases hp : p ∈ W
    · have hp' : a < change f p ^ 2 := lt_of_not_ge hp.2
      simp only [wave,flag,indicator_of_mem hp,indicator_of_mem hp.1]
      nlinarith
    · by_cases he : p ∈ rect E
      · simp only [wave,flag,indicator_of_notMem hp,indicator_of_mem he]
        nlinarith [sq_nonneg (change f p)]
      · simp [wave,flag,hp,he]
  rw [gain_identity me mf bf] at bound
  have order : (four μ).real (rect E) - (four μ).real B ≤ (four μ).real W := by
    linarith
  exact (mul_le_mul_of_nonneg_left order ha.le).trans (by linarith)

def diagonal (G : Set (S ≃ᵐ S)) : Set (S × S → S × S) :=
  {σ | ∃ g ∈ G, σ = fun p => (g p.1,g p.2)}

def tests (S : Type*) [MeasurableSpace S] : Set (S × S → ℝ) :=
  {k | ∃ A : Set S, MeasurableSet A ∧
      (k = (fun x => flag A x.1) ∨ k = (fun x => flag A x.2))}

lemma tests_int (k : S × S → ℝ) (hk : k ∈ tests S) : Integrable k (μ.prod μ) := by
  obtain ⟨A,ma,h|h⟩ := hk
  · subst k
    exact int_bdd ((flag_meas ma).comp measurable_fst) (fun _ => flag_bound _ _)
  · subst k
    exact int_bdd ((flag_meas ma).comp measurable_snd) (fun _ => flag_bound _ _)

lemma local_gain (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (mf : Measurable f) (bf : ∀ p, ‖f p‖ ≤ 1)
    (sf : ∀ g ∈ G, ∀ x y, f (g x,g y) = f (x,y))
    (nz : ∀ᵐ p ∂four μ, change f p ≠ 0) :
    Purify.LocalGain (μ.prod μ) (diagonal G) (tests S) f := by
  intro δ hd
  by_cases top : δ = ∞
  · refine ⟨1,zero_lt_one,?_⟩
    intro E _ _ h
    exact False.elim (not_lt_of_ge le_top (top ▸ h))
  have pos := ENNReal.toReal_pos hd.ne' top
  have pd : 0 < δ.toReal ^ 4 / 2 := by positivity
  obtain ⟨a,ha,sm⟩ := small_ball (change_meas mf) nz _ pd
  refine ⟨a*(δ.toReal ^ 4/2)/16,by positivity,?_⟩
  intro E me se big
  have st : Stable G E := fun g hg x y => se _ ⟨g,hg,rfl⟩ (x,y)
  refine ⟨perturb μ E f,perturb_meas me mf,perturb_bound me mf bf,
    fun _ hx => perturb_off hx,?_,?_,?_⟩
  · rintro _ ⟨g,hg,rfl⟩ x
    exact perturb_stable hG st sf g hg x
  · rintro _ ⟨A,ma,h|h⟩
    · rw [h]
      exact zero_fst me mf bf ma
    · rw [h]
      exact zero_snd me mf bf ma
  · have bd : δ.toReal ≤ (μ.prod μ).real E :=
      ENNReal.toReal_mono (measure_ne_top _ _) big.le
    have lower := (pow_le_pow_left₀ pos.le bd 4).trans (rect_bound me)
    have hcut : δ.toReal ^ 4 / 2 ≤ (four μ).real (rect E) -
        (four μ).real {p | change f p ^ 2 ≤ a} := by
      change δ.toReal ^ 4 ≤ (four μ).real (rect E) at lower
      linarith
    have h1 := (mul_le_mul_of_nonneg_left hcut ha.le).trans
      (gain_bound me mf bf ha)
    linarith

/-- A single a.e. nonzero rectangular difference suffices for pair cuts. -/
theorem cuts_of_change (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (mf : Measurable f) (bf : ∀ p, ‖f p‖ ≤ 1)
    (sf : ∀ g ∈ G, ∀ x y, f (g x,g y) = f (x,y))
    (nz : ∀ᵐ p ∂four μ, change f p ≠ 0) :
    PairCuts μ G := by
  intro D md sd h hh
  let k := fun p => mark D p * h p
  have feasible : k ∈ Purify.Feasible (μ.prod μ) (diagonal G) D (tests S) k := by
    refine ⟨(mark_measurable md).mul hh.1,?_,?_,?_,fun _ _ => rfl⟩
    · intro p
      by_cases pD : p ∈ D
      · simpa [k,mark,pD] using hh.2.1 p
      · simp [k,mark,pD]
    · intro p hp
      simp [k,mark,hp]
    · rintro _ ⟨g,hg,rfl⟩ ⟨x,y⟩
      by_cases pd : (x,y) ∈ D <;> simp [k,mark,sd g hg,hh.2.2 g hg,pd]
  obtain ⟨C,sub,mc,sc,law⟩ := Purify.cut_of_local_gain (int_bdd mf bf)
    (tests_int (μ := μ)) feasible (local_gain hG mf bf sf nz)
  refine ⟨C,sub,mc,fun g hg x y => sc _ ⟨g,hg,rfl⟩ (x,y),?_⟩
  intro A ma
  have eq (φ : S × S → ℝ) (hp : φ ∈ tests S) :
      ∫ p, Residual D C h p * φ p ∂μ.prod μ = 0 := by
    have intC := Purify.int01 (mark_measurable mc)
      (fun p => show 0 ≤ mark C p ∧ mark C p ≤ 1 by
        by_cases pc : p ∈ C <;> simp [mark,pc]) (tests_int (μ := μ) φ hp)
    have intK := Purify.int01 feasible.1 feasible.2.1 (tests_int (μ := μ) φ hp)
    change ∫ p, (mark C p - k p) * φ p ∂μ.prod μ = 0
    simp only [sub_mul]
    rw [integral_sub intC intK]
    exact sub_eq_zero.mpr (law φ hp)
  exact ⟨eq _ ⟨A,ma,Or.inl rfl⟩,eq _ ⟨A,ma,Or.inr rfl⟩⟩

end Boxes
end EquivariantThinning
