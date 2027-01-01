module

public import CubeIff

@[expose] public section

/-!
# Uniformity inside a prescribed invariant set

The unconditional uniform variable from the cut theorem need not stay
uniform after restriction to the fundamental domain of a labelling.
We bisect both parts of each cell, inside and outside the given set.
This preserves the existing fair-tree invariant and the extra identities
needed for the conditional law inside the set.
-/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Cube

variable {I S : Type*}

/-- An event that can be tested without looking at coordinate i. -/
def Blind (i : I) (H : Set (I → S)) :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → (x ∈ H ↔ y ∈ H)

lemma blind_flag {i : I} {H : Set (I → S)} (hH : Blind i H) : Omits i (flag H) := by
  intro x y same
  by_cases e : y ∈ H <;> simp [flag,hH x y same,e]

variable [Fintype I] [MeasurableSpace S] {G : Set (S ≃ᵐ S)}
variable {μ : I → Measure S} [∀ i, IsProbabilityMeasure (μ i)]
variable {B E D L R : Set (I → S)}

def Fraction (μ : I → Measure S) (E B : Set (I → S)) (a : ℝ) :=
  ∀ H : Set (I → S), MeasurableSet H → (∃ i, Blind i H) →
    (Measure.pi μ).real (E ∩ H) = a * (Measure.pi μ).real (B ∩ H)

structure Half (μ : I → Measure S) (G : Set (S ≃ᵐ S)) (D E : Set (I → S)) : Prop where
  sub : D ⊆ E
  meas : MeasurableSet D
  stable : Stable G D
  test : ∀ k : (I → S) → ℝ, Measurable k → (∃ i, Omits i k) →
    (∃ C : ℝ, ∀ x, ‖k x‖ ≤ C) →
    ∫ x, flag D x * k x ∂Measure.pi μ =
      (∫ x, flag E x * k x ∂Measure.pi μ) / 2

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma half_exists (hc : Cuts μ G) (me : MeasurableSet E) (se : Stable G E) :
    ∃ D, Half μ G D E := by
  let f := fun x => (2:ℝ)⁻¹ * flag E x
  have m : Measurable f := measurable_const.mul (flag_meas me)
  have s : Invariant G f := by
    intro g hg x
    by_cases hx : x ∈ E <;> simp [f,flag,se g hg,hx]
  have b (x) : 0 ≤ f x ∧ f x ≤ 1 := by
    by_cases hx : x ∈ E <;> norm_num [f,flag,hx]
  obtain ⟨D,sub,md,sd,law⟩ :=
    hc E me se f m s b (by intro x hx; simp [f,flag,hx])
  refine ⟨D,sub,md,sd,?_⟩
  intro k mk ok bk
  rw [law k mk ok bk]
  simp only [f,mul_assoc]
  rw [integral_const_mul]
  ring

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma int_inter (me : MeasurableSet E) {H : Set (I → S)} (mh : MeasurableSet H) :
    (∫ x, flag E x * flag H x ∂Measure.pi μ) = (Measure.pi μ).real (E ∩ H) := by
  rw [← Boxes.flag_int _ (me.inter mh)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases a : x ∈ E <;> by_cases b : x ∈ H <;> simp [flag,a,b]

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma Half.frac (h : Half μ G D E) (me : MeasurableSet E) :
    Fraction μ D E (2:ℝ)⁻¹ := by
  rintro H mh ⟨i,hi⟩
  have e := h.test (flag H) (flag_meas mh) ⟨i,blind_flag hi⟩ ⟨1,flag_bound _⟩
  rw [int_inter h.meas mh,int_inter me mh] at e
  rw [e]
  ring

lemma int_join (ml : MeasurableSet L) (mr : MeasurableSet R) (dj : Disjoint L R)
    {k : (I → S) → ℝ} (mk : Measurable k) (bk : ∃ a, ∀ x, ‖k x‖ ≤ a) :
    (∫ x, flag (L ∪ R) x * k x ∂Measure.pi μ) =
      (∫ x, flag L x * k x ∂Measure.pi μ) + ∫ x, flag R x * k x ∂Measure.pi μ := by
  obtain ⟨a,ba⟩ := bk
  have ig {A : Set (I → S)} (ma : MeasurableSet A) :
      Integrable (fun x => flag A x * k x) (Measure.pi μ) :=
    (Boxes.int_bdd (flag_meas ma) (flag_bound _)).mul_bdd
      mk.aestronglyMeasurable (ae_of_all _ ba)
  rw [← integral_add (ig ml) (ig mr)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ L
  · simp [flag,hx,disjoint_left.mp dj hx]
  · by_cases hy : x ∈ R <;> simp [flag,hx,hy]

lemma split_cell (hc : Cuts μ G) (mb : MeasurableSet B) (sb : Stable G B)
    (me : MeasurableSet E) (se : Stable G E) :
    ∃ D, Half μ G D E ∧ Fraction μ (D ∩ B) (E ∩ B) (2:ℝ)⁻¹ := by
  have sl : Stable G (E ∩ B) := fun g hg x => and_congr (se g hg x) (sb g hg x)
  have sr : Stable G (E \ B) := fun g hg x => and_congr (se g hg x) (not_congr (sb g hg x))
  obtain ⟨L,hl⟩ := half_exists hc (me.inter mb) sl
  obtain ⟨R,hr⟩ := half_exists hc (me.diff mb) sr
  have df : Disjoint (E ∩ B) (E \ B) :=
    disjoint_left.mpr (fun _ a b => b.2 a.2)
  have dj : Disjoint L R := df.mono hl.sub hr.sub
  have e : (L ∪ R) ∩ B = L := by
    ext x
    exact ⟨fun h => h.1.elim id (fun hx => ((hr.sub hx).2 h.2).elim),
      fun h => ⟨Or.inl h,(hl.sub h).2⟩⟩
  refine ⟨L ∪ R,⟨union_subset (hl.sub.trans inter_subset_left)
    (hr.sub.trans sdiff_subset),hl.meas.union hr.meas,?_,?_⟩,?_⟩
  · exact fun g hg x => or_congr (hl.stable g hg x) (hr.stable g hg x)
  · intro k mk ok bk
    have z := int_join (μ := μ) (me.inter mb) (me.diff mb) df mk bk
    rw [Set.inter_union_sdiff] at z
    rw [int_join hl.meas hr.meas dj mk bk,hl.test k mk ok bk,hr.test k mk ok bk,z]
    ring
  · rw [e]
    exact hl.frac (me.inter mb)

lemma relative_tree (hc : Cuts μ G) (mb : MeasurableSet B) (sb : Stable G B) :
    ∃ C, BalancedTree μ G C ∧ ∀ l, Fraction μ (C l ∩ B) B (prob l) := by
  classical
  have ex (E : Set (I → S)) : ∃ D, (MeasurableSet E ∧ Stable G E) →
      Half μ G D E ∧ Fraction μ (D ∩ B) (E ∩ B) (2:ℝ)⁻¹ := by
    by_cases h : MeasurableSet E ∧ Stable G E
    · obtain ⟨D,t⟩ := split_cell hc mb sb h.1 h.2
      exact ⟨D,fun _ => t⟩
    · exact ⟨∅,fun he => (h he).elim⟩
  choose s hs using ex
  let C := cells (fun E _ => s E)
  have base (l : List Bool) :
      (MeasurableSet (C l) ∧ Stable G (C l)) ∧ Flat μ (C l) (prob l) ∧
        Fraction μ (C l ∩ B) B (prob l) := by
    induction l with
    | nil =>
      refine ⟨⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩,?_,?_⟩
      · simpa [C,cells,prob] using (flat_univ (μ := μ))
      · intro H _ _
        simp [C,cells,prob]
    | cons b l ih =>
      obtain ⟨hd,fr⟩ := hs (C l) ih.1
      have fd : Flat μ (s (C l)) (prob l / 2) := by
        intro k mk ok bk
        rw [hd.test k mk ok bk,ih.2.1 k mk ok bk]
        ring
      have frac : Fraction μ (s (C l) ∩ B) B (prob l / 2) := by
        intro H mh bh
        rw [fr H mh bh,ih.2.2 H mh bh]
        ring
      rw [prob_cons]
      cases b
      · refine ⟨⟨ih.1.1.diff hd.meas,?_⟩,?_,?_⟩
        · exact fun g hg x => and_congr (ih.1.2 g hg x) (not_congr (hd.stable g hg x))
        · have ff := flat_diff ih.1.1 hd.meas hd.sub ih.2.1 fd
          rw [show prob l - prob l / 2 = prob l / 2 by ring] at ff
          exact ff
        · intro H mh bh
          change (Measure.pi μ).real ((C l \ s (C l)) ∩ B ∩ H) = _
          rw [Set.inter_sdiff_distrib_right,Set.inter_sdiff_distrib_right,
            measureReal_sdiff (inter_subset_inter_left _ (inter_subset_inter_left _ hd.sub))
              ((hd.meas.inter mb).inter mh),ih.2.2 H mh bh,frac H mh bh]
          ring
      · exact ⟨⟨hd.meas,hd.stable⟩,fd,frac⟩
  refine ⟨C,⟨rfl,fun l => ?_⟩,fun l => (base l).2.2⟩
  exact ⟨(base l).1.1,(base l).1.2,(base l).2.1,(hs _ (base l).1).1.sub,rfl⟩

section Decode
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {u : Ω → ℕ → Bool} {A : Set Ω}

/-- Apply the usual decoding theorem to a normalized restriction.
The event can have measure zero. -/
lemma decode_on (hu : Measurable u) (ma : MeasurableSet A)
    (fair : ∀ l, ν.real (start u l ∩ A) = prob l * ν.real A)
    (t : ℝ) (a : 0 ≤ t) (b : t ≤ 1) :
    ν.real (below u t ∩ A) = t * ν.real A := by
  by_cases z : ν A = 0
  · have za : ν.real A = 0 := (measureReal_eq_zero_iff).mpr z
    rw [measureReal_mono_null inter_subset_right za,za,mul_zero]
  let m := (ν A)⁻¹ • ν.restrict A
  have pm : IsProbabilityMeasure m := by
    constructor
    rw [show m = (ν A)⁻¹ • ν.restrict A from rfl,smul_apply,smul_eq_mul,
      Measure.restrict_apply_univ,ENNReal.inv_mul_cancel z (measure_ne_top _ _)]
  have eq (R : Set Ω) : m.real R = (ν.real A)⁻¹ * ν.real (R ∩ A) := by
    rw [measureReal_def,show m = (ν A)⁻¹ • ν.restrict A from rfl,smul_apply,smul_eq_mul,
      Measure.restrict_apply' ma,ENNReal.toReal_mul,ENNReal.toReal_inv]
    rfl
  have nz : ν.real A ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨z,measure_ne_top _ _⟩
  have tree (l) : m.real (start u l) = prob l := by
    rw [eq,fair,mul_comm (prob l),inv_mul_cancel_left₀ nz]
  have h := decode_dist hu tree t a b
  rw [eq] at h
  calc
    _ = ν.real A * ((ν.real A)⁻¹ * ν.real (below u t ∩ A)) := (mul_inv_cancel_left₀ nz _).symm
    _ = _ := by rw [h,mul_comm]

end Decode

structure RelativeUniform (μ : I → Measure S) (G : Set (S ≃ᵐ S)) (B : Set (I → S))
    (u : (I → S) → ℝ) : Prop where
  meas : Measurable u
  stable : Invariant G u
  unit : ∀ x, 0 ≤ u x ∧ u x ≤ 1
  law : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Fraction μ ({x | u x ≤ t} ∩ B) B t

theorem relative_uniform (hc : Cuts μ G) (mb : MeasurableSet B) (sb : Stable G B) :
    ∃ u, RelativeUniform μ G B u := by
  obtain ⟨C,tree,fair⟩ := relative_tree hc mb sb
  refine ⟨decode ∘ digits C,decode_meas.comp (digits_meas tree),?_,fun _ => decode_unit _,?_⟩
  · exact fun g hg x => congrArg decode (digits_move tree g hg x)
  intro t a b H mh bh
  have e (l : List Bool) : start (digits C) l = C l :=
    Set.ext (fun x => history_cell tree x l.length l rfl)
  have le (l) : (Measure.pi μ).real (start (digits C) l ∩ (B ∩ H)) =
      prob l * (Measure.pi μ).real (B ∩ H) := by
    rw [e,← Set.inter_assoc]
    exact fair l H mh bh
  rw [Set.inter_assoc]
  exact decode_on (digits_meas tree) (mb.inter mh) le t a b

end Cube
end EquivariantThinning
