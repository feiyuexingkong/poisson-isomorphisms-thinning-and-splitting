module

public import CubePair

@[expose] public section

/-!
# Identifying deletion marginals with conditional probabilities

Averages over a fresh coordinate are measurable tests themselves.
This gives a pointwise-in-the-conditioning-variable formulation of the
identities defining cuts.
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

def avg (μ : I → Measure S) (i : I) (E : Set (I → S)) (x : I → S) :=
  ∫ y, flag E (firstFresh i (x,y)) ∂Measure.pi μ

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma avg_omit (i : I) (E : Set (I → S)) : Omits i (avg μ i E) := by
  intro x y same
  have eq (r : I → S) : firstFresh i (x,r) = firstFresh i (y,r) := by
    funext j
    by_cases hj : j=i
    · subst j
      rw [fresh_eq,fresh_eq]
    · rw [fresh_neq hj,fresh_neq hj,same j hj]
  simp only [avg,eq]

lemma avg_meas (i : I) (me : MeasurableSet E) : Measurable (avg μ i E) :=
  ((flag_meas me).comp (mp_firstFresh μ i).measurable).stronglyMeasurable.integral_prod_right'.measurable

lemma avg_real (i : I) (me : MeasurableSet E) (x : I → S) :
    avg μ i E x = (Measure.pi μ).real {y | firstFresh i (x,y) ∈ E} := by
  let A := {y | firstFresh i (x,y) ∈ E}
  have ma : MeasurableSet A :=
    me.preimage ((mp_firstFresh μ i).measurable.comp measurable_prodMk_left)
  rw [← Boxes.flag_int _ ma]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : firstFresh i (x,y) ∈ E <;> simp [A,flag,h]

lemma avg_bound (i : I) (me : MeasurableSet E) (x : I → S) : ‖avg μ i E x‖ ≤ 1 := by
  rw [avg_real i me,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one


lemma avg_identity (i : I) (me : MeasurableSet E) (mf : Measurable f)
    {C : ℝ} (bf : ∀ x, ‖f x‖ ≤ C) (hf : Omits i f) :
    ∫ x, avg μ i E x * f x ∂Measure.pi μ = ∫ x, flag E x * f x ∂Measure.pi μ := by
  have eq (p : Twins I S) : f (turn (unitBit i) p).1 = f p.1 :=
    hf _ _ (fun _ hj => bit_preserves hj p)
  have h := int_turn μ (unitBit i) (fun p => flag E p.1 * f p.1)
  have hi : Integrable (fun p => flag E (firstFresh i p) * f p.1) (twice μ) :=
    (Boxes.int_bdd ((flag_meas me).comp (mp_firstFresh μ i).measurable)
      (fun _ => flag_bound _ _)).mul_bdd
      (mf.comp measurable_fst).aestronglyMeasurable (ae_of_all _ (fun _ => bf _))
  simp only [eq] at h
  have fst := integral_fun_fst (μ := Measure.pi μ) (ν := Measure.pi μ) (fun x => flag E x * f x)
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at fst
  rw [← fst,← h]
  change _ = ∫ p, flag E (firstFresh i p) * f p.1 ∂twice μ
  rw [integral_prod _ hi]
  simp only [avg,integral_mul_const]

def Flat (μ : I → Measure S) (E : Set (I → S)) (a : ℝ) :=
  ∀ k : (I → S) → ℝ, Measurable k → (∃ i, Omits i k) →
    (∃ C : ℝ, ∀ x, ‖k x‖ ≤ C) →
    ∫ x, flag E x * k x ∂Measure.pi μ = a * ∫ x, k x ∂Measure.pi μ

lemma avg_flat (i : I) (me : MeasurableSet E) {a : ℝ} (hf : Flat μ E a) :
    ∀ᵐ x ∂Measure.pi μ, avg μ i E x = a := by
  let k := fun x => avg μ i E x - a
  have mk : Measurable k := (avg_meas i me).sub measurable_const
  have bk (x : I → S) : ‖k x‖ ≤ 1 + ‖a‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (avg_bound i me x) _)
  have ok : Omits i k := fun _ _ h => congrArg (· - a) (avg_omit i E _ _ h)
  have hi : Integrable k (Measure.pi μ) :=
    Integrable.of_bound mk.aestronglyMeasurable _ (ae_of_all _ bk)
  have ig : Integrable (fun x => avg μ i E x * k x) (Measure.pi μ) :=
    hi.bdd_mul (avg_meas i me).aestronglyMeasurable (ae_of_all _ (avg_bound i me))
  have zero : ∫ x, k x * k x ∂Measure.pi μ = 0 := by
    have p : (fun x => k x * k x) = fun x => avg μ i E x * k x - a * k x :=
      funext fun x => sub_mul _ _ _
    rw [p,integral_sub ig (hi.const_mul _),integral_const_mul,avg_identity i me mk bk ok,
      hf k mk ⟨i,ok⟩ ⟨_,bk⟩,sub_self]
  have hh := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_self_nonneg (k x))
    (hi.mul_bdd mk.aestronglyMeasurable (ae_of_all _ bk))).mp zero
  filter_upwards [hh] with x hx
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hx)


omit [DecidableEq I] [∀ i, IsProbabilityMeasure (μ i)] in
lemma flat_univ : Flat μ univ 1 := by
  intro k _ _ _
  simp [flag]

omit [DecidableEq I] in
lemma flat_diff {A B : Set (I → S)} {a b : ℝ}
    (ma : MeasurableSet A) (mb : MeasurableSet B) (sub : B ⊆ A)
    (fa : Flat μ A a) (fb : Flat μ B b) : Flat μ (A \ B) (a-b) := by
  rintro k mk ok ⟨C,bk⟩
  have ig {E : Set (I → S)} (me : MeasurableSet E) :
      Integrable (fun x => flag E x * k x) (Measure.pi μ) :=
    (Boxes.int_bdd (flag_meas me) (flag_bound _)).mul_bdd
      mk.aestronglyMeasurable (ae_of_all _ bk)
  have eq (x : I → S) : flag (A \ B) x = flag A x - flag B x := by
    by_cases h : x ∈ B
    · simp [flag,h,sub h]
    · by_cases hx : x ∈ A <;> simp [flag,h,hx]
  simp only [eq,sub_mul]
  rw [integral_sub (ig ma) (ig mb),fa k mk ok ⟨_,bk⟩,fb k mk ok ⟨_,bk⟩]

omit [DecidableEq I] [∀ i, IsProbabilityMeasure (μ i)] in
lemma split_flat (hc : Cuts μ G) {B : Set (I → S)} {a : ℝ}
    (mb : MeasurableSet B) (sb : Stable G B) (fb : Flat μ B a) :
    ∃ D ⊆ B, MeasurableSet D ∧ Stable G D ∧ Flat μ D (a/2) := by
  let h := fun x => (2:ℝ)⁻¹ * flag B x
  have mh : Measurable h := measurable_const.mul (flag_meas mb)
  have sh : Invariant G h := by
    intro g hg x
    by_cases hx : x ∈ B <;> simp [h,flag,sb g hg,hx]
  have bh (x : I → S) : 0 ≤ h x ∧ h x ≤ 1 := by
    by_cases hx : x ∈ B <;> norm_num [h,flag,hx]
  obtain ⟨D,sub,md,sd,law⟩ := hc B mb sb h mh sh bh (by intro x hx; simp [h,flag,hx])
  refine ⟨D,sub,md,sd,?_⟩
  intro k mk ok bk
  rw [law k mk ok bk]
  simp only [h,mul_assoc]
  rw [integral_const_mul,fb k mk ok bk]
  ring


end Cube
end EquivariantThinning
