module

public import PalmParsingBridge
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

@[expose] public section

/-! Finite window observations use the counting sigma-field. The
enumeration proof is adapted from IIDCloud.lean and CloudStandard.lean
of the Poisson splitting project. -/

open MeasureTheory Set Function
noncomputable section
namespace RenewalSymmetry.Palm.Packet

variable {S : Type*} {n m : ℕ}

@[ext] structure Cloud (S : Type*) where
  pts : Finset S

instance : EmptyCollection (Cloud S) := ⟨⟨∅⟩⟩

def Cloud.card (a : Cloud S) := a.pts.card

@[simp] lemma pts_empty : (∅ : Cloud S).pts = ∅ := rfl
@[simp] lemma card_empty : (∅ : Cloud S).card = 0 := rfl

open scoped Classical in
def count (A : Set S) (a : Cloud S) : ℕ := (a.pts.filter (· ∈ A)).card

open scoped Classical in
def sample (x : Fin n → S) : Cloud S :=
  if Function.Injective x then ⟨Finset.univ.image x⟩ else ∅

lemma mem_sample {x : Fin n → S} (hx : Function.Injective x) {y : S} :
    y ∈ (sample x).pts ↔ ∃ i, x i = y := by
  classical
  simp [sample,hx]

variable [MeasurableSpace S]

instance : MeasurableSpace (Cloud S) :=
  MeasurableSpace.comap (fun a : Cloud S => fun A : {A : Set S // MeasurableSet A} =>
    count A.1 a) inferInstance

lemma measurable_count {A : Set S} (hA : MeasurableSet A) : Measurable (count A) :=
  (measurable_pi_apply (⟨A,hA⟩ : {A : Set S // MeasurableSet A})).comp
    (comap_measurable (fun a : Cloud S => fun B : {B : Set S // MeasurableSet B} =>
      count B.1 a))

lemma measurable_card : Measurable (Cloud.card (S := S)) := by
  have e : Cloud.card (S := S) = count univ := by
    funext a
    simp [Cloud.card,count]
  rw [e]
  exact measurable_count MeasurableSet.univ

lemma measurable_injective [MeasurableEq S] :
    MeasurableSet {x : Fin n → S | Function.Injective x} := by
  have e : {x : Fin n → S | Function.Injective x} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i ≠ j, {x | x i = x j}ᶜ := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff]
    exact ⟨fun h i j hij he => hij (h he), fun h i j he => by
      by_contra hij
      exact h i j hij he⟩
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

open scoped Classical in
omit [MeasurableSpace S] in
lemma count_sample (A : Set S) {x : Fin n → S} (hx : Function.Injective x) :
    count A (sample x) = (Finset.univ.filter fun i => x i ∈ A).card := by
  simp only [count,sample,ite_eq_left hx,Finset.filter_image,Finset.card_image_of_injective _ hx]

lemma measurable_sample [MeasurableEq S] : Measurable (sample (S := S) (n := n)) := by
  classical
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  rintro ⟨A,hA⟩
  change Measurable (fun x : Fin n → S => count A (sample x))
  have e : (fun x : Fin n → S => count A (sample x)) = fun x : Fin n → S =>
      if Function.Injective x then ∑ i, if x i ∈ A then (1 : ℕ) else 0 else 0 := by
    funext x
    by_cases hx : Function.Injective x
    · rw [ite_eq_left hx,count_sample _ hx,Finset.card_filter]
    · simp [sample,hx,count]
  rw [e]
  exact Measurable.ite measurable_injective
    (Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hA.preimage (measurable_pi_apply i)) measurable_const measurable_const)
    measurable_const

section Enumeration
variable [StandardBorelSpace S]

/-- Count classes, with their inherited sigma-fields. -/
abbrev Class (S : Type*) (n : ℕ) := {a : Cloud S // a.card = n}

@[instance_reducible] def lay : LinearOrder S :=
  LinearOrder.lift' (embeddingReal S) (measurableEmbedding_embeddingReal S).injective

/-- A measurable section used to descend a label-independent rule to configurations.
It has no symmetry requirement. -/
def enum (a : Class S n) : Fin n → S :=
  let _ := lay (S := S)
  a.val.pts.orderEmbOfFin a.property

lemma enum_inj (a : Class S n) : Function.Injective (enum a) := by
  let _ := lay (S := S)
  exact (a.val.pts.orderEmbOfFin a.property).injective

lemma enum_sample (a : Class S n) : sample (enum a) = a := by
  let _ := lay (S := S)
  apply Cloud.ext
  ext y
  rw [mem_sample (enum_inj a)]
  exact Set.ext_iff.mp (a.val.pts.range_orderEmbOfFin a.property) y

lemma strict_enum (a : Class S n) : StrictMono (embeddingReal S ∘ enum a) := by
  let _ := lay (S := S)
  exact fun _ _ hij => (a.val.pts.orderEmbOfFin a.property).strictMono hij

lemma enum_test (a : Class S n) (i : Fin n) (t : ℝ) :
    embeddingReal S (enum a i) < t ↔ i.val < count (embeddingReal S ⁻¹' Iio t) a := by
  classical
  let A := embeddingReal S ⁻¹' Iio t
  let L := Finset.univ.filter fun j => enum a j ∈ A
  have ec : count A a = L.card := by
    have c := count_sample A (enum_inj a)
    rw [enum_sample] at c
    exact c
  rw [ec]
  constructor
  · intro lt
    have sub : Finset.Iic i ⊆ L := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((strict_enum a).monotone (Finset.mem_Iic.mp hj)).trans_lt lt⟩
    simpa using Finset.card_le_card sub
  · intro h
    by_contra he
    have sub : L ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! ge
      exact he (((strict_enum a).monotone ge).trans_lt (Finset.mem_filter.mp hj).2)
    have := Finset.card_le_card sub
    exact h.not_ge (by simpa using this)

lemma measurable_enum : Measurable (enum (S := S) (n := n)) := by
  apply Measurable.of_eval
  intro i
  apply (measurableEmbedding_embeddingReal S).measurable_comp_iff.mp
  apply measurable_of_Iio
  intro t
  have e : (embeddingReal S ∘ fun a : Class S n => enum a i) ⁻¹' Iio t =
      {a | i.val < count (embeddingReal S ⁻¹' Iio t) a.val} :=
    Set.ext fun a => enum_test a i t
  rw [e]
  exact measurableSet_lt measurable_const
    ((measurable_count ((measurable_embeddingReal S) measurableSet_Iio)).comp
      measurable_subtypeVal)

end Enumeration

variable [StandardBorelSpace S]

omit [StandardBorelSpace S] in
theorem measurable_on_classes {Y : Type*} [MeasurableSpace Y] {f : Cloud S → Y}
    (h : ∀ n, Measurable (f ∘ (Subtype.val : Class S n → Cloud S))) :
    Measurable f := by
  intro A ha
  have e : f ⁻¹' A = ⋃ n, Subtype.val '' ((f ∘ (Subtype.val : Class S n → Cloud S)) ⁻¹' A) := by
    ext a
    rw [mem_iUnion]
    constructor
    · exact fun h => ⟨a.card,⟨a,rfl⟩,h,rfl⟩
    · rintro ⟨n,b,hb,rfl⟩
      exact hb
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (MeasurableEmbedding.subtypeVal (measurableSet_eq_fun measurable_card
      (measurable_const (a := n)))).measurableSet_image' (h n ha)

def finitePack (a : Cloud S) : ℕ × ℝ :=
  (a.card,embeddingReal (Fin a.card → S) (enum ⟨a,rfl⟩))

theorem finitePack_class (n : ℕ) (a : Class S n) :
    finitePack a.val = (n,embeddingReal (Fin n → S) (enum a)) := by
  obtain ⟨a,rfl⟩ := a
  rfl

theorem measurable_finitePack : Measurable (finitePack (S := S)) := by
  apply measurable_on_classes
  intro n
  simp only [comp_def,finitePack_class]
  exact measurable_const.prodMk ((measurable_embeddingReal _).comp measurable_enum)

open scoped Classical in
def finiteUnpack (p : ℕ × ℝ) : Cloud S :=
  if _h : Nonempty (Fin p.1 → S) then
    sample ((measurableEmbedding_embeddingReal (Fin p.1 → S)).invFun p.2)
  else ∅

theorem measurable_finiteUnpack : Measurable (finiteUnpack (S := S)) := by
  apply measurable_from_prod_countable_right
  intro n
  by_cases h : Nonempty (Fin n → S)
  · simp only [finiteUnpack,dite_eq_left h]
    exact measurable_sample.comp (measurableEmbedding_embeddingReal _).measurable_invFun
  · simp only [finiteUnpack,dite_eq_right h]
    exact measurable_const

theorem left_finitePack : LeftInverse (finiteUnpack (S := S)) finitePack := by
  intro a
  let b : Class S a.card := ⟨a,rfl⟩
  have h : Nonempty (Fin a.card → S) := ⟨enum b⟩
  unfold finitePack finiteUnpack
  rw [dite_eq_left h]
  exact (congrArg sample ((measurableEmbedding_embeddingReal (Fin a.card → S)).leftInverse_invFun
    (enum b))).trans (enum_sample b)

instance : StandardBorelSpace (Cloud S) :=
  RenewalSymmetry.Segment.retract_standard measurable_finitePack measurable_finiteUnpack left_finitePack

end RenewalSymmetry.Palm.Packet
