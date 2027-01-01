module

public import ConfigStandard

@[expose] public section

/-!
# Joint measurability of data-dependent restrictions

The quantifier over all points of a locally finite configuration is
measurable for arbitrary Borel relations, even when the configuration
and the relation are evaluated at the same parameter.
-/
open MeasureTheory Set Metric Bornology Function MeasurableSpace
noncomputable section
namespace UniversalPoisson.Config
open IIDCloud

variable {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] [StandardBorelSpace E]
  {P : T × E → Prop}

theorem cloud_exists {f : T → Cloud E} (mf : Measurable f)
    (mp : MeasurableSet {z | P z}) :
    MeasurableSet {t | ∃ x ∈ (f t).pts, P (t,x)} := by
  let V (n : ℕ) := {t | (f t).card = n}
  have mv (n : ℕ) : MeasurableSet (V n) :=
    measurableSet_eq_fun (IIDCloud.measurable_card.comp mf) measurable_const
  let g (n : ℕ) (t : V n) : IIDCloud.Class E n := ⟨f t,t.property⟩
  have mg (n : ℕ) : Measurable (g n) :=
    (mf.comp measurable_subtypeVal).subtype_mk
  let U (n : ℕ) := {t : V n | ∃ x ∈ (f t).pts, P (t.val,x)}
  have mu (n : ℕ) : MeasurableSet (U n) := by
    have h : U n = ⋃ i : Fin n, {t : V n | P (t.val,IIDCloud.enum (g n t) i)} := by
      ext t
      rw [mem_iUnion]
      have eq : f t = sample (IIDCloud.enum (g n t)) := (enum_sample (g n t)).symm
      change (∃ x ∈ (f t).pts, P (t.val,x)) ↔ ∃ i, P (t.val,IIDCloud.enum (g n t) i)
      conv_lhs => rw [eq]
      simp only [mem_sample (enum_inj (g n t))]
      exact ⟨by rintro ⟨x,⟨i,rfl⟩,hx⟩; exact ⟨i,hx⟩,
        by rintro ⟨i,hi⟩; exact ⟨_,⟨i,rfl⟩,hi⟩⟩
    rw [h]
    exact MeasurableSet.iUnion fun i => mp.preimage (measurable_subtypeVal.prodMk
      ((measurable_pi_apply i).comp (measurable_enum.comp (mg n))))
  have he : {t | ∃ x ∈ (f t).pts, P (t,x)} = ⋃ n, Subtype.val '' U n := by
    ext t
    rw [mem_iUnion]
    exact ⟨fun h => ⟨(f t).card,⟨t,rfl⟩,h,rfl⟩,by rintro ⟨n,z,hz,rfl⟩; exact hz⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (MeasurableEmbedding.subtypeVal (mv n)).measurableSet_image' (mu n)

variable [MetricSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

theorem point_exists {f : T → Config E} (mf : Measurable f)
    (mp : MeasurableSet {z | P z}) :
    MeasurableSet {t | ∃ x ∈ (f t).pts, P (t,x)} := by
  cases isEmpty_or_nonempty E with
  | inl he => simp
  | inr he =>
    let o := Classical.choice he
    let g (n : ℕ) (t : T) := separate o (f t) n
    have mg (n : ℕ) : Measurable (g n) :=
      (measurable_pi_apply n).comp ((measurable_separate o).comp mf)
    have h : {t | ∃ x ∈ (f t).pts, P (t,x)} =
        ⋃ n, {t | ∃ x ∈ (g n t).pts, P (t,x)} := by
      ext t
      simp only [mem_ofPred_eq,mem_iUnion,g,separate,mem_cloud]
      exact ⟨by rintro ⟨x,hx,hp⟩; exact ⟨_,x,⟨hx,rfl⟩,hp⟩,
        by rintro ⟨n,x,⟨hx,_⟩,hp⟩; exact ⟨x,hx,hp⟩⟩
    rw [h]
    exact MeasurableSet.iUnion fun n => cloud_exists (mg n) mp

theorem variable_cut {f : T → Config E} (mf : Measurable f)
    {A : T → Set E} (ma : MeasurableSet {p : T × E | p.2 ∈ A p.1}) :
    Measurable (fun t => cut (A t) (f t)) := by
  apply measurable_generateFrom (s := generators E)
  rintro _ ⟨B,hb,_,rfl⟩
  have h : (fun t => cut (A t) (f t)) ⁻¹' miss B =
      {t | ∃ x ∈ (f t).pts, x ∈ A t ∧ x ∈ B}ᶜ := by
    ext t
    simp [in_miss,cut,eq_empty_iff_forall_notMem,and_imp]
  rw [h]
  exact (point_exists (P := fun p => p.2 ∈ A p.1 ∧ p.2 ∈ B) mf
    (ma.inter (hb.preimage measurable_snd))).compl

end UniversalPoisson.Config
