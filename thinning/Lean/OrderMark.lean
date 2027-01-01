module

public import OrderRows
public import CloudStandard

@[expose] public section

/-!
# The ordered list, uniform mark and domain flag on the configuration space
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Ordering
open Cube

variable {S : Type*} [MeasurableSpace S] {n : ℕ}
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)}
variable {E : P n → Set (Fin n → S)} {v : (Fin n → S) → ℝ}

abbrev Mark (S : Type*) (n : ℕ) := (Fin n → S) × ℝ × Bool

def tagged (v : (Fin n → S) → ℝ) (ρ : P n) (x : Fin n → S) : Mark S n :=
  (perm ρ x,v x,true)

def blank (d : S) (n : ℕ) : Mark S n := (fun _ => d,0,false)

def sortMark (E : P n → Set (Fin n → S)) (v : (Fin n → S) → ℝ) (d : S) :=
  patch E (tagged v) (blank d n)

variable (o : Conditional ν G E v) (d : S)
include o
omit [IsProbabilityMeasure ν] in
lemma sort_label (κ : P n) (x : Fin n → S) :
    sortMark E v d (perm κ x) = sortMark E v d x := by
  by_cases h : ∃ ρ, perm κ x ∈ E ρ
  · obtain ⟨ρ,h⟩ := h
    have hh := (o.relabel κ ρ x).mp h
    rw [sortMark,patch_on o.unique _ _ h,patch_on o.unique _ _ hh]
    simp only [tagged,perm_perm,o.vlabel]
  · have q : ¬ ∃ ρ, x ∈ E ρ := by
      rintro ⟨ρ,hρ⟩
      refine h ⟨κ⁻¹ * ρ,(o.relabel κ _ x).mpr ?_⟩
      rwa [mul_inv_cancel_left]
    rw [sortMark,patch_off _ _ h,patch_off _ _ q]

omit [IsProbabilityMeasure ν] in
lemma sort_meas : Measurable (sortMark E v d) :=
  patch_meas o.unique o.meas
    (fun ρ => (meas_perm ρ).prodMk (o.vmeas.prodMk measurable_const)) _

omit [IsProbabilityMeasure ν] in
lemma sort_flag (x : Fin n → S) : (sortMark E v d x).2.2 = true ↔ ∃ ρ, x ∈ E ρ := by
  by_cases h : ∃ ρ, x ∈ E ρ
  · obtain ⟨ρ,hρ⟩ := h
    rw [sortMark,patch_on o.unique _ _ hρ]
    exact iff_of_true rfl ⟨ρ,hρ⟩
  · simp [sortMark,patch_off _ _ h,blank,h]

omit o [MeasurableSpace S] in
lemma sort_off (x : Fin n → S) (h : ¬ ∃ ρ, x ∈ E ρ) :
    sortMark E v d x = blank d n := patch_off _ _ h

variable [StandardBorelSpace S]

def listMark (E : P n → Set (Fin n → S)) (v : (Fin n → S) → ℝ)
    (d : S) (a : Cloud S) : Mark S n :=
  if h : a.card = n then sortMark E v d (enum (⟨a,h⟩ : Class S n))
  else blank d n

omit [IsProbabilityMeasure ν] in
lemma mark_meas : Measurable (listMark E v d) := by
  apply measurable_on_classes
  intro k
  by_cases h : k = n
  · subst k
    have e : listMark E v d ∘ (Subtype.val : Class S n → Cloud S) = sortMark E v d ∘ enum := by
      funext a
      simp only [Function.comp_apply,listMark,dite_eq_left a.property]
    rw [e]
    exact (sort_meas o d).comp measurable_enum
  · have e : listMark E v d ∘ (Subtype.val : Class S k → Cloud S) = fun _ => blank d n := by
      funext a
      rw [Function.comp_apply,listMark,dite_eq_right (fun t => h (a.property.symm.trans t) : a.val.card ≠ n)]
    rw [e]
    exact measurable_const

omit [IsProbabilityMeasure ν] in
lemma mark_sample (hn : 0 < n) (x : Fin n → S) :
    listMark E v d (sample x) = sortMark E v d x := by
  by_cases h : Function.Injective x
  · let a : Class S n := ⟨sample x,card_sample h⟩
    obtain ⟨κ,e⟩ := perm_of_sample_eq h (enum_inj a) (enum_sample a).symm
    rw [listMark,dite_eq_left (card_sample h)]
    change sortMark E v d (enum a) = _
    rw [e,sort_label o]
  · have q : (sample x).card ≠ n := by simp [sample,h,hn.ne]
    rw [listMark,dite_eq_right q,sort_off d x (by rintro ⟨ρ,hρ⟩; exact h (o.simple _ _ hρ))]

omit [IsProbabilityMeasure ν] in
lemma mark_event (hn : 0 < n) (x : Fin n → S) (ρ : P n) :
    (listMark E v d (sample x)).2.2 = true ∧
      (listMark E v d (sample x)).1 = perm ρ x ↔ x ∈ E ρ := by
  rw [mark_sample o d hn,sort_flag o]
  constructor
  · rintro ⟨⟨κ,h⟩,e⟩
    rw [sortMark,patch_on o.unique _ _ h] at e
    have eq : κ = ρ := Equiv.ext fun j => o.simple _ _ h (congrFun e j)
    rwa [← eq]
  · intro h
    rw [sortMark,patch_on o.unique _ _ h]
    exact ⟨⟨ρ,h⟩,rfl⟩

omit [IsProbabilityMeasure ν] in
lemma mark_move (hn : 0 < n) (g) (hg : g ∈ G) (a : Cloud S) :
    (listMark E v d (a.move g)).2 = (listMark E v d a).2 ∧
    ((listMark E v d a).2.2 = true →
      (listMark E v d (a.move g)).1 = g ∘ (listMark E v d a).1) := by
  by_cases h : a.card = n
  · let x := enum (⟨a,h⟩ : Class S n)
    have q : sample x = a := enum_sample _
    rw [← q,← move_sample,mark_sample o d hn,mark_sample o d hn]
    by_cases k : ∃ ρ, x ∈ E ρ
    · obtain ⟨ρ,k⟩ := k
      have kg : g ∘ x ∈ E ρ := (o.stable _ g hg _).mpr k
      rw [sortMark,patch_on o.unique _ _ kg,patch_on o.unique _ _ k]
      exact ⟨Prod.ext (o.vstable g hg x) rfl, fun _ => rfl⟩
    · have qg : ¬ ∃ ρ, g ∘ x ∈ E ρ :=
        fun ⟨ρ,t⟩ => k ⟨ρ,(o.stable ρ g hg x).mp t⟩
      simp only [sort_off d x k,sort_off d _ qg,blank,Bool.false_eq_true,IsEmpty.forall_iff,
        and_self]
  · simp [listMark,h,blank]

end Ordering
end EquivariantThinning
