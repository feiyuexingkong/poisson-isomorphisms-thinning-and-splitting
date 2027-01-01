module

public import OrderProduct

@[expose] public section

/-!
# The unordered formulation of Proposition 4.1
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

/-- The displayed permutation is relative to the original input labels. -/
def event (D : Set (Cloud S)) (L : Cloud S → Fin n → S) (ρ : P n) :=
  {x : Fin n → S | sample x ∈ D ∧ L (sample x) = perm ρ x}

structure Ordered (ν : Measure S) (G : Set (S ≃ᵐ S)) (n : ℕ) where
  D : Set (Cloud S)
  L : Cloud S → Fin n → S
  U : Cloud S → ℝ
  md : MeasurableSet D
  ml : Measurable L
  mu : Measurable U
  full : ∀ᵐ a ∂(iid ν n).map sample, a ∈ D
  enumerates : ∀ a ∈ D, a.card = n ∧ Function.Injective (L a) ∧ sample (L a) = a
  unit : ∀ a, U a ∈ Icc (0:ℝ) 1
  stable : ∀ g ∈ G, ∀ a, a.move g ∈ D ↔ a ∈ D
  equiv : ∀ g ∈ G, ∀ a ∈ D, L (a.move g) = g ∘ L a
  invariant : ∀ g ∈ G, ∀ a, U (a.move g) = U a
  conditional : ∀ (ρ : P n) (H : Set (Fin n → S)) (B : Set ℝ),
    MeasurableSet H → (∃ i, Blind i H) → MeasurableSet B →
    (iid ν n).real ((event D L ρ ∩ (U ∘ sample) ⁻¹' B) ∩ H) =
      (iid ν n).real H / size n * unitLaw.real B
  law : ∀ {k : ℕ} (h : k < n), ((iid ν n).map sample).map
      (fun a => (take h.le (L a),U a)) = (iid ν k).prod unitLaw

variable [StandardBorelSpace S]

theorem Conditional.unordered (o : Conditional ν G E v) (hn : 0 < n) :
    Nonempty (Ordered ν G n) := by
  obtain ⟨d,_⟩ := nonempty_of_measure_ne_zero (show ν univ ≠ 0 by simp)
  let Y := listMark E v d
  let D := {a | (Y a).2.2 = true}
  let L := fun a => (Y a).1
  let U := fun a => (Y a).2.1
  have my : Measurable Y := mark_meas o d
  have md : MeasurableSet D := measurableSet_eq_fun my.snd.snd measurable_const
  have dec (a) (ha : a ∈ D) : a.card = n ∧ Function.Injective (L a) ∧ sample (L a) = a := by
    by_cases e : a.card = n
    · let x := enum (⟨a,e⟩ : Class S n)
      have q : sample x = a := enum_sample _
      change (listMark E v d a).2.2 = true at ha
      rw [← q,mark_sample o d hn,sort_flag o] at ha
      obtain ⟨ρ,t⟩ := ha
      have z : L a = perm ρ x := by
        rw [← q]
        exact ((mark_event o d hn x ρ).mpr t).2
      rw [z,sample_perm,q]
      exact ⟨e,(o.simple _ _ t).comp ρ.injective,rfl⟩
    · simp [D,Y,listMark,e,blank] at ha
  refine ⟨⟨D,L,U,md,my.fst,my.snd.fst,?_,dec,?_,?_,?_,?_,?_,?_⟩⟩
  · apply (ae_map_iff measurable_sample.aemeasurable md).mpr
    filter_upwards [o.full] with x hx
    change (listMark E v d (sample x)).2.2 = true
    rwa [mark_sample o d hn,sort_flag o]
  · intro a
    by_cases e : a.card = n
    · let x := enum (⟨a,e⟩ : Class S n)
      change (listMark E v d a).2.1 ∈ _
      rw [listMark,dite_eq_left e]
      change (sortMark E v d x).2.1 ∈ _
      by_cases h : ∃ ρ, x ∈ E ρ
      · obtain ⟨ρ,h⟩ := h
        rw [sortMark,patch_on o.unique _ _ h]
        exact o.unit x
      · simp [sort_off d _ h,blank]
    · simp [U,Y,listMark,e,blank]
  · intro g hg a
    change (listMark E v d (a.move g)).2.2 = true ↔ _
    rw [(mark_move o d hn g hg a).1]
    rfl
  · exact fun g hg a ha => (mark_move o d hn g hg a).2 ha
  · exact fun g hg a => congrArg Prod.fst (mark_move o d hn g hg a).1
  · intro ρ H B mh bh mb
    have q : event D L ρ ∩ (U ∘ sample) ⁻¹' B = E ρ ∩ v ⁻¹' B := by
      ext x
      have h : x ∈ event D L ρ ↔ x ∈ E ρ := mark_event o d hn x ρ
      simp only [mem_inter_iff,mem_preimage,h,Function.comp_apply]
      refine and_congr_right fun t => ?_
      change (listMark E v d (sample x)).2.1 ∈ B ↔ _
      rw [mark_sample o d hn,sortMark,patch_on o.unique _ _ t]
      rfl
    rw [q,cell_real o ρ mh bh mb]
  · intro k h
    let i : Fin n := ⟨k,h⟩
    change Measure.map (selected i ∘ Y) _ = _
    rw [Measure.map_map ((selected_meas i).comp my) measurable_sample,Function.comp_assoc,
      show Y ∘ sample (n := n) = sortMark E v d from funext (mark_sample o d hn)]
    exact mark_product o d i

/-- Proposition 4.1 on unordered configurations, including all Borel tests
against every deletion and the joint law of every shorter ordered prefix. -/
theorem order_on_cloud [NullSingletonClass ν] (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (hd : PairStatistic ν G) (hn : 3 ≤ n) : Nonempty (Ordered ν G n) := by
  obtain ⟨_,_,o⟩ := conditional_order hG hd hn
  exact o.unordered (by omega)

end Ordering
end EquivariantThinning
