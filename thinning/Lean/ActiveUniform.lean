module

public import ActiveDomain

@[expose] public section

/-!
# Purification on the eligible coordinates
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

variable {n : ℕ}

abbrev activeComp (l : Fin n → I) (i : Subtype (F.Active l)) := F.comp (l i.val)

lemma active_partner (l : Fin n → I) (i : Subtype (F.Active l)) :
    ∃ j : Subtype (F.Active l), j ≠ i ∧ ¬F.edge (l j.val) (l i.val) := by
  obtain ⟨j,z,b⟩ := i.property
  have v := mt F.symm b
  exact ⟨⟨j,⟨_,z.symm,v⟩⟩,fun e => z (congrArg Subtype.val e),v⟩

lemma active_code (l : Fin n → I) :
    DiffuseCode (F.activeComp l) (pairCode (Subtype (F.Active l)) F.angle) := by
  let M := F.activeComp l
  let J := Subtype (F.Active l)
  intro i
  obtain ⟨j,hj,d⟩ := F.active_partner l i
  filter_upwards [(measurePreserving_eval M j).quasiMeasurePreserving.ae
    (F.support (l j.val))] with x hx
  intro t
  by_cases hit : ∃ v, pairCode J F.angle v = t
  · obtain ⟨v,rfl⟩ := hit
    have b : ¬F.edge (F.label (x j)) (l i.val) := by rw [hx]; exact d
    filter_upwards [(measurePreserving_eval M i).quasiMeasurePreserving.ae
      (F.diffuse (x j) _ b (F.angle (v j,v i)))] with y hy
    intro eq
    have hg : entries F.angle (firstFresh i (x,y)) = entries F.angle v :=
      (measurableEmbedding_embeddingReal _).injective eq
    have k := congrFun hg (j,i)
    simp only [entries,fresh_eq,fresh_neq hj] at k
    exact hy k
  · exact ae_of_all _ fun _ he => hit ⟨_,he⟩

lemma active_cuts (l : Fin n → I) [Nonempty (Subtype (F.Active l))] : Cuts (F.activeComp l) F.G :=
  cuts_of_code (fun g hg i => F.preserves g hg (l i.val)) (pairCode_meas F.measurable)
    (F.active_code l) (pairCode_invariant F.invariant)

structure ActiveUniform (l : Fin n → I) (u : (Fin n → S) → ℝ) : Prop where
  meas : Measurable u
  stable : Invariant F.G u
  unit : ∀ x, 0 ≤ u x ∧ u x ≤ 1
  law : ∀ t, 0 ≤ t → t ≤ 1 → ∀ H : Set (Fin n → S), MeasurableSet H →
    ∀ i, F.Active l i → Blind i H →
    (F.components l).real (({x | u x ≤ t} ∩ chamber n F.sortEntry) ∩ H) =
      t * (F.components l).real (chamber n F.sortEntry ∩ H)

variable {F}

theorem Arcs.active_uniform [MeasurableEq S] (a : F.Arcs) (l : Fin n → I) :
    ∃ u, F.ActiveUniform l u := by
  by_cases h : Nonempty (Subtype (F.Active l))
  case neg =>
    exact ⟨fun _ => 0,measurable_const,fun _ _ _ => rfl,fun _ => ⟨le_rfl,zero_le_one⟩,
      fun _ _ _ _ _ i e _ => (h ⟨⟨i,e⟩⟩).elim⟩
  obtain ⟨v,b⟩ := relative_uniform (F.active_cuts l) (F.base_meas l) (a.base_stable l)
  let p := F.Active l
  refine ⟨v ∘ part p,b.meas.comp (part_meas p),fun g hg _ => b.stable g hg _,
    fun _ => b.unit _,?_⟩
  intro t lo hi H m i e d
  have q := lift_fraction p (fun j => F.comp (l j)) (F.base_meas l) b lo hi m e d
  have r : part p ⁻¹' ({x | v x ≤ t} ∩ F.baseDomain l) ∩ H =ᵐ[F.components l]
      ({x | (v ∘ part p) x ≤ t} ∩ chamber n F.sortEntry) ∩ H := by
    filter_upwards [a.base_ae l] with x h
    exact and_congr (and_congr Iff.rfl h) Iff.rfl
  have s : part p ⁻¹' F.baseDomain l ∩ H =ᵐ[F.components l] chamber n F.sortEntry ∩ H := by
    filter_upwards [a.base_ae l] with x h
    exact and_congr h Iff.rfl
  rw [← measureReal_congr r,← measureReal_congr s]
  exact q

end Family
end Tori
end EquivariantThinning
