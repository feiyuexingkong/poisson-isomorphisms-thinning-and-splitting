module

public import RigidOrder
public import PointQuantifiers

@[expose] public section

/-!
# Measurable isometries carrying canonical representatives to ordered tuples
-/

open Metric Set Function TopologicalSpace
noncomputable section
namespace Homogeneous

variable {M : Type*} [MetricSpace M] {ι : Type*}

open UniversalPoisson MeasurableSpace

variable [MeasurableSpace M] [BorelSpace M] [ProperSpace M] {n : ℕ}

def aug (x : Fin n → M) (z : M) : Option (Fin n) → M := fun i => i.elim z x

omit [MetricSpace M] [BorelSpace M] [ProperSpace M] in
lemma measurable_aug {X : Type*} [MeasurableSpace X] {x : X → Fin n → M}
    {z : X → M} (hx : Measurable x) (hz : Measurable z) :
    Measurable (fun p => aug (x p) (z p)) := by
  apply Measurable.of_eval
  rintro (_|i)
  · exact hz
  · exact (measurable_pi_apply i).comp hx

lemma meas_by_graph {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty M] (f : X → M) (h : MeasurableSet {p : X × M | f p.1 = p.2}) :
    Measurable f := by
  obtain ⟨k,mk,hk⟩ := pick_unique (R:=fun x z => f x = z) h
    (fun x _ _ ha hb => ha.symm.trans hb)
  exact (show k = f from funext fun x => hk x _ rfl) ▸ mk

lemma OrderedDomain.eval_meas (U : OrderedDomain M n)
    (c : (Fin n → M) → Fin n → M) (mc : Measurable c)
    (F : (Fin n → M) → (M ≃ᵢ M)) (h : ∀ x ∈ U.A, ∀ i, F x (c x i) = x i)
    (off : ∀ x, x ∉ U.A → ∀ z, F x z = z) (o : M) :
    Measurable (fun p : (Fin n → M) × M => F p.1 p.2) ∧
    Measurable (fun p : (Fin n → M) × M => (F p.1).symm p.2) := by
  have : Nonempty M := ⟨o⟩
  have he (x : Fin n → M) (z w : M) : F x z = w ↔
      (x ∈ U.A ∧ Congruent (aug (c x) z) (aug x w)) ∨ (x ∉ U.A ∧ z = w) := by
    by_cases hx : x ∈ U.A
    · simp only [hx,true_and,not_true_eq_false,false_and,or_false]
      constructor
      · rintro rfl
        refine ⟨F x,?_⟩
        rintro (_|i)
        · exact rfl
        exact h x hx i
      rintro ⟨g,hg⟩
      have e := U.fixed x hx ((F x).symm.trans g) (fun i => by
        change g ((F x).symm (x i)) = x i
        rw [← h x hx i,(F x).symm_apply_apply,h x hx i]
        exact hg (some i)) (F x z)
      rw [IsometryEquiv.trans_apply,(F x).symm_apply_apply] at e
      exact e.symm.trans (hg none)
    simp [hx,off x hx]

  have m : MeasurableSet {p : ((Fin n → M) × M) × M | F p.1.1 p.1.2 = p.2} := by
    simp only [he]
    exact ((U.opened.measurableSet.preimage measurable_fst.fst).inter
      ((congruent_meas o).preimage
        ((measurable_aug (mc.comp measurable_fst.fst) measurable_fst.snd).prodMk
          (measurable_aug measurable_fst.fst measurable_snd)))).union
      ((U.opened.measurableSet.compl.preimage measurable_fst.fst).inter
        (measurableSet_eq_fun measurable_fst.snd measurable_snd))
  have mf := meas_by_graph (fun p : (Fin n → M) × M => F p.1 p.2) m
  refine ⟨mf,meas_by_graph _ ?_⟩
  simp only [IsometryEquiv.symm_apply_eq]
  exact measurableSet_eq_fun measurable_fst.snd
    (mf.comp (measurable_fst.fst.prodMk measurable_snd))

/-- Return a normalized representative for each orbit, then carry it
to the given ordered tuple. Only the forward and inverse evaluations
of this isometry need a measurable structure. -/
theorem OrderedDomain.transport (U : OrderedDomain M n)
    (o : M) (trans : ∀ z, ∃ g : M ≃ᵢ M, g o = z) (i : Fin n) :
    ∃ F : (Fin n → M) → (M ≃ᵢ M),
      Measurable (fun p : (Fin n → M) × M => F p.1 p.2) ∧
      Measurable (fun p : (Fin n → M) × M => (F p.1).symm p.2) ∧
      (∀ x ∈ U.A, F x o = x i) ∧
      ∀ x ∈ U.A, ∀ (g : M ≃ᵢ M) z, F (g ∘ x) z = g (F x z) := by
  classical
  have : Nonempty M := ⟨o⟩
  have hn (x : Fin n → M) : (cluster o i x).Nonempty := by
    obtain ⟨g,hg⟩ := trans (x i)
    exact ⟨g.symm ∘ x,g.symm_apply_eq.mpr hg.symm,g.symm,fun _ => rfl⟩
  obtain ⟨c,mc,hc,eq⟩ := select_cluster (cluster o i) (cluster_closed o i) hn
    (cluster_hits o i)
  have ex (x) : ∃ g : M ≃ᵢ M, ∀ j, g (x j) = c x j := (hc x).2
  choose f hf using ex
  let F : (Fin n → M) → (M ≃ᵢ M) := fun x =>
    if x ∈ U.A then (f x).symm else IsometryEquiv.refl M
  have good (x) (hx : x ∈ U.A) (j) : F x (c x j) = x j := by
    simp [F,hx,← hf]
  have bad (x) (hx : x ∉ U.A) (z) : F x z = z := by rw [show F x = _ from ite_eq_right hx]; rfl
  have m := U.eval_meas c mc F good bad o
  refine ⟨F,m.1,m.2,?_,?_⟩
  · intro x hx
    simpa only [(hc x).1] using good x hx i
  intro x hx g z
  have ec : c (g ∘ x) = c x := by
    apply eq
    ext y
    constructor
    · rintro ⟨hi,k,hk⟩
      exact ⟨hi,g.trans k,hk⟩
    rintro ⟨hi,k,hk⟩
    exact ⟨hi,g.symm.trans k,fun j => by
      simp only [IsometryEquiv.trans_apply,comp_apply,g.symm_apply_apply,hk]⟩
  have H := U.fixed x hx (((F x).symm.trans (F (g ∘ x))).trans g.symm) (fun j => by
    have e := good (g ∘ x) (U.action x hx g) j
    rw [ec] at e
    simp only [IsometryEquiv.trans_apply,(F x).symm_apply_eq.mpr (good x hx j).symm,e,
      comp_apply,g.symm_apply_apply]) (F x z)
  simp only [IsometryEquiv.trans_apply,(F x).symm_apply_apply] at H
  exact g.symm_apply_eq.mp H

end Homogeneous
