module

public import MovingWindow

@[expose] public section

/-!
# Borel selection of unique points and finite tuples

Only uniqueness on the graph is needed for the single-valued
selection. The tuple quantifier samples actual points of a configuration
and imposes no choice of an ordering.
-/
open MeasureTheory MeasurableSpace Set Function Filter Bornology Metric
noncomputable section
namespace UniversalPoisson


theorem decode_on {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [MeasurableSpace.CountablySeparated Y] [Nonempty X]
    {F : X → Y} (m : Measurable F) {S : Set X} (ms : MeasurableSet S)
    (h : InjOn F S) :
    ∃ d : Y → X, Measurable d ∧ ∀ x ∈ S, d (F x) = x := by
  cases S.eq_empty_or_nonempty with
  | inl he =>
    exact ⟨fun _ => Classical.ofNonempty,measurable_const,by simp [he]⟩
  | inr he =>
    have : Nonempty S := he.to_subtype
    let : StandardBorelSpace S := ms.standardBorel
    have e : MeasurableEmbedding (fun z : S => F z) :=
      (m.comp measurable_subtypeVal).measurableEmbedding
        (fun a b eq => Subtype.ext (h a.property b.property eq))
    exact ⟨fun y => (e.invFun y).val,measurable_subtypeVal.comp e.measurable_invFun,
      fun x hx => congrArg Subtype.val (e.leftInverse_invFun ⟨x,hx⟩)⟩

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]

theorem unique_graph {R : X → Y → Prop}
    (m : MeasurableSet {p : X × Y | R p.1 p.2})
    (u : ∀ x y z, R x y → R x z → y = z) :
    MeasurableSet {x | ∃ y, R x y} := by
  let S := {p : X × Y | R p.1 p.2}
  let : StandardBorelSpace S := m.standardBorel
  have e : MeasurableEmbedding (fun p : S => p.val.1) := by
    apply measurable_subtypeVal.fst.measurableEmbedding
    exact fun a b he => Subtype.ext (Prod.ext he
      (u a.val.1 _ _ a.property (by change a.val.1 = b.val.1 at he; rw [he]; exact b.property)))
  have eq : {x | ∃ y, R x y} = range (fun p : S => p.val.1) := by
    ext x
    exact ⟨by rintro ⟨y,h⟩; exact ⟨⟨(x,y),h⟩,rfl⟩,by
      rintro ⟨p,rfl⟩
      exact ⟨_,p.property⟩⟩
  rw [eq]
  exact e.measurableSet_range

theorem pick_unique [Nonempty Y] {R : X → Y → Prop}
    (m : MeasurableSet {p : X × Y | R p.1 p.2})
    (u : ∀ x y z, R x y → R x z → y = z) :
    ∃ f : X → Y, Measurable f ∧ ∀ x y, R x y → f x = y := by
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨fun _ => Classical.ofNonempty,measurable_const,fun x => isEmptyElim x⟩
  | inr he =>
    have h : InjOn Prod.fst {p : X × Y | R p.1 p.2} := by
      rintro ⟨x,y⟩ hy ⟨x',z⟩ hz he
      change x = x' at he
      subst x'
      exact Prod.ext rfl (u _ _ _ hy hz)
    obtain ⟨g,mg,hg⟩ := decode_on measurable_fst m h
    exact ⟨_,mg.snd,fun x y hy => congrArg Prod.snd (hg (x,y) hy)⟩

end

section

variable {T E : Type*} [MeasurableSpace T] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]
    [Nonempty E]

open Config
theorem Config.variable_count {f : T → Config E} (mf : Measurable f)
    {A : T → Set E} (ma : MeasurableSet {p : T × E | p.2 ∈ A p.1})
    (ba : ∀ t, IsBounded (A t)) : Measurable (fun t => count (A t) (f t)) := by
  let o := Classical.ofNonempty (α := E)
  let V (n : ℕ) := closedBall o (n:ℝ)
  apply measurable_of_Ioi
  intro k
  have eq : (fun t => count (A t) (f t)) ⁻¹' Ioi k =
      ⋃ n, (fun t => count (V n) (cut (A t) (f t))) ⁻¹' Ioi k := by
    ext t
    simp only [mem_preimage,mem_Ioi,mem_iUnion]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := sub_ball o (ba t)
      have he : (cut (A t) (f t)).pts ∩ V n = (f t).pts ∩ A t :=
        inter_eq_self_of_subset_left (inter_subset_right.trans hn)
      exact ⟨n,by unfold count; rw [he]; exact h⟩
    · rintro ⟨n,hn⟩
      exact lt_of_lt_of_le hn (ncard_le_ncard inter_subset_left ((f t).locallyFinite _ (ba t)))
  rw [eq]
  exact MeasurableSet.iUnion fun n =>
    ((Config.measurable_count (A := V n) measurableSet_closedBall isBounded_closedBall).comp
      (variable_cut mf ma)) measurableSet_Ioi


end

namespace Config
universe u
variable {X E : Type u} [MeasurableSpace X] [MetricSpace E] [MeasurableSpace E]
    [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E]

theorem mem_graph : MeasurableSet {p : Config E × E | p.2 ∈ p.1.pts} := by
  have h := point_exists (P := fun p : (Config E × E) × E => p.2 = p.1.2)
    measurable_fst (measurableSet_eq_fun measurable_snd measurable_fst.snd)
  simpa only [mem_ofPred_eq,exists_eq_right] using h

theorem tuple_exists {f : X → Config E} (mf : Measurable f)
    {k : ℕ} {P : X × (Fin k → E) → Prop} (mp : MeasurableSet {z | P z}) :
    MeasurableSet {x | ∃ p : Fin k → E, (∀ i, p i ∈ (f x).pts) ∧ P (x,p)} := by
  induction k generalizing X with
  | zero =>
    let p : Fin 0 → E := Fin.elim0
    have e : {x | ∃ q : Fin 0 → E, (∀ i, q i ∈ (f x).pts) ∧ P (x,q)} =
        (fun x => (x,p)) ⁻¹' {z | P z} := by
      ext x
      refine ⟨?_,fun h => ⟨p,fun i => Fin.elim0 i,h⟩⟩
      rintro ⟨q,_,hq⟩
      rwa [show q = p from Subsingleton.elim _ _] at hq
    rw [e]
    exact mp.preimage (measurable_id.prodMk measurable_const)
  | succ k ih =>
    let Q := fun z : (X × E) × (Fin k → E) => P (z.1.1,Fin.cons z.1.2 z.2)
    have mc : Measurable (fun z : (X × E) × (Fin k → E) => (Fin.cons z.1.2 z.2 : Fin (k+1) → E)) := by
      apply measurable_pi_iff.mpr
      intro i
      cases i using Fin.cases with
      | zero => exact measurable_fst.snd
      | succ j => exact (measurable_pi_apply j).comp measurable_snd
    have mq : MeasurableSet {z | Q z} := mp.preimage (measurable_fst.fst.prodMk mc)
    have mm := ih (f := fun p : X × E => f p.1) (mf.comp measurable_fst) mq
    have e : {x | ∃ p : Fin (k+1) → E, (∀ i, p i ∈ (f x).pts) ∧ P (x,p)} =
        {x | ∃ z ∈ (f x).pts, ∃ q : Fin k → E, (∀ i, q i ∈ (f x).pts) ∧ Q ((x,z),q)} := by
      ext x
      constructor
      · rintro ⟨p,hp,h⟩
        exact ⟨p 0,hp 0,Fin.tail p,fun i => hp i.succ,by simpa [Q] using h⟩
      · rintro ⟨z,hz,q,hq,h⟩
        refine ⟨Fin.cons z q,?_,h⟩
        intro i
        cases i using Fin.cases with
        | zero => exact hz
        | succ j => exact hq j
    rw [e]
    exact point_exists (P := fun p => ∃ q : Fin k → E, (∀ i, q i ∈ (f p.1).pts) ∧
      Q (p,q)) mf mm

end Config
end UniversalPoisson
