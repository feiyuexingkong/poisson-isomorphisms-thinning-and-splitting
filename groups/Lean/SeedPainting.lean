module

public import SeedArray

@[expose] public section

/-!
# Marking a cloud by a field of addresses

The measurable enumeration used in the distributional argument is
unrelated to the equivariant order. The marked cloud depends only on
the assigned value at each position.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {T S M : Type*} [MeasurableSpace T] [MeasurableSpace S] [MeasurableSpace M]

theorem measurable_by_fiber {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]
    [Countable J] {k : T → J} {f : T → M} (mk : Measurable k)
    (h : ∀ j : J, Measurable (f ∘ (Subtype.val : {x | k x = j} → T))) :
    Measurable f := by
  intro A mA
  have e : f ⁻¹' A = ⋃ j, Subtype.val ''
      ((f ∘ (Subtype.val : {x | k x = j} → T)) ⁻¹' A) := by
    ext t
    rw [mem_iUnion]
    constructor
    · exact fun h => ⟨k t,⟨t,rfl⟩,h,rfl⟩
    · rintro ⟨j,u,h,rfl⟩
      exact h
  rw [e]
  exact MeasurableSet.iUnion fun j =>
    (MeasurableEmbedding.subtypeVal (mk (measurableSet_singleton j))).measurableSet_image'
      (h j mA)

variable [StandardBorelSpace S] [StandardBorelSpace M] {n : ℕ}

def give (X : Cloud S) (u : Fin X.card → M) : Cloud (S × M) :=
  sample (fun i => (enum (⟨X,rfl⟩ : Class S X.card) i,u i))

def paint (X : Cloud S) (f : S → M) :=
  give X (f ∘ enum (⟨X,rfl⟩ : Class S X.card))

def tape (X : Cloud S) (u : ℕ → M) := give X (fun i => u i.val)

omit [MeasurableSpace M] [StandardBorelSpace M] in
lemma paint_class (X : Class S n) (f : S → M) :
    paint X.val f = sample (fun i => (enum X i,f (enum X i))) := by
  rcases X with ⟨X,rfl⟩
  rfl

omit [MeasurableSpace M] [StandardBorelSpace M] in
lemma tape_class (X : Class S n) (u : ℕ → M) :
    tape X.val u = sample (fun i : Fin n => (enum X i,u i.val)) := by
  rcases X with ⟨X,rfl⟩
  rfl

omit [MeasurableSpace M] [StandardBorelSpace M] in
lemma mem_paint (X : Cloud S) (f : S → M) (z : S × M) :
    z ∈ (paint X f).pts ↔ z.1 ∈ X.pts ∧ z.2 = f z.1 := by
  let Y : Class S X.card := ⟨X,rfl⟩
  have h : Injective (fun i => (enum Y i,f (enum Y i))) :=
    fun _ _ e => enum_inj Y (congrArg Prod.fst e)
  rw [show X = Y.val from rfl,paint_class,mem_sample h]
  have m := mem_sample (enum_inj Y) (y := z.1)
  rw [enum_sample] at m
  rw [m]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i,rfl⟩,rfl⟩
  · rintro ⟨⟨i,hi⟩,e⟩
    exact ⟨i,Prod.ext hi ((congrArg f hi).trans e.symm)⟩

omit [MeasurableSpace M] [StandardBorelSpace M] in
lemma erase_paint (X : Cloud S) (f : S → M) : Marked.erase (paint X f) = X := by
  ext z
  simp only [Marked.mem_erase,mem_paint]
  constructor
  · rintro ⟨p,⟨hp,_⟩,rfl⟩
    exact hp
  exact fun hz => ⟨(z,f z),⟨hz,rfl⟩,rfl⟩

lemma paint_meas {X : T → Cloud S} {u : T → S → M} (mx : Measurable X)
    (mu : Measurable (uncurry u)) : Measurable (fun t => paint (X t) (u t)) := by
  apply measurable_by_fiber (measurable_card.comp mx)
  intro n
  let Y : {t | (X t).card = n} → Class S n := fun t => ⟨X t,t.property⟩
  have my : Measurable Y :=
    (mx.comp measurable_subtypeVal).subtype_mk
  have eq (t : {t | (X t).card = n}) :
      paint (X t) (u t) = sample (fun i => (enum (Y t) i,u t (enum (Y t) i))) :=
    paint_class (Y t) _
  simp only [comp_def,eq]
  apply measurable_sample.comp
  apply Measurable.of_eval
  intro i
  have mi : Measurable (fun t => enum (Y t) i) :=
    (measurable_pi_apply i).comp (measurable_enum.comp my)
  exact mi.prodMk (mu.comp (measurable_subtypeVal.prodMk mi))

lemma tape_meas : Measurable (uncurry (tape (S := S) (M := M))) := by
  apply measurable_by_fiber (measurable_card.comp measurable_fst)
  intro n
  let Y : {p : Cloud S × (ℕ → M) | p.1.card = n} → Class S n := fun p => ⟨p.val.1,p.property⟩
  have my : Measurable Y := measurable_subtypeVal.fst.subtype_mk
  have eq (p : {p : Cloud S × (ℕ → M) | p.1.card = n}) :
      tape p.val.1 p.val.2 = sample (fun i => (enum (Y p) i,p.val.2 i.val)) :=
    tape_class (Y p) _
  simp only [comp_def,uncurry,eq]
  apply measurable_sample.comp
  exact Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp (measurable_enum.comp my)).prodMk
      ((measurable_pi_apply i.val).comp measurable_subtypeVal.snd)

end Binary
end PoissonGroups
