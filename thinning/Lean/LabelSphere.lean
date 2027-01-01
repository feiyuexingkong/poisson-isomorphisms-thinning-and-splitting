module

public import LabelMass
public import SphereCriteria

@[expose] public section

/-!
# Simultaneous rotations of labelled two-spheres

The full label interval is compact. Only countably many labels carry
positive mass. Comparing labels orients exactly the pairs that cannot
be exchanged by a simultaneous rotation.
-/
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace EquivariantThinning
namespace Label
open TV EquivariantThinning.Ordering

abbrev Tag := Icc (0 : ℝ) 1
abbrev Vec := Sphere.Space 3
abbrev Ball := Sphere.Unit Vec
abbrev World := Tag × Ball

def action := onCopies Tag (Sphere.rotations Vec)

def forward : Set (World × World) := {p | p.1.1 < p.2.1}

lemma forward_admissible : Admissible action forward := by
  refine ⟨measurableSet_lt (measurable_fst.comp measurable_fst)
    (measurable_fst.comp measurable_snd),?_,fun x y h k =>
    lt_asymm (show x.1 < y.1 from h) (show y.1 < x.1 from k)⟩
  rintro _ ⟨g,hg,rfl⟩ x y
  exact Iff.rfl

lemma forward_covers : (covered forward)ᶜ = same Tag Ball := by
  ext p
  change ¬ (p.1.1 < p.2.1 ∨ p.2.1 < p.1.1) ↔ p.1.1 = p.2.1
  rw [not_or,not_lt,not_lt,le_antisymm_iff,and_comm]

lemma sphere_swap (x y : Ball) (e : x ≠ y) :
    ∃ g ∈ Sphere.rotations Vec, g x = y ∧ g y = x :=
  Sphere.rotations_swap (by simp [Vec,Sphere.Space]) x y e

lemma forward_maximal (ν : Measure World) [IsProbabilityMeasure ν] :
    Maximal ν action forward := by
  refine ⟨forward_admissible,fun D h => measureReal_mono ?_⟩
  have no (t : Tag) (x y : Ball) : ((t,x),(t,y)) ∉ D := by
    intro hx
    by_cases e : x = y
    · subst y; exact h.2.2 _ _ hx hx
    obtain ⟨g,hg,a,b⟩ := sphere_swap x y e
    have p := (h.2.1 _ ⟨g,hg,rfl⟩ (t,x) (t,y)).mpr hx
    change ((t,g x),(t,g y)) ∈ D at p
    rw [a,b] at p
    exact h.2.2 _ _ hx p
  rintro ⟨⟨s,x⟩,⟨t,y⟩⟩ a
  by_contra c
  have e : s = t := (show ((s,x),(t,y)) ∈ same Tag Ball from forward_covers ▸ c)
  subst t
  exact Or.elim a (no s x y) (no s y x)

variable {I : Type*} {l : I → Tag} {w : I → ℝ}

def clouds (l : I → Tag) (w : I → ℝ) := law l (Sphere.surface Vec) w

def tags (I : Type*) [Countable I] : I ↪ Tag := by
  let e := Countable.exists_injective_nat I
  refine (⟨e.choose,e.choose_spec⟩ : I ↪ ℕ).trans ⟨fun n =>
    ⟨1 / ((n:ℝ) + 1), by positivity, (div_le_one (by positivity)).mpr (by simp)⟩,?_⟩
  intro m n h
  have z : 1 / ((m:ℝ) + 1) = 1 / ((n:ℝ) + 1) := congrArg Subtype.val h
  simpa using z

lemma probability (l : I → Tag) (hw : Weights w) :
    IsProbabilityMeasure (clouds l w) := law_probability l hw

lemma diffuse [Countable I] (l : I → Tag) (w : I → ℝ) :
    NullSingletonClass (clouds l w) := by
  have h := Sphere.surface_diffuse (E := Vec) (by simp [Vec,Sphere.Space])
  exact law_diffuse _ _

lemma preserving (l : I → Tag) (w : I → ℝ) :
    ∀ g ∈ action, MeasurePreserving g (clouds l w) (clouds l w) :=
  onCopies_preserving l w (Sphere.all_preserving Sphere.rotations_sub)

lemma statistic (l : I → Tag) (hw : Weights w) : PairStatistic (clouds l w) action :=
  copies_statistic l hw (Sphere.statistic (by simp [Vec,Sphere.Space]) Sphere.rotations_sub)

theorem sphere_tau [Countable I] (hl : Function.Injective l) (hw : Weights w) :
    tau (clouds l w) action = energy w := by
  have p := probability l hw
  rw [tau_maximal (forward_maximal (clouds l w)),forward_covers]
  exact same_mass hl hw

theorem sphere_mass [Countable I] (hl : Function.Injective l) (hw : Weights w) :
    massSet (clouds l w) action = subsums w := by
  refine copies_massSet hl hw (fun x y e => ?_)
  obtain ⟨g,h,a,_⟩ := sphere_swap x y e
  exact ⟨g,h,a⟩

end Label
end EquivariantThinning
