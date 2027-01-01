module

public import DescriptiveComplexity.Problems.Partition
public import PartitionReduction

@[expose] public section

/-!
# Binary weights and the fixed-mass star decision problem

The upstream result is Senellart's Cook–Levin chain in descriptive
complexity (existential second-order logic and ordered FO reductions).
Zero rows represent unused labels. The empty list of live rows decodes to
the balanced two-label instance. Every nonempty family of positive binary
weights is decoded directly with no auxiliary advice or certificate.
-/

open DescriptiveComplexity FirstOrder
open scoped Classical
noncomputable section

namespace EquivariantThinning.Tori.BinaryStar

variable {A : Type} [Language.binWeights.Structure A]

abbrev Live (A : Type) [Language.binWeights.Structure A] :=
  {i : A // BWItem i ∧ 0 < BWWeight i}

def w (i : Live A) := BWWeight i.val

theorem pos (i : Live A) : 0 < w i := i.property.2

open scoped StarData

def agrees {K : Type} [Fintype K] [Nonempty K] (u : K → ℕ) (hu : ∀ i, 0 < u i) : Prop :=
  let D := (IntegerStar.reduction u hu).data
  Universal D.model.law D.model.G

def accepts (A : Type) [Language.binWeights.Structure A] [Finite A] : Prop :=
  letI := Fintype.ofFinite (Live A)
  if h : Nonempty (Live A) then
    letI := h
    agrees (w (A := A)) pos
  else agrees (fun _ : Bool => 1) (fun _ => by decide)

lemma blank_yes : agrees (fun _ : Bool => 1) (fun _ => by decide) := by
  apply (IntegerStar.partition_reduction _ _).mpr
  refine ⟨{false}, ?_⟩
  trans ∑ i ∈ ({true} : Finset Bool), (1 : ℕ)
  · simp
  · apply Finset.sum_congr _ (by intros; rfl)
    ext i
    cases i <;> simp

section Fin

variable [Finite A]

lemma live_sum [Fintype (Live A)] (S : A → Prop) (hS : ∀ i, S i → BWItem i) :
    (∑ᶠ i ∈ {i | S i}, BWWeight i) =
      ∑ i : Live A with S i.1, w i := by
  rw [finsum_mem_eq_sum _ (Set.toFinite _)]
  symm
  apply Finset.sum_bij (fun i _ => i.1)
  · intro i hi
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support]
    exact ⟨(Finset.mem_filter.mp hi).2, i.2.2.ne'⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro i hi
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support] at hi
    exact ⟨⟨i, hS i hi.1, Nat.pos_of_ne_zero hi.2⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hi.1⟩, rfl⟩
  · exact fun _ _ => rfl

lemma accept_iff [Fintype (Live A)] :
    accepts A ↔ IntegerStar.Partitionable (w (A := A)) := by
  unfold accepts
  split
  · rename_i h
    have z : Fintype.ofFinite (Live A) = ‹Fintype (Live A)› := Subsingleton.elim _ _
    rw [z]
    exact IntegerStar.partition_reduction _ _
  · rename_i h
    have : IsEmpty (Live A) := not_nonempty_iff.mp h
    refine ⟨fun _ => ⟨∅, ?_⟩, fun _ => blank_yes⟩
    simp [Finset.univ_eq_empty]

lemma sound (h : accepts A) :
    ∃ S : A → Prop, (∀ i, S i → BWItem i) ∧
      (∑ᶠ i ∈ {i | S i}, BWWeight i) = ∑ᶠ i ∈ {i | BWItem i ∧ ¬S i}, BWWeight i := by
  let := Fintype.ofFinite (Live A)
  obtain ⟨U,hU⟩ := accept_iff.mp h
  let S (i : A) := ∃ j ∈ U, (j : Live A).val = i
  have g : ∀ i, S i → BWItem i := by rintro _ ⟨j,_,rfl⟩; exact j.2.1
  have e : (Finset.univ.filter fun i : Live A => S i.1) = U := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Subtype.val_inj]
    simp
  refine ⟨S, g, ?_⟩
  rw [live_sum S g,live_sum _ (fun _ h => h.1)]
  refine Eq.trans (Finset.sum_congr ?_ (by intros; rfl)) (hU.trans ?_)
  · ext i
    rw [← e]
    simp
  refine Finset.sum_congr ?_ (by intros; rfl)
  ext i
  rw [← e]
  simp [i.2.1]


lemma complete
    (h : ∃ S : A → Prop, (∀ i, S i → BWItem i) ∧
      (∑ᶠ i ∈ {i | S i}, BWWeight i) = ∑ᶠ i ∈ {i | BWItem i ∧ ¬S i}, BWWeight i) :
    accepts A := by
  let := Fintype.ofFinite (Live A)
  obtain ⟨S,g,e⟩ := h
  rw [live_sum S g,live_sum _ (fun _ h => h.1)] at e
  refine accept_iff.mpr ⟨_,e.trans ?_⟩
  refine Finset.sum_congr ?_ (by intros; rfl)
  ext i
  simp [i.2.1]

end Fin

def fixedYes (A : Type) [Language.binWeights.Structure A] :=
  ∃ h : Finite A, IsLinOrd (BWLe (A := A)) ∧ @accepts A _ h

lemma fixed_iff : fixedYes A ↔ HasEqualSplit A := by
  constructor
  · rintro ⟨h, g, p⟩
    exact ⟨h,g,sound p⟩
  · rintro ⟨h, g, p⟩
    exact ⟨h,g,complete p⟩

def fixed : DecisionProblem Language.binWeights where
  Holds A _ := fixedYes A
  iso_invariant e := fixed_iff.trans ((hasEqualSplit_iso e).trans fixed_iff.symm)

theorem fixed_NP_complete : NP.Complete fixed := by
  have h : fixed = DescriptiveComplexity.Partition := DecisionProblem.ext fun _ _ => fixed_iff
  rw [h]
  exact partition_NP_complete

end EquivariantThinning.Tori.BinaryStar
