module

public import StarInterpret
import all DescriptiveComplexity.Numbers.BinRel
import all DescriptiveComplexity.Problems.Partition.Hardness
import all DescriptiveComplexity.Problems.NaeSat

@[expose] public section
noncomputable section

open DescriptiveComplexity FirstOrder Language Structure
namespace EquivariantThinning.Tori.BinaryStar
namespace Code

variable {A B : Type} [Language.binWeights.Structure A] [Language.binWeights.Structure B]

theorem transport (e : A ≃[Language.binWeights] B) (S : A → Prop) :
    tests S → tests (S ∘ e.toEquiv.symm) := by
  have le (a b : A) : BWLe a b ↔ BWLe (e a) (e b) := relMap_equiv₂ e bwLe a b
  have pos (a : A) : BWPosn a ↔ BWPosn (e a) := relMap_equiv₁ e bwPosn a
  have bit (a b : A) : BWBit a b ↔ BWBit (e a) (e b) := relMap_equiv₂ e bwBit a b
  have item (a : A) : BWItem a ↔ BWItem (e a) := relMap_equiv₁ e bwItem a
  have tag (a : A) : BWTgt a ↔ BWTgt (e a) := relMap_equiv₁ e bwTgt a
  have no : (∀ i : A, ¬BWTgt i) ↔ ∀ j : B, ¬BWTgt j := by
    rw [e.toEquiv.surjective.forall]
    exact forall_congr' fun i => not_congr (tag i)
  have eq (k : Bucket) : amount S k = amount (S ∘ e.toEquiv.symm) k := by
    have step (i : A) : side S k i ↔ side (S ∘ e.toEquiv.symm) k (e i) := by
      have p : (S ∘ e.toEquiv.symm) (e i) = S i := congrArg S (e.toEquiv.symm_apply_apply i)
      cases k <;> simp only [side,p,← item,← tag]
    refine finsum_mem_eq_of_bijOn e.toEquiv ?_ (fun i _ => binNum_equiv e.toEquiv le pos (bit i))
    refine ⟨fun i x => (step i).mp x, e.toEquiv.injective.injOn,fun j y => ?_⟩
    refine ⟨e.toEquiv.symm j, (step _).mpr ?_, e.toEquiv.apply_symm_apply j⟩
    change side (S ∘ e.toEquiv.symm) k (e.toEquiv (e.toEquiv.symm j))
    rwa [e.toEquiv.apply_symm_apply]
  simp only [tests,eq,no,imp_self]

def query (A : Type) [Language.binWeights.Structure A] : Prop :=
  Finite A ∧ IsLinOrd (BWLe (A := A)) ∧ ∃ S : A → Prop, tests S

theorem query_map (e : A ≃[Language.binWeights] B) (h : query A) : query B := by
  obtain ⟨f,l,S,p⟩ := h
  exact ⟨e.toEquiv.finite_iff.mp f,
    IsLinOrd.of_equiv e.toEquiv (fun i j => relMap_equiv₂ e bwLe i j) l, _, transport e S p⟩

def decision : DecisionProblem Language.binWeights where
  Holds A _ := query A
  iso_invariant e := ⟨query_map e,query_map e.symm⟩

theorem member : decision ∈ NP := by
  change SigmaSODefinable 1 decision
  refine ⟨[partitionGuessBlock],rfl,kernel,?_⟩
  intro A _ _ _
  rw [kernel_iff]
  exact ⟨fun h => h.2,fun h => ⟨inferInstance,h⟩⟩

end Code

/-- Two standard input formats. With no target flags, the positive item rows
supply the proportions of the labels for fixed masses (4, 2, 3)/9. The
tagged format gives raw integer masses for the general rational family.
A second copy of the torus mass is checked, never trusted. -/
def acceptsBinary (A : Type) [Language.binWeights.Structure A] : Prop :=
  ∃ h : Finite A, IsLinOrd (BWLe (A := A)) ∧
    (((∀ i : A, ¬BWTgt i) ∧ @accepts A _ h) ∨ @Ordinary A _ h)

variable {A : Type} [Language.binWeights.Structure A]

theorem decoded_iff : acceptsBinary A ↔ Code.query A := by
  constructor
  · rintro ⟨f,l,u⟩
    exact ⟨f,l,(tests_iff A).mpr u⟩
  · rintro ⟨f,l,u⟩
    exact ⟨f,l,(tests_iff A).mp u⟩

def starDecision : DecisionProblem Language.binWeights where
  Holds A _ := acceptsBinary A
  iso_invariant e :=
    decoded_iff.trans (Code.decision.iso_invariant e |>.trans decoded_iff.symm)

theorem star_mem_NP : starDecision ∈ NP := by
  have h : starDecision = Code.decision := DecisionProblem.ext fun _ _ => decoded_iff
  rw [h]
  exact Code.member

theorem compact_iff (nt : ∀ i : A, ¬BWTgt i) : acceptsBinary A ↔ HasEqualSplit A := by
  rw [← fixed_iff]
  constructor
  · rintro ⟨f,l,⟨_,h⟩|u⟩
    · exact ⟨f,l,h⟩
    · obtain ⟨i,t⟩ := ordinary_implies_tag A u
      exact (nt i t).elim
  · rintro ⟨f,l,h⟩
    exact ⟨f,l,Or.inl ⟨nt,h⟩⟩

open PartRed in
/-- The digit-block construction for NAE-SAT never sets the target flag.
The image lies entirely inside the fixed-mass format. -/
def hardness_map : NAESAT ≤ᶠᵒ[≤] starDecision where
  Tag := PTag
  dim := 2
  toInterpretation := pInterp
  correct B _ _ _ _ := by
    have q : ∀ i : pInterp.Map B, ¬ BWTgt i := fun i => bwTgt_none i.1 i.2
    exact (naeSatisfiable_iff_hasEqualSplit B).trans (compact_iff q).symm

theorem star_NP_complete : NP.Complete starDecision :=
  ⟨star_mem_NP, NP.hard_of_orderedReduction hardness_map naeSat_NP_hard⟩

theorem star_both : NP.Complete starDecision ∧ NP.Complete fixed :=
  ⟨star_NP_complete,fixed_NP_complete⟩

open scoped StarData
open Presentation

/-- Full binary language on a faithful encoding of every allowed input.
The size includes all rows, including the bit positions. -/
theorem representation {K : Type} [Fintype K] [Nonempty K] (D : StarData K) (e : D.Encoding)
    (hc : 1/3 ≤ D.c) (width : StarData.Idx K → ℕ) (p : ∀ i, e.den i < 2^width i) :
    ∃ (B : Type) (F : Fintype B) (L : Language.binWeights.Structure B),
      @Fintype.card B F = Fintype.card K + (∑ i, width i) + 4 ∧
      IsLinOrd (@BWLe B L) ∧ @Represents K B L e.integer ∧
      (@starDecision.Holds B L ↔ Universal D.model.law D.model.G) := by
  obtain ⟨B,F,L,m,l,r,t⟩ := binary_representation D e hc width p
  refine ⟨B,F,L,m,l,r,?_⟩
  change acceptsBinary B ↔ _
  rw [← t]
  constructor
  · rintro ⟨f,_,⟨none,_⟩|u⟩
    · have z : {i : B | BWItem i ∧ BWTgt i} = ∅ :=
        Set.eq_empty_of_forall_notMem fun i q => none i q.2
      have pos : 0 < centreMass B := r.1.symm ▸ e.integer.ha
      simp [centreMass,z] at pos
    · exact u
  · exact fun u => ⟨inferInstance, l, Or.inr u⟩

end EquivariantThinning.Tori.BinaryStar
