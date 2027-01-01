module

public import StarComplexity

@[expose] public section

/-!
# Decoding a general binary star and testing its feasibility

The two flags distinguish the centre, the leaves, the torus and a
copy of its mass. Zero rows provide padding. Every positive leaf row
specifies one labelled circle, with no identification of equal weights.
-/

open DescriptiveComplexity FirstOrder
open scoped Classical
noncomputable section

namespace EquivariantThinning.Tori.BinaryStar
open scoped StarData

abbrev PositiveLeaf (A : Type) [Language.binWeights.Structure A] :=
  {i : A // BWItem i ∧ ¬ BWTgt i ∧ 0 < BWWeight i}

def centreMass (A : Type) [Language.binWeights.Structure A] :=
  ∑ᶠ i ∈ {i : A | BWItem i ∧ BWTgt i}, BWWeight i

def torusMass (A : Type) [Language.binWeights.Structure A] :=
  ∑ᶠ i ∈ {i : A | ¬ BWItem i ∧ BWTgt i}, BWWeight i

def copyMass (A : Type) [Language.binWeights.Structure A] :=
  ∑ᶠ i ∈ {i : A | ¬ BWItem i ∧ ¬ BWTgt i}, BWWeight i

def decoded (A : Type) [Language.binWeights.Structure A]
    (ha : 0 < centreMass A) (hc : 0 < torusMass A) : IntegerStar (PositiveLeaf A) where
  a := centreMass A
  b i := BWWeight i.val
  c := torusMass A
  ha := ha
  hb i := i.property.2.2
  hc := hc

/-- Legality of the binary data and the original universal thinning predicate
for their decoded, normalized probability vector. -/
def Ordinary (A : Type) [Language.binWeights.Structure A] [Finite A] : Prop :=
  letI := Fintype.ofFinite (PositiveLeaf A)
  ∃ (ha : 0 < centreMass A) (hc : 0 < torusMass A),
    let D := (decoded A ha hc).data
    Nonempty (PositiveLeaf A) ∧ torusMass A = copyMass A ∧ 1/3 ≤ D.c ∧
      Universal D.model.law D.model.G

section Decoding
local instance leafEquality {A : Type} [Language.binWeights.Structure A] :
    DecidableEq (PositiveLeaf A) := fun i j => Classical.propDecidable (i = j)

variable {A : Type} [Language.binWeights.Structure A] [Finite A]
  [Fintype (PositiveLeaf A)]

def partMass (S : A → Prop) :=
  ∑ᶠ i ∈ {i : A | BWItem i ∧ ¬ BWTgt i ∧ S i}, BWWeight i

def chosenLeaves (S : A → Prop) := Finset.univ.filter fun i : PositiveLeaf A => S i.1

lemma part_eq (S : A → Prop) :
    partMass S = ∑ i ∈ chosenLeaves S, BWWeight i.val := by
  rw [partMass,finsum_mem_eq_sum _ (Set.toFinite _)]
  symm
  apply Finset.sum_bij (fun i _ => i.1)
  · intro i hi
    simp only [Set.Finite.mem_toFinset,Set.mem_inter_iff,Set.mem_ofPred_eq,Function.mem_support]
    exact ⟨⟨i.2.1,i.2.2.1,(Finset.mem_filter.mp hi).2⟩,i.2.2.2.ne'⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro i hi
    simp only [Set.Finite.mem_toFinset,Set.mem_inter_iff,Set.mem_ofPred_eq,Function.mem_support] at hi
    exact ⟨⟨i,hi.1.1,hi.1.2.1,Nat.pos_of_ne_zero hi.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.1.2.2⟩,rfl⟩
  · exact fun _ _ => rfl

lemma opposite_eq (S : A → Prop) :
    partMass (fun i => ¬ S i) = ∑ i ∈ (chosenLeaves S)ᶜ, BWWeight i.val := by
  rw [part_eq]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext
  simp [chosenLeaves]

lemma sum_eq (S : A → Prop) : partMass S + partMass (fun i => ¬ S i) =
    ∑ i : PositiveLeaf A, BWWeight i.val := by
  rw [part_eq,opposite_eq,Finset.sum_add_sum_compl]

lemma part_pos (S : A → Prop) : 0 < partMass S + partMass (fun i => ¬ S i) ↔
    Nonempty (PositiveLeaf A) := by
  rw [sum_eq]
  constructor
  · intro z
    by_contra h
    have : IsEmpty (PositiveLeaf A) := not_nonempty_iff.mp h
    simp [Finset.univ_eq_empty] at z
  · intro h
    exact Finset.sum_pos (fun i _ => i.2.2.2) Finset.univ_nonempty

omit [Finite A] in
lemma arbitrary_leaves (U : Finset (PositiveLeaf A)) :
    ∃ S : A → Prop, chosenLeaves S = U := by
  refine ⟨fun i => ∃ j ∈ U, j.1 = i,?_⟩
  ext i
  simp [chosenLeaves,i.property]

lemma total_eq (ha : 0 < centreMass A) (hc : 0 < torusMass A) (S : A → Prop) :
    (decoded A ha hc).den =
      centreMass A + (partMass S + partMass (fun i => ¬ S i)) + torusMass A := by
  rw [sum_eq]
  rfl

lemma sides_eq (ha : 0 < centreMass A) (hc : 0 < torusMass A) (S : A → Prop) :
    let D := (decoded A ha hc).data
    ((∑ i ∈ chosenLeaves S, D.b i) ≤ D.L ∧ (∑ i ∈ (chosenLeaves S)ᶜ, D.b i) ≤ D.L) ↔
      let x := partMass S
      let y := partMass (fun i => ¬ S i)
      x ≤ y + torusMass A ∧ y ≤ x + torusMass A ∧
      centreMass A ≤ x + torusMass A ∧ centreMass A ≤ y + torusMass A := by
  dsimp only
  rw [IntegerStar.side_iff,IntegerStar.side_iff,IntegerStar.checkSide,IntegerStar.checkSide,
    total_eq ha hc S,part_eq S,opposite_eq S]
  simp only [decoded]
  omega

end Decoding

theorem ordinary_iff (A : Type) [Language.binWeights.Structure A] [Finite A] :
    Ordinary A ↔ ∃ S : A → Prop,
      let x := ∑ᶠ i ∈ {i : A | BWItem i ∧ ¬ BWTgt i ∧ S i}, BWWeight i
      let y := ∑ᶠ i ∈ {i : A | BWItem i ∧ ¬ BWTgt i ∧ ¬ S i}, BWWeight i
      let a := ∑ᶠ i ∈ {i : A | BWItem i ∧ BWTgt i}, BWWeight i
      let c := ∑ᶠ i ∈ {i : A | ¬ BWItem i ∧ BWTgt i}, BWWeight i
      let q := ∑ᶠ i ∈ {i : A | ¬ BWItem i ∧ ¬ BWTgt i}, BWWeight i
      let b := x + y
      0 < a ∧ 0 < c ∧ 0 < b ∧ c = q ∧ a + b ≤ c + q ∧
        x ≤ y + c ∧ y ≤ x + c ∧ a ≤ x + c ∧ a ≤ y + c := by
  let := Fintype.ofFinite (PositiveLeaf A)
  change Ordinary A ↔ ∃ S : A → Prop,
    let x := partMass S
    let y := partMass (fun i => ¬ S i)
    0 < centreMass A ∧ 0 < torusMass A ∧ 0 < x+y ∧ torusMass A = copyMass A ∧
      centreMass A + (x+y) ≤ torusMass A + copyMass A ∧
      x ≤ y + torusMass A ∧ y ≤ x + torusMass A ∧
      centreMass A ≤ x + torusMass A ∧ centreMass A ≤ y + torusMass A
  constructor
  · rintro ⟨ha,hc,ne,eq,lg,u⟩
    obtain ⟨U,p⟩ := ((decoded A ha hc).data.universal_iff lg).mp u
    obtain ⟨S,rfl⟩ := arbitrary_leaves U
    refine ⟨S,ha,hc,(part_pos S).mpr ne,eq,?_,(sides_eq ha hc S).mp p⟩
    have h := (decoded A ha hc).large_iff.mp lg
    rw [total_eq ha hc S,show (decoded A ha hc).c = torusMass A from rfl] at h
    omega
  · rintro ⟨S,ha,hc,pos,eq,lg,p⟩
    have ne := (part_pos S).mp pos
    have c : 1/3 ≤ (decoded A ha hc).data.c := by
      rw [IntegerStar.large_iff,total_eq ha hc S,
        show (decoded A ha hc).c = torusMass A from rfl]
      omega
    exact ⟨ha,hc,ne,eq,c,((decoded A ha hc).data.universal_iff c).mpr
      ⟨chosenLeaves S,(sides_eq ha hc S).mpr p⟩⟩

lemma ordinary_implies_tag (A : Type) [Language.binWeights.Structure A] [Finite A]
    (h : Ordinary A) : ∃ i : A, BWTgt i := by
  obtain ⟨ha,_⟩ := h
  by_contra e
  have y : {i : A | BWItem i ∧ BWTgt i} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i p => e ⟨i,p.2⟩
  simp [centreMass,y] at ha


end EquivariantThinning.Tori.BinaryStar
