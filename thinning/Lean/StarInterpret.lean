module

public import StarRepresentation
public import StarComplexityTest

@[expose] public section

/-!
# Semantic interpretation of the binary certificate

Both branches use the same guessed predicate. On untagged inputs it
splits the positive weights equally. On tagged inputs it implements
the cut criterion on the decoded probability vector.
-/

open DescriptiveComplexity FirstOrder
open scoped Classical
noncomputable section

namespace EquivariantThinning.Tori.BinaryStar
open Code

section Sums
variable {A : Type} [Language.binWeights.Structure A] [Finite A] (S : A → Prop)

lemma split_amount {t u v : Bucket} (e : ∀ i, side S t i ↔ side S u i ∨ side S v i)
    (d : ∀ i, side S u i → ¬ side S v i) : amount S t = amount S u + amount S v := by
  have p : {i | side S t i} = {i | side S u i} ∪ {i | side S v i} := Set.ext e
  have q : Disjoint {i | side S u i} {i | side S v i} :=
    Set.disjoint_left.mpr fun i => d i
  rw [amount,p,finsum_mem_union q (Set.toFinite _) (Set.toFinite _)]
  rfl

omit [Finite A] in
lemma zero_amount : amount S .zero = 0 := by simp [amount,side]

lemma leaf_amount : amount S .labels = amount S .x + amount S .y := by
  apply split_amount <;> intro i <;> simp only [side] <;> tauto

lemma ab_amount : amount S .ab = amount S .a + amount S .labels := by
  apply split_amount <;> intro i <;> simp only [side] <;> tauto

lemma cq_amount : amount S .cq = amount S .c + amount S .q := by
  apply split_amount <;> intro i <;> simp only [side] <;> tauto

lemma xc_amount : amount S .xc = amount S .x + amount S .c := by
  apply split_amount
  · exact fun _ => Iff.rfl
  · exact fun _ x y => y.1 x.1

lemma yc_amount : amount S .yc = amount S .y + amount S .c := by
  apply split_amount
  · exact fun _ => Iff.rfl
  · exact fun _ x y => y.1 x.1

lemma plain_iff (h : ∀ i : A, ¬ BWTgt i) :
    (∃ S : A → Prop, amount S .x = amount S .y) ↔ accepts A := by
  constructor
  · rintro ⟨T,e⟩
    refine complete ⟨fun i => BWItem i ∧ T i,fun _ q => q.1,?_⟩
    have r : {i | BWItem i ∧ ¬ (BWItem i ∧ T i)} = {i | BWItem i ∧ ¬ T i} := by
      ext
      simp
      tauto
    rw [r]
    simpa only [amount,side,h,not_false_eq_true,true_and] using e
  · intro p
    obtain ⟨T,u,e⟩ := sound p
    refine ⟨T,?_⟩
    have r : {i | BWItem i ∧ T i} = {i | T i} :=
      Set.ext fun i => ⟨And.right,fun y => ⟨u i y,y⟩⟩
    simp only [amount,side,h,not_false_eq_true,true_and,r,e]

end Sums

theorem tests_iff (A : Type) [Language.binWeights.Structure A] [Finite A] :
    (∃ S : A → Prop, Code.tests S) ↔ (((∀ i : A, ¬ BWTgt i) ∧ accepts A) ∨ Ordinary A) := by
  simp only [Code.tests,zero_amount,ab_amount,cq_amount,xc_amount,yc_amount,leaf_amount]
  rw [exists_or,ordinary_iff A]
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨S,h,e⟩
    exact ⟨h,(plain_iff h).mp ⟨S,e⟩⟩
  · rintro ⟨h,p⟩
    obtain ⟨S,e⟩ := (plain_iff h).mpr p
    exact ⟨S,h,e⟩

end EquivariantThinning.Tori.BinaryStar
