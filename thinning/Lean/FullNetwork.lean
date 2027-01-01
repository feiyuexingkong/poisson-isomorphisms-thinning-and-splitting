module

public import PairExactRates

@[expose] public section

/-!
# Removing the empty output at rate one

At rate one an empty decision on a rigid row may be replaced by a
label. The objective is then the maximum forced excess over ordinary
label subsets.
-/
open Set Filter MeasureTheory
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
open Flow TV

def live {I : Type*} [Fintype I] (C : Finset (Option I)) :=
  Finset.univ.filter fun i => some i ∈ C

def padded {I : Type*} (B : Finset I) : Finset (Option I) := insert none (B.image some)

@[simp] lemma mem_live {I : Type*} [Fintype I] {C : Finset (Option I)} {i : I} :
    i ∈ live C ↔ some i ∈ C := by simp [live]

@[simp] lemma mem_padded {I : Type*} {B : Finset I} {i : I} :
    some i ∈ padded B ↔ i ∈ B := by simp [padded]

@[simp] lemma none_padded {I : Type*} (B : Finset I) : none ∈ padded B := by simp [padded]

@[simp] lemma live_padded {I : Type*} [Fintype I] (B : Finset I) :
    live (padded B) = B := by ext; simp

lemma sum_option_subset {I : Type*} [Fintype I] (q : Option I → ℝ) (C : Finset (Option I)) :
    ∑ z ∈ C, q z = (if none ∈ C then q none else 0) + ∑ i ∈ live C, q (some i) := by
  have e : ∑ z ∈ C, q z = ∑ z, if z ∈ C then q z else 0 := by
    rw [Finset.sum_ite_mem,Finset.univ_inter]
  rw [e,Fintype.sum_option,live,Finset.sum_filter]

lemma orient_exists (I : Type*) [Fintype I] :
    ∃ h : I → I → I, (∀ i j, h i j = i ∨ h i j = j) ∧ ∀ i j, h i j = h j i := by
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat I
  refine ⟨fun i j => if k i ≤ k j then i else j,?_,?_⟩
  · intro i j; dsimp; split <;> simp
  · intro i j
    rcases lt_trichotomy (k i) (k j) with h|h|h
    · simp [h.le,h.not_ge]
    · rw [hk h]
    · simp [h.le,h.not_ge]

namespace Family

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S) {d : Decisions I} {h : I → I → I}

def Endpoint (h : I → I → I) :=
  ∀ i j, F.edge i j → (h i j = i ∨ h i j = j) ∧ h i j = h j i

def weight (B : Finset I) := ∑ i ∈ B, F.w i

def inside (h : I → I → I) (B : Finset I) (e : I × I) :=
  if F.edge e.1 e.2 then h e.1 e.2 ∈ B else e.1 ∈ B ∧ e.2 ∈ B

def trapped (h : I → I → I) (B : Finset I) :=
  ∑ e, if F.inside h B e then Label.squareWeights F.w e else 0

def fullPrice (h : I → I → I) :=
  worst fun B => F.trapped h B - F.weight B

lemma sum_demand (t : ℝ) (C : Finset (Option I)) :
    ∑ z ∈ C, F.demand t z =
      (if none ∈ C then 1-t else 0) + t * F.weight (live C) := by
  rw [sum_option_subset,weight,Finset.mul_sum]
  rfl

lemma demand_one (C : Finset (Option I)) :
    ∑ z ∈ C, F.demand 1 z = F.weight (live C) := by simp [sum_demand]

variable {F}

lemma Endpoint.good (a : F.Endpoint h) : F.Good (fun i j => some (h i j)) := by
  intro i j e
  exact ⟨Or.inr ((a _ _ e).1.imp (congrArg some) (congrArg some)),congrArg some (a _ _ e).2⟩

lemma price_le_full (F : Family I S) (h : I → I → I) :
    F.price 1 (fun i j => some (h i j)) ≤ F.fullPrice h := by
  refine worst_le fun C => le_trans ?_ (le_worst _ (live C))
  rw [cut,F.demand_one]
  refine sub_le_sub ?_ le_rfl
  unfold forced trapped
  refine Finset.sum_le_sum fun ⟨i,j⟩ _ => ?_
  split
  · rename_i b
    have a : F.inside h (live C) (i,j) := by
      by_cases e : F.edge i j
      · simpa [inside,e] using b (some (h i j)) (by simp [Allowed,e])
      · have l := b (some i) (by simp [Allowed,e,incident])
        have r := b (some j) (by simp [Allowed,e,incident])
        simp [inside,e,l,r]
    exact (ite_eq_left a).ge
  · split
    · exact F.weights.product.nonneg _
    · exact le_rfl

lemma Good.resolve (a : F.Good d) :
    ∃ h, F.Endpoint h ∧ ∀ i j, F.edge i j → d i j = none ∨ d i j = some (h i j) := by
  obtain ⟨r,b,s⟩ := orient_exists I
  refine ⟨fun i j => (d i j).getD (r i j),?_,?_⟩
  · intro i j e
    obtain ⟨g,p⟩ := a _ _ e
    refine ⟨?_,by simp [p,s i j]⟩
    rcases g with z|z|z
    · simpa [z] using b i j
    · simp [z]
    · simp [z]
  · intro i j _
    dsimp; cases d i j <;> simp

lemma full_le_price (a : F.Good d) :
    ∃ h, F.Endpoint h ∧ F.fullPrice h ≤ F.price 1 d := by
  obtain ⟨h,p,g⟩ := a.resolve
  refine ⟨h,p,worst_le fun B => le_trans ?_
    (le_worst (cut (Label.squareWeights F.w) (F.Allowed d) (F.demand 1)) (padded B))⟩
  rw [cut,F.demand_one,live_padded]
  refine sub_le_sub ?_ le_rfl
  unfold trapped forced
  refine Finset.sum_le_sum fun ⟨i,j⟩ _ => ?_
  split
  · rename_i b
    have z : ∀ y, F.Allowed d (i,j) y → y ∈ padded B := by
      intro y hy
      by_cases e : F.edge i j
      · have x : h i j ∈ B := by simpa [inside,e] using b
        have l : y = d i j := by simpa [Allowed,e] using hy
        rcases g _ _ e with q|q <;> simp [l,q,x]
      · have x : i ∈ B ∧ j ∈ B := by simpa [inside,e] using b
        have l : incident i j y := by simpa [Allowed,e] using hy
        rcases l with rfl|rfl|rfl <;> simp [x]
    exact (ite_eq_left z).ge
  · split
    · exact F.weights.product.nonneg _
    · exact le_rfl

theorem full_minimum [StandardBorelSpace S] (F : Family I S) :
    IsLeast {p | ∃ h, F.Endpoint h ∧ F.fullPrice h = p} (pairBest F.law F.G 1) := by
  rw [(F.pair_flow zero_le_one le_rfl).2]
  have l (h) (a : F.Endpoint h) : F.minimum 1 ≤ F.fullPrice h :=
    ((F.minimizing 1).2 (show F.price 1 (fun i j => some (h i j)) ∈ F.costs 1 from
      ⟨_,a.good,rfl⟩)).trans (price_le_full F h)
  obtain ⟨d,b,e⟩ := (F.minimizing 1).1
  obtain ⟨h,p,z⟩ := full_le_price b
  refine ⟨⟨_,p,le_antisymm (z.trans_eq e) (l h p)⟩,?_⟩
  rintro _ ⟨g,a,rfl⟩
  exact l _ a

end Family
end Tori
end EquivariantThinning
