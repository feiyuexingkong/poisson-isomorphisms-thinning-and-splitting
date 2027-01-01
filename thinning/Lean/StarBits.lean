module

public import StarGeneral
public import RationalCertificate

@[expose] public section

/-!
# Writing bounded natural weights into an ordered binary structure
-/
open DescriptiveComplexity FirstOrder
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.BinaryStar.Presentation
open scoped EquivariantThinning.Tori.StarData

lemma digits (n w : ℕ) (h : w < 2^n) :
    (∑ i : Fin n, if w.testBit i then 2^i.val else 0) = w := by
  induction n generalizing w with
  | zero =>
    have : w = 0 := by simpa using h
    simp [this]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have q := ih (w/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rwa [pow_succ] at h))
    have y : (∑ i : Fin n, if w.testBit i.succ then 2^i.succ.val else 0) = (w/2)*2 := by
      rw [← q,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_succ,Nat.testBit_succ,pow_succ,ite_mul,zero_mul]
    rw [y,Fin.val_zero,Nat.testBit_zero,pow_zero]
    split <;> simp_all only [decide_eq_true_eq] <;> omega

lemma decode_fin (n w : ℕ) (h : w < 2^n) :
    binNum (fun i j : Fin n => i ≤ j) (fun _ => True) (fun i => w.testBit i) = w := by
  have p (i : Fin n) : bitRank (fun i j : Fin n => i ≤ j) (fun _ => True) i = i.val := by
    have e : {q : Fin n | True ∧ q ≤ i ∧ q ≠ i} = ↑(Finset.Iio i) := by
      ext q
      simp [lt_iff_le_and_ne]
    rw [bitRank,e,Set.ncard_coe_finset,Fin.card_Iio]
  have e : {i : Fin n | True ∧ w.testBit i} =
      ↑(Finset.univ.filter (fun i : Fin n => w.testBit i = true)) := by
    ext
    simp
  rw [binNum,e,finsum_mem_coe_finset,Finset.sum_filter]
  simp only [p]
  exact digits n w h

variable {A : Type} [Fintype A]

@[instance_reducible]
def table (item tag : A → Prop) (u : A → ℕ) : Language.binWeights.Structure A where
  RelMap := fun {n} R =>
    match n, R with
    | _, .item => fun x => item (x 0)
    | _, .tgt => fun x => tag (x 0)
    | _, .posn => fun _ => True
    | _, .le => fun x => Fintype.equivFin A (x 0) ≤ Fintype.equivFin A (x 1)
    | _, .bit => fun x => (u (x 0)).testBit (Fintype.equivFin A (x 1)).val = true

lemma table_order (item tag : A → Prop) (u : A → ℕ) :
    @IsLinOrd A (@BWLe A (table item tag u)) := by
  let f := Fintype.equivFin A
  exact ⟨fun _ => le_rfl,fun _ _ _ => le_trans,
    fun _ _ a b => f.injective (le_antisymm a b),fun x y => le_total (f x) (f y)⟩

lemma table_weight (item tag : A → Prop) (u : A → ℕ)
    (i : A) (h : u i < 2 ^ Fintype.card A) :
    @BWWeight A (table item tag u) i = u i := by
  let f := Fintype.equivFin A
  exact (binNum_equiv f (LeA := fun i j => i ≤ j)
    (PosnA := fun _ => True) (bA := fun j => (u i).testBit j)
    (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)).trans (decode_fin _ _ h)

end EquivariantThinning.Tori.BinaryStar.Presentation
