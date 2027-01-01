/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in LICENSE-descriptive-complexity.txt.
Original author: Pierre Senellart.

Modified for this project. Binary walk vocabulary and ripple clauses adapted
from DescriptiveComplexity.Problems.Partition.Membership at 675b4309.
Every row is visited and a single split drives eleven named sums.
-/
module

public import StarComplexity
public import DescriptiveComplexity.Problems.Partition.Membership
import DescriptiveComplexity.Syntax
import all DescriptiveComplexity.Numbers.BinRel
import all DescriptiveComplexity.Numbers.Wide
import all DescriptiveComplexity.Problems.Knapsack.Chain
import all DescriptiveComplexity.Problems.Partition.Membership

@[expose] public section
noncomputable section

namespace EquivariantThinning.Tori.BinaryStar.Code
open DescriptiveComplexity FirstOrder Language Structure SOBlock

inductive Bucket where
  | zero | a | labels | c | q | x | y | ab | cq | xc | yc
  deriving DecidableEq, Fintype

def side {A : Type} [Language.binWeights.Structure A] (S : A → Prop) (b : Bucket) (i : A) : Prop :=
  match b with
  | .zero => False
  | .a => BWItem i ∧ BWTgt i
  | .labels => BWItem i ∧ ¬BWTgt i
  | .c => ¬BWItem i ∧ BWTgt i
  | .q => ¬BWItem i ∧ ¬BWTgt i
  | .x => BWItem i ∧ (¬BWTgt i ∧ S i)
  | .y => BWItem i ∧ (¬BWTgt i ∧ ¬S i)
  | .ab => BWItem i
  | .cq => ¬BWItem i
  | .xc => (BWItem i ∧ (¬BWTgt i ∧ S i)) ∨ (¬BWItem i ∧ BWTgt i)
  | .yc => (BWItem i ∧ (¬BWTgt i ∧ ¬S i)) ∨ (¬BWItem i ∧ BWTgt i)

def amount {A : Type} [Language.binWeights.Structure A] (S : A → Prop) (b : Bucket) :=
  ∑ᶠ i ∈ {i : A | side S b i}, BWWeight i

inductive Slot where
  | sel
  | ps (b : Bucket)
  | cy (b : Bucket)
  deriving DecidableEq, Fintype

def partitionGuessBlock : SOBlock where
  ι := Slot
  arity := fun i => match i with
    | .sel => 1
    | .ps _ => 3
    | .cy _ => 3

/-- The symbol of the chosen-items relation variable. -/
def ptSelRel : partitionGuessBlock.lang.Relations 1 := ⟨.sel, rfl⟩

/-- The symbol of the running total of the side `b`. -/
def ptPSRel (b : Bucket) : partitionGuessBlock.lang.Relations 3 := ⟨.ps b, rfl⟩

/-- The symbol of the carries of the side `b`. -/
def ptCyRel (b : Bucket) : partitionGuessBlock.lang.Relations 3 := ⟨.cy b, rfl⟩

/-- The vocabulary of the kernel. -/
abbrev ptSOLang : Language := Language.binWeights.sum partitionGuessBlock.lang

/-- The item symbol in the kernel's vocabulary. -/
abbrev ptItemSym : ptSOLang.Relations 1 := Sum.inl bwItem

/-- The position symbol in the kernel's vocabulary. -/
abbrev ptPosnSym : ptSOLang.Relations 1 := Sum.inl bwPosn

/-- The bit symbol in the kernel's vocabulary. -/
abbrev ptBitSym : ptSOLang.Relations 2 := Sum.inl bwBit

/-- The order symbol in the kernel's vocabulary. -/
abbrev ptLeSym : ptSOLang.Relations 2 := Sum.inl bwLe

/-- The chosen-items symbol in the kernel's vocabulary. -/
abbrev ptSelSym : ptSOLang.Relations 1 := Sum.inr ptSelRel

/-- The running-total symbol of the side `b` in the kernel's vocabulary. -/
abbrev ptPSSym (b : Bucket) : ptSOLang.Relations 3 := Sum.inr (ptPSRel b)

/-- The carry symbol of the side `b` in the kernel's vocabulary. -/
abbrev ptCySym (b : Bucket) : ptSOLang.Relations 3 := Sum.inr (ptCyRel b)

/-! ### Formula builders -/

section Builders

variable {α : Type}

/-- `x` is an item, as a formula. -/
def ptItemF (x : α) : ptSOLang.Formula α := Relations.formula₁ ptItemSym (Term.var x)

/-- `x` is a bit position, as a formula. -/
def ptPosnF (x : α) : ptSOLang.Formula α := Relations.formula₁ ptPosnSym (Term.var x)

/-- The weight of `i` has bit 1 at `p`, as a formula. -/
def ptBitF (i p : α) : ptSOLang.Formula α :=
  Relations.formula₂ ptBitSym (Term.var i) (Term.var p)

/-- `x ≤ y`, as a formula. -/
def ptLeF (x y : α) : ptSOLang.Formula α :=
  Relations.formula₂ ptLeSym (Term.var x) (Term.var y)

/-- `x = y`, as a formula. -/
def ptEqF (x y : α) : ptSOLang.Formula α := Term.equal (Term.var x) (Term.var y)

/-- `x` is chosen, as a formula. -/
def ptSelF (x : α) : ptSOLang.Formula α := Relations.formula₁ ptSelSym (Term.var x)

/-- Bit `(x, p)` of the running total of the side `b` at `i`, as a formula. -/
def ptPSF (b : Bucket) (i x p : α) : ptSOLang.Formula α :=
  (ptPSSym b).formula ![Term.var i, Term.var x, Term.var p]

/-- The carry at `(x, p)` of the step appending `i`, as a formula. -/
def ptCyF (b : Bucket) (i x p : α) : ptSOLang.Formula α :=
  (ptCySym b).formula ![Term.var i, Term.var x, Term.var p]

abbrev ptTagSym : ptSOLang.Relations 1 := Sum.inl bwTgt

def tagF (i : α) : ptSOLang.Formula α :=
  Relations.formula₁ ptTagSym (Term.var i)

def sideF (b : Bucket) (i : α) : ptSOLang.Formula α :=
  match b with
  | .zero => ⊥
  | .a => (ptItemF i) ⊓ (tagF i)
  | .labels => (ptItemF i) ⊓ ∼(tagF i)
  | .c => ∼(ptItemF i) ⊓ (tagF i)
  | .q => ∼(ptItemF i) ⊓ ∼(tagF i)
  | .x => (ptItemF i) ⊓ (∼(tagF i) ⊓ (ptSelF i))
  | .y => (ptItemF i) ⊓ (∼(tagF i) ⊓ ∼(ptSelF i))
  | .ab => (ptItemF i)
  | .cq => ∼(ptItemF i)
  | .xc => ((ptItemF i) ⊓ (∼(tagF i) ⊓ (ptSelF i))) ⊔ (∼(ptItemF i) ⊓ (tagF i))
  | .yc => ((ptItemF i) ⊓ (∼(tagF i) ⊓ ∼(ptSelF i))) ⊔ (∼(ptItemF i) ⊓ (tagF i))

/-- `x` is a minimum of the order, as a formula. -/
noncomputable def ptBotF (x : α) : ptSOLang.Formula α :=
  fo%[x] ∀ y, ptLeF⟨x, y⟩

/-- `x` is a maximum of the order, as a formula. -/
noncomputable def ptTopF (x : α) : ptSOLang.Formula α :=
  fo%[x] ∀ y, ptLeF⟨y, x⟩

/-- The bit that the item `i` contributes at the wide position `(x, p)`: its
weight's bit, in the lowest block, if it is on the side `b`. -/
noncomputable def ptAddF (b : Bucket) (i x p : α) : ptSOLang.Formula α :=
  sideF b i ⊓ (ptBotF x ⊓ ptBitF i p)

/-- The exclusive or of three formulas, as `x ↔ (y ↔ z)`. -/
def ptXor3F (x y z : ptSOLang.Formula α) : ptSOLang.Formula α := x.iff (y.iff z)

/-- The majority of three formulas. -/
def ptMaj3F (x y z : ptSOLang.Formula α) : ptSOLang.Formula α :=
  (x ⊓ y) ⊔ ((x ⊓ z) ⊔ (y ⊓ z))

/-- `p` is the lowest position, as a formula. -/
noncomputable def ptMinPosnF (p : α) : ptSOLang.Formula α :=
  fo%[p] ptPosnF⟨p⟩ ∧ ∀ q, ptPosnF⟨q⟩ → ptLeF⟨p, q⟩

/-- `p` is the highest position, as a formula. -/
noncomputable def ptMaxPosnF (p : α) : ptSOLang.Formula α :=
  fo%[p] ptPosnF⟨p⟩ ∧ ∀ q, ptPosnF⟨q⟩ → ptLeF⟨q, p⟩

/-- `q` is the position right above `p`, as a formula. -/
noncomputable def ptSuccPosnF (p q : α) : ptSOLang.Formula α :=
  fo%[p, q] ptPosnF⟨p⟩ ∧ ptPosnF⟨q⟩ ∧ ptLeF⟨p, q⟩ ∧ ¬ ptEqF⟨p, q⟩ ∧
    ∀ r, ptPosnF⟨r⟩ → ptLeF⟨p, r⟩ → ptLeF⟨r, q⟩ → ptEqF⟨r, p⟩ ∨ ptEqF⟨r, q⟩

/-- `y` is the element right after `x` in the whole universe, as a formula. -/
noncomputable def ptSuccAllF (x y : α) : ptSOLang.Formula α :=
  fo%[x, y] ptLeF⟨x, y⟩ ∧ ¬ ptEqF⟨x, y⟩ ∧
    ∀ r, ptLeF⟨x, r⟩ → ptLeF⟨r, y⟩ → ptEqF⟨r, x⟩ ∨ ptEqF⟨r, y⟩

/-- `(x, p)` is the lowest wide position, as a formula. -/
noncomputable def ptMinWideF (x p : α) : ptSOLang.Formula α := ptBotF x ⊓ ptMinPosnF p

/-- `(x, p)` is the highest wide position, as a formula. -/
noncomputable def ptMaxWideF (x p : α) : ptSOLang.Formula α := ptTopF x ⊓ ptMaxPosnF p

/-- `(y, q)` is the wide position right above `(x, p)`, as a formula: a step
inside a block, or from the top of one block to the bottom of the next. -/
noncomputable def ptSuccWideF (x p y q : α) : ptSOLang.Formula α :=
  (ptEqF x y ⊓ ptSuccPosnF p q) ⊔ (ptSuccAllF x y ⊓ (ptMaxPosnF p ⊓ ptMinPosnF q))

end Builders

/-! ### The clauses -/

/-- Kernel clause: the order is reflexive. -/
noncomputable def ptReflClause : ptSOLang.Sentence :=
  fo% ∀ x, ptLeF⟨x, x⟩

/-- Kernel clause: the order is transitive. -/
noncomputable def ptTransClause : ptSOLang.Sentence :=
  fo% ∀ x y z, ptLeF⟨x, y⟩ ∧ ptLeF⟨y, z⟩ → ptLeF⟨x, z⟩

/-- Kernel clause: the order is antisymmetric. -/
noncomputable def ptAntisymmClause : ptSOLang.Sentence :=
  fo% ∀ x y, ptLeF⟨x, y⟩ ∧ ptLeF⟨y, x⟩ → ptEqF⟨x, y⟩

/-- Kernel clause: the order is total. -/
noncomputable def ptTotalClause : ptSOLang.Sentence :=
  fo% ∀ x y, ptLeF⟨x, y⟩ ∨ ptLeF⟨y, x⟩

/-- Kernel clause: at the first item the running total is that item's
contribution. -/
noncomputable def ptBaseClause (b : Bucket) : ptSOLang.Sentence :=
  fo% ∀ i x p, ptBotF⟨i⟩ ∧ ptPosnF⟨p⟩ → ((ptPSF b)⟨i, x, p⟩ ↔ (ptAddF b)⟨i, x, p⟩)

/-- Kernel clause: each step adds a bit. -/
noncomputable def ptSumClause (b : Bucket) : ptSOLang.Sentence :=
  fo% ∀ i j x p, ptSuccAllF⟨i, j⟩ ∧ ptPosnF⟨p⟩ →
    ((ptPSF b)⟨j, x, p⟩ ↔
      ptXor3F⦃(ptPSF b)⟨i, x, p⟩, (ptAddF b)⟨j, x, p⟩, (ptCyF b)⟨j, x, p⟩⦄)

/-- Kernel clause: each step propagates its carry. -/
noncomputable def ptCarryClause (b : Bucket) : ptSOLang.Sentence :=
  fo% ∀ i j x p y q, ptSuccAllF⟨i, j⟩ ∧ ptSuccWideF⟨x, p, y, q⟩ →
    ((ptCyF b)⟨j, y, q⟩ ↔
      ptMaj3F⦃(ptPSF b)⟨i, x, p⟩, (ptAddF b)⟨j, x, p⟩, (ptCyF b)⟨j, x, p⟩⦄)

/-- Kernel clause: nothing is carried into the lowest wide position. -/
noncomputable def ptBottomClause (b : Bucket) : ptSOLang.Sentence :=
  fo% ∀ i j x p, ptSuccAllF⟨i, j⟩ ∧ ptMinWideF⟨x, p⟩ → ¬ (ptCyF b)⟨j, x, p⟩

/-- Kernel clause: nothing is carried out of the highest wide position. -/
noncomputable def ptTopClause (b : Bucket) : ptSOLang.Sentence :=
  fo% ∀ i j x p, ptSuccAllF⟨i, j⟩ ∧ ptMaxWideF⟨x, p⟩ →
    ¬ ptMaj3F⦃(ptPSF b)⟨i, x, p⟩, (ptAddF b)⟨j, x, p⟩, (ptCyF b)⟨j, x, p⟩⦄

/-- The clauses of one walk. -/
noncomputable def ptWalkClauses (b : Bucket) : ptSOLang.Sentence :=
  ptBaseClause b ⊓ (ptSumClause b ⊓ (ptCarryClause b ⊓
    (ptBottomClause b ⊓ ptTopClause b)))
section Realize

variable {A : Type} [Language.binWeights.Structure A]
variable (ρ : partitionGuessBlock.Assignment A)

/-- The chosen items, read off an assignment of the block. -/
def PSel (i : A) : Prop := ρ .sel ![i]

/-- The running total of the side `b`, read off an assignment of the block. -/
def PPS (b : Bucket) (i : A) (u : A × A) : Prop := ρ (.ps b) ![i, u.1, u.2]

/-- The carries of the side `b`, read off an assignment of the block. -/
def PCy (b : Bucket) (i : A) (u : A × A) : Prop := ρ (.cy b) ![i, u.1, u.2]

def Read (φ : ptSOLang.Sentence) : Prop :=
  @Sentence.Realize ptSOLang A
        (@sumStructure _ _ A _ (partitionGuessBlock.structure ρ)) φ

lemma side_read {α : Type} (ν : α → A) (b : Bucket) (i : α) :
    @Formula.Realize ptSOLang A (@sumStructure _ _ A _ (partitionGuessBlock.structure ρ)) _
      (sideF b i) ν ↔ side (PSel ρ) b (ν i) := by
  let := partitionGuessBlock.structure ρ
  have hsubS : ∀ w : Fin 1 → A,
      RelMap (L := ptSOLang) (M := A) ptSelSym w ↔ ρ .sel w := fun _ => Iff.rfl
  cases b <;> simp only [sideF, side, ptItemF, ptSelF, tagF, Formula.realize_inf,
    Formula.realize_not, Formula.realize_bot, Formula.realize_sup, Formula.realize_rel₁,
    Term.realize_var, Language.relMap_sumInl, hsubS] <;> rfl

private def Walk (k : Bucket) : Prop :=
  DescriptiveComplexity.IsChain BWLe (fun _ : A => True) (wideLe BWLe) (WidePosn BWPosn)
    (side (PSel ρ) k) PWt (PPS ρ k) (PCy ρ k)

private lemma walk_read (hlin : IsLinOrd (BWLe (A := A))) (k : Bucket) :
    Read ρ (ptWalkClauses k) ↔ Walk ρ k := by
  let := partitionGuessBlock.structure ρ
  have hsubP : ∀ (b : Bucket) (w : Fin 3 → A),
      RelMap (L := ptSOLang) (M := A) (ptPSSym b) w ↔ ρ (.ps b) w := fun _ _ => Iff.rfl
  have hsubC : ∀ (b : Bucket) (w : Fin 3 → A),
      RelMap (L := ptSOLang) (M := A) (ptCySym b) w ↔ ρ (.cy b) w := fun _ _ => Iff.rfl
  simp only [Read, ptWalkClauses, ptBaseClause, ptSumClause, ptCarryClause, ptBottomClause,
    ptTopClause, ptPosnF, ptBitF, ptLeF, ptEqF, ptPSF, ptCyF, ptAddF, side_read, ptBotF, ptTopF,
    ptXor3F, ptMaj3F, ptMinPosnF, ptMaxPosnF, ptSuccPosnF, ptSuccAllF, ptMinWideF,
    ptMaxWideF, ptSuccWideF, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_not, Formula.realize_iAlls,
    Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Language.relMap_sumInl, hsubP, hsubC]
  constructor
  · rintro ⟨hb,hs,hc,hbo,ht⟩
    have hminU : ∀ (P : A → Prop) (x : A), MinPos BWLe P x →
        P x ∧ ∀ y : Fin 1 → A, P (y 0) → BWLe x (y 0) :=
      fun P x h => ⟨h.1, fun y hy => h.2 (y 0) hy⟩
    have hmaxU : ∀ (P : A → Prop) (x : A), MaxPos BWLe P x →
        P x ∧ ∀ y : Fin 1 → A, P (y 0) → BWLe (y 0) x :=
      fun P x h => ⟨h.1, fun y hy => h.2 (y 0) hy⟩
    have hsuccU : ∀ (P : A → Prop) (x y : A), SuccPos BWLe P x y →
        P x ∧ (P y ∧ (BWLe x y ∧ (¬x = y ∧ ∀ r : Fin 1 → A,
          P (r 0) → BWLe x (r 0) → BWLe (r 0) y → r 0 = x ∨ r 0 = y))) :=
      fun P x y h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        fun r hr h1 h2 => h.2.2.2.2 (r 0) hr h1 h2⟩
    have hsallU : ∀ x y : A, SuccPos BWLe (fun _ => True) x y →
        BWLe x y ∧ (¬x = y ∧ ∀ r : Fin 1 → A,
          BWLe x (r 0) → BWLe (r 0) y → r 0 = x ∨ r 0 = y) :=
      fun x y h => ⟨h.2.2.1, h.2.2.2.1, fun r h1 h2 => h.2.2.2.2 (r 0) trivial h1 h2⟩
    refine ⟨fun i p hi hp => hb ![i,p.1,p.2] ⟨fun s => hi.2 (s 0) trivial,hp⟩,
      fun i j p hij hp => hs ![i,j,p.1,p.2] ⟨hsallU _ _ hij,hp⟩, ?_, ?_, ?_⟩
    · rintro i j ⟨x,p⟩ ⟨y,q⟩ hij hpq
      apply hc ![i,j,x,p,y,q]
      refine ⟨hsallU _ _ hij, ?_⟩
      rcases (succPos_wide hlin).mp hpq with ⟨he,h⟩ | ⟨h1,h2,h3⟩
      · exact Or.inl ⟨he,hsuccU _ _ _ h⟩
      · exact Or.inr ⟨hsallU _ _ h1,hmaxU _ _ h2,hminU _ _ h3⟩
    · rintro i j ⟨x,p⟩ hij hp
      obtain ⟨u,v⟩ := (minPos_wide hlin).mp hp
      exact hbo ![i,j,x,p] ⟨hsallU _ _ hij,fun w => u (w 0),hminU _ _ v⟩
    · rintro i j ⟨x,p⟩ hij hp
      obtain ⟨u,v⟩ := (maxPos_wide hlin).mp hp
      exact ht ![i,j,x,p] ⟨hsallU _ _ hij,fun w => u (w 0),hmaxU _ _ v⟩
  · intro h
    have hminM : ∀ (P : A → Prop) (x : A),
        (P x ∧ ∀ y : Fin 1 → A, P (y 0) → BWLe x (y 0)) → MinPos BWLe P x :=
      fun P x h => ⟨h.1, fun y hy => h.2 (fun _ => y) hy⟩
    have hmaxM : ∀ (P : A → Prop) (x : A),
        (P x ∧ ∀ y : Fin 1 → A, P (y 0) → BWLe (y 0) x) → MaxPos BWLe P x :=
      fun P x h => ⟨h.1, fun y hy => h.2 (fun _ => y) hy⟩
    have hsuccM : ∀ (P : A → Prop) (x y : A),
        (P x ∧ (P y ∧ (BWLe x y ∧ (¬x = y ∧ ∀ r : Fin 1 → A,
          P (r 0) → BWLe x (r 0) → BWLe (r 0) y → r 0 = x ∨ r 0 = y)))) →
        SuccPos BWLe P x y :=
      fun P x y h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        fun r hr h1 h2 => h.2.2.2.2 (fun _ => r) hr h1 h2⟩
    have hsallM : ∀ x y : A,
        (BWLe x y ∧ (¬x = y ∧ ∀ r : Fin 1 → A,
          BWLe x (r 0) → BWLe (r 0) y → r 0 = x ∨ r 0 = y)) →
        SuccPos BWLe (fun _ => True) x y :=
      fun x y h => ⟨trivial, trivial, h.1, h.2.1,
        fun r _ h1 h2 => h.2.2 (fun _ => r) h1 h2⟩
    refine ⟨fun w u => h.1 (w 0) (w 1,w 2) ⟨trivial,fun y _ => u.1 (fun _ => y)⟩ u.2,
      fun w u => h.2.1 (w 0) (w 1) (w 2,w 3) (hsallM _ _ u.1) u.2,
      fun w u => h.2.2.1 (w 0) (w 1) (w 2,w 3) (w 4,w 5) (hsallM _ _ u.1)
        ((succPos_wide hlin).mpr ?_),
      fun w u => h.2.2.2.1 (w 0) (w 1) (w 2,w 3) (hsallM _ _ u.1)
        ((minPos_wide hlin).mpr ⟨fun y => u.2.1 (fun _ => y),hminM _ _ u.2.2⟩),
      fun w u => h.2.2.2.2 (w 0) (w 1) (w 2,w 3) (hsallM _ _ u.1)
        ((maxPos_wide hlin).mpr ⟨fun y => u.2.1 (fun _ => y),hmaxM _ _ u.2.2⟩)⟩
    rcases u.2 with ⟨he,hh⟩ | ⟨h1,h2,h3⟩
    · exact Or.inl ⟨he,hsuccM _ _ _ hh⟩
    · exact Or.inr ⟨hsallM _ _ h1,hmaxM _ _ h2,hminM _ _ h3⟩

def orderF : ptSOLang.Sentence :=
  ptReflClause ⊓ (ptTransClause ⊓ (ptAntisymmClause ⊓ ptTotalClause))

theorem order_read : Read ρ orderF ↔ IsLinOrd (BWLe (A := A)) := by
  let := partitionGuessBlock.structure ρ
  simp only [Read,orderF,ptReflClause, ptTransClause, ptAntisymmClause, ptTotalClause,
    ptLeF,ptEqF, Sentence.Realize, Formula.realize_inf, Formula.realize_sup, Formula.realize_imp,
    Formula.realize_iAlls, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, Language.relMap_sumInl]
  constructor
  · rintro ⟨hr,ht,ha,ho⟩
    exact ⟨fun a => hr (fun _ => a),fun a b c h g => ht ![a,b,c] ⟨h,g⟩,
      fun a b h g => ha ![a,b] ⟨h,g⟩,fun a b => ho ![a,b]⟩
  · rintro ⟨hr,ht,ha,ho⟩
    exact ⟨fun w => hr (w 0),fun w h => ht (w 0) (w 1) (w 2) h.1 h.2,
      fun w h => ha (w 0) (w 1) h.1 h.2, fun w => ho (w 0) (w 1)⟩

def walksF : ptSOLang.Sentence := Formula.iInf ptWalkClauses

def Valid : Prop := Read ρ walksF

private lemma valid_iff (h : IsLinOrd (BWLe (A := A))) :
    Valid ρ ↔ ∀ k, Walk ρ k := by
  let := partitionGuessBlock.structure ρ
  unfold Valid Read walksF Sentence.Realize
  rw [Formula.realize_iInf]
  exact forall_congr' fun k => walk_read ρ h k

variable [Finite A] [Nonempty A]

theorem total_eq (h : IsLinOrd (BWLe (A := A))) (v : Valid ρ)
    (k : Bucket) (i : A) (hi : ∀ j : A, BWLe j i) :
    binNum (wideLe BWLe) (WidePosn BWPosn) (PPS ρ k i) = amount (PSel ρ) k := by
  obtain ⟨o,_,ho⟩ := exists_minPos (Le := BWLe (A := A)) (Posn := fun _ => True) h
    ⟨Classical.arbitrary A, trivial⟩
  have r := (valid_iff ρ h).mp v k
  have top : MaxPos BWLe (fun _ => True) i := ⟨trivial, fun j _ => hi j⟩
  rw [chain_sound h (isLinOrd_wideLe h) (fun _ _ => trivial) r i trivial,
    partSum_max (fun _ _ => trivial) top]
  exact finsum_pWt h (fun j => ho j trivial) _

theorem make_walks (h : IsLinOrd (BWLe (A := A))) (S : A → Prop) :
    ∃ r : partitionGuessBlock.Assignment A, PSel r = S ∧ Valid r := by
  obtain ⟨o,_,ho⟩ := exists_minPos (Le := BWLe (A := A)) (Posn := fun _ => True) h
    ⟨Classical.arbitrary A, trivial⟩
  have bound (k : Bucket) :
      (∑ᶠ j ∈ {j : A | side S k j}, binNum (wideLe BWLe) (WidePosn BWPosn) (PWt j)) <
          2 ^ ({u : A × A | WidePosn BWPosn u} : Set (A × A)).ncard := by
    rw [finsum_pWt h (fun j => ho j trivial)]
    exact finsum_binNum_lt_wide h BWBit _
  choose ps cy ok using fun k => exists_chain (wt := PWt) (S := side S k)
    (IItem := fun _ => True) h (isLinOrd_wideLe h) (fun _ _ => trivial) (bound k)
  refine ⟨fun idx => match idx with
    | .sel => fun v : Fin 1 → A => S (v 0)
    | .ps k => fun v : Fin 3 → A => ps k (v 0) (v 1,v 2)
    | .cy k => fun v : Fin 3 → A => cy k (v 0) (v 1,v 2), rfl, ?_⟩
  exact (valid_iff _ h).mpr ok

end Realize
end EquivariantThinning.Tori.BinaryStar.Code
