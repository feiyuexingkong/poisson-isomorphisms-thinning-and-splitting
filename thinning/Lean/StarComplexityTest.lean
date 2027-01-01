module

public import StarComplexityWalk
import DescriptiveComplexity.Syntax
import all DescriptiveComplexity.Numbers.Wide
import all DescriptiveComplexity.Numbers.BinRel
import all DescriptiveComplexity.Problems.Knapsack.Chain

@[expose] public section
noncomputable section

namespace EquivariantThinning.Tori.BinaryStar.Code
open DescriptiveComplexity FirstOrder Language Structure SOBlock

variable {A : Type} [Language.binWeights.Structure A]
variable (ρ : partitionGuessBlock.Assignment A)

def wideF {α : Type} (x p y q : α) : ptSOLang.Formula α :=
  (ptLeF x y ⊓ ∼(ptEqF x y)) ⊔ (ptEqF x y ⊓ ptLeF p q)

def lessF (u v : Bucket) : ptSOLang.Sentence :=
  fo% ∃ i x p, ptTopF⟨i⟩ ∧ ptPosnF⟨p⟩ ∧ ¬ (ptPSF u)⟨i,x,p⟩ ∧
    (ptPSF v)⟨i,x,p⟩ ∧
    ∀ y q, ptPosnF⟨q⟩ → wideF⟨x,p,y,q⟩ → ¬ (ptEqF⟨y,x⟩ ∧ ptEqF⟨q,p⟩) →
      ((ptPSF u)⟨i,y,q⟩ ↔ (ptPSF v)⟨i,y,q⟩)

variable [Finite A] [Nonempty A]

theorem less_read (h : IsLinOrd (BWLe (A := A))) (ok : Valid ρ) (u v : Bucket) :
    Read ρ (lessF u v) ↔ amount (PSel ρ) u < amount (PSel ρ) v := by
  let := partitionGuessBlock.structure ρ
  have hp : ∀ (k : Bucket) (w : Fin 3 → A),
      RelMap (L := ptSOLang) (M := A) (ptPSSym k) w ↔ ρ (.ps k) w := fun _ _ => Iff.rfl
  simp only [Read,lessF,ptTopF,wideF,ptLeF,ptEqF,ptPosnF,ptPSF,
    Sentence.Realize, Formula.realize_inf, Formula.realize_sup, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_not, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Language.relMap_sumInl, hp]

  constructor
  · rintro ⟨w,top,p,l,r,t⟩
    have z : ∀ j : A, BWLe j (w 0) := fun j => top (fun _ => j)
    rw [← total_eq ρ h ok u (w 0) z, ← total_eq ρ h ok v (w 0) z,
      binNum_lt_iff (isLinOrd_wideLe h) _ _ rfl]
    refine ⟨(w 1,w 2),p,l,r,?_⟩
    rintro ⟨y,q⟩ e f g
    exact t ![y,q] e f (fun k => g (Prod.ext k.1 k.2))
  · intro a
    obtain ⟨i,_,hi⟩ := exists_maxPos (Le := BWLe (A := A)) (Posn := fun _ => True)
      h ⟨Classical.arbitrary A, trivial⟩
    have z : ∀ j : A, BWLe j i := fun j => hi j trivial
    rw [← total_eq ρ h ok u i z, ← total_eq ρ h ok v i z,
      binNum_lt_iff (isLinOrd_wideLe h) _ _ rfl] at a
    obtain ⟨⟨x,p⟩,e,f,g,t⟩ := a
    refine ⟨![i,x,p],fun w => z (w 0),e,f,g,?_⟩
    exact fun w e' f' g' => t (w 0,w 1) e' f' (fun d => g' (Prod.mk.inj d))


def noneF : ptSOLang.Sentence := fo% ∀ i, ¬ tagF⟨i⟩

omit [Finite A] [Nonempty A] in
theorem none_read : Read ρ noneF ↔ ∀ i : A, ¬ BWTgt i := by
  let := partitionGuessBlock.structure ρ
  simp only [Read,noneF,tagF,Sentence.Realize,Formula.realize_not,Formula.realize_iAlls,
    Formula.realize_rel₁,Term.realize_var,Sum.elim_inr,Language.relMap_sumInl]
  exact ⟨fun h i => h (fun _ => i),fun h w => h (w 0)⟩

def testsF : ptSOLang.Sentence :=
  (noneF ⊓ (∼(lessF .x .y) ⊓ ∼(lessF .y .x))) ⊔
    (lessF .zero .a ⊓ (lessF .zero .c ⊓ (lessF .zero .labels ⊓
      ((∼(lessF .c .q) ⊓ ∼(lessF .q .c)) ⊓ (∼(lessF .cq .ab) ⊓
        (∼(lessF .yc .x) ⊓ (∼(lessF .xc .y) ⊓
          (∼(lessF .xc .a) ⊓ ∼(lessF .yc .a)))))))))

def tests (S : A → Prop) : Prop :=
  let z := amount S
  ((∀ i : A, ¬ BWTgt i) ∧ z .x = z .y) ∨
  (z .zero < z .a ∧ z .zero < z .c ∧ z .zero < z .labels ∧ z .c = z .q ∧
    z .ab ≤ z .cq ∧ z .x ≤ z .yc ∧ z .y ≤ z .xc ∧ z .a ≤ z .xc ∧ z .a ≤ z .yc)

section
omit [Finite A] [Nonempty A]

theorem read_and (f g : ptSOLang.Sentence) :
    Read ρ (f ⊓ g) ↔ Read ρ f ∧ Read ρ g := by
  let := partitionGuessBlock.structure ρ
  exact Formula.realize_inf

theorem read_or (f g : ptSOLang.Sentence) :
    Read ρ (f ⊔ g) ↔ Read ρ f ∨ Read ρ g := by
  let := partitionGuessBlock.structure ρ
  exact Formula.realize_sup

theorem read_neg (f : ptSOLang.Sentence) :
    Read ρ (∼f) ↔ ¬ Read ρ f := by
  let := partitionGuessBlock.structure ρ
  exact Formula.realize_not

end

theorem tests_read (h : IsLinOrd (BWLe (A := A))) (ok : Valid ρ) :
    Read ρ testsF ↔ tests (PSel ρ) := by
  have eq (m n : ℕ) : (n ≤ m ∧ m ≤ n) ↔ m = n := ⟨fun t => t.2.antisymm t.1,
    fun e => ⟨e.ge,e.le⟩⟩
  simp only [testsF,read_or,read_and,read_neg,none_read,less_read ρ h ok,not_lt,tests,eq]

def kernel : ptSOLang.Sentence := orderF ⊓ (walksF ⊓ testsF)

theorem kernel_iff :
    SORealize Language.binWeights A [partitionGuessBlock] kernel true ↔
      IsLinOrd (BWLe (A := A)) ∧ ∃ S : A → Prop, tests S := by
  change (∃ r : partitionGuessBlock.Assignment A, Read r kernel) ↔ _
  simp only [kernel,read_and,order_read]
  constructor
  · rintro ⟨r,h,v,t⟩
    exact ⟨h, PSel r, (tests_read r h v).mp t⟩
  · rintro ⟨h,S,t⟩
    obtain ⟨r,e,v⟩ := make_walks h S
    exact ⟨r,h,v,(tests_read r h v).mpr (e.symm ▸ t)⟩

end EquivariantThinning.Tori.BinaryStar.Code
