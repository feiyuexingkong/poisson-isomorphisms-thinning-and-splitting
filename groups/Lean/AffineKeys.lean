module

public import SharpTranslations
public import AffinePositive

@[expose] public section

/-!
# An affine coordinate on points in any other coset

Extend the compact block action to the ambient vector space. Appending
a candidate to a spanning tuple then distinguishes all candidates by
their compact orbit. The candidate need not belong to the base block.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

open Multiplicative EquivariantThinning.Cube
noncomputable section
namespace PoissonGroups
namespace Affine
open Binary

variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E]
    {M : Subgroup (Operators F E)} {B : Block (V E)}

instance ambientAction {h : StableBlock M B} : MulAction (action h).Part (V E) where
  smul k x := aff k.op.val k.shift.val x
  one_smul x := by change 1 * lin (1 : Operators F E) x = x; rw [lin_one,one_mul]
  mul_smul k l x := by
    change k.shift.val * lin k.op.val l.shift.val * lin (k.op.val*l.op.val) x =
      k.shift.val * lin k.op.val (l.shift.val * lin l.op.val x)
    rw [lin_comp,lin_mul,mul_assoc]

instance ambientContinuous {h : StableBlock M B} : ContinuousSMul (action h).Part (V E) where
  continuous_smul :=
    (continuous_subtypeVal.comp ((action h).shift_cont.comp continuous_fst)).mul
      (lin_cont.comp ((continuous_subtypeVal.comp
        ((action h).op_cont.comp continuous_fst)).prodMk continuous_snd))

variable (h : StableBlock M B) {m : ℕ}

def extend (P : Tuple B.H m) (x : V E) : Tuple (V E) (m+1) :=
  Fin.cons x (fun i => (P i).val)

lemma extend_move (P : Tuple B.H m) (x : V E) (g : (action h).Part) :
    extend (B := B) (fun i => g • P i) (g • x) = fun i => g • extend P x i := by
  funext i
  cases i using Fin.cases <;> simp only [extend,Fin.cons_zero,Fin.cons_succ]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
lemma extend_meas : Measurable (fun p : Tuple B.H m × V E => extend p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => simpa only [extend,Fin.cons_zero] using
      (measurable_snd (α := Tuple B.H m) (β := V E))
  | succ i =>
    simp only [extend,Fin.cons_succ]
    exact measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_fst)

variable [ProperSpace E]

def position (h : StableBlock M B) (P : Tuple B.H m) (x : V E) :=
  Frame.code (action h).Part (extend P x)

lemma position_meas : Measurable (fun p : Tuple B.H m × V E => position h p.1 p.2) :=
  (Frame.measurable_code _).comp extend_meas

lemma position_move (P : Tuple B.H m) (x : V E) (g : (action h).Part) :
    position h (fun i => g • P i) (g • x) = position h P x := by
  rw [position,position,extend_move]
  exact Frame.invariant_code (action h).Part _ ⟨g,rfl⟩ _

omit [MeasurableSpace E] [BorelSpace E] in
lemma position_inj [CompactSpace M] [CompactSpace B.H] {P : Tuple B.H m}
    (top : affineSpan F (range (project B ∘ P)) = ⊤) : Injective (position h P) := by
  intro x y e
  obtain ⟨k,hk⟩ := Frame.separate (action h).Part e
  have eq : mapE k.op.val k.shift.val = AffineMap.id F E := by
    apply AffineMap.ext_on top
    rintro _ ⟨i,rfl⟩
    have a := congrFun hk i.succ
    simp only [extend,Fin.cons_succ] at a
    exact congrArg toAdd a
  have a := congrFun hk 0
  simp only [extend,Fin.cons_zero] at a
  have b : k • x = x := toAdd.injective (congrArg (fun f : E →ᵃ[F] E => f (toAdd x)) eq)
  exact b.symm.trans a

end Affine
end PoissonGroups
