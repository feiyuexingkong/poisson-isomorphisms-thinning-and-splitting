module

public import PairTypes

@[expose] public section

/-!
# Simultaneous tests for the two pair outputs

Both trials use the same mask. A keeps the pair on the event, B on
its complement. Their reserves therefore cost at most the larger
of the two test masses.
-/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
noncomputable section
namespace FinitePoissonSplitting
namespace Trial

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {n : ℕ} {α β : ℝ}

def pairR (S : Type*) (hn : 4 ≤ n) : Candidate S (terminal n) (initial n) 2 := by
  let k : Slot n := ⟨n-2,by omega⟩
  have dim : ((terminal n).size k).val = 2 := by change n-(n-2) = 2; omega
  let e : Port 2 n := reindex ((terminal n).port k) dim
  let y : Fin n := ⟨0,by omega⟩
  let σ : Perm n := Equiv.swap (e 0) y
  refine ⟨k,e,dim,reindex_owns _ dim,?_,σ,?_,?_⟩
  · intro i a
    exact ((initial_terminal n).apart k a ((finCongr dim.symm) i)).symm
  · have t : σ (e 0) = y := Equiv.swap_apply_left _ _
    refine hide_terminal (e.trans σ.toEmbedding) (i := 0) ?_
    change (σ (e 0)).val = _
    rw [t]
  · have f : e 1 ≠ y := by
      intro w
      have : n-2+1 = 0 := congrArg Fin.val w
      omega
    have t : σ (e 1) = e 1 :=
      Equiv.swap_apply_of_ne_of_ne (e.injective.ne (by decide)) f
    refine hide_initial (e.trans σ.toEmbedding) (i := 1) ?_
    change (σ (e 1)).val = _
    rw [t]
    change n-2+1 = n-1
    omega

lemma pairR_val (S : Type*) (h : 4 ≤ n) : (pairR S h).idx.val = n-2 := rfl

lemma common_port (S : Type*) (h : 4 ≤ n) :
    (pair S h).e.trans (pair S h).σ.toEmbedding =
      (pairR S h).e.trans (pairR S h).σ.toEmbedding := by
  let e := (pair S h).e
  let f := (pairR S h).e
  let y : Fin n := ⟨n-1,by omega⟩
  let z : Fin n := ⟨0,by omega⟩
  have a : e 0 ≠ y := by
    intro v
    have : 0 = n-1 := congrArg Fin.val v
    omega
  have b : f 1 ≠ z := by
    intro v
    have : n-2+1 = 0 := congrArg Fin.val v
    omega
  ext1 i
  change Equiv.swap (e 1) y (e i) = Equiv.swap (f 0) z (f i)
  fin_cases i
  · change Equiv.swap (e 1) y (e 0) = Equiv.swap (f 0) z (f 0)
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (e.injective.ne (by decide)) a]
    rfl
  · change Equiv.swap (e 1) y (e 1) = Equiv.swap (f 0) z (f 1)
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) b]
    exact Fin.ext (show n-1 = n-2+1 by omega)

structure Shared (P a b β : ℝ) (t : Slot n → ℝ) : Prop where
  range : 4 ≤ n
  prob : 0 < β ∧ β < 1
  left : 0 ≤ a ∧ a < P
  right : 0 ≤ b ∧ b < P
  mass : ConstantMass P t
  axis : t (initial n).all = 0 ∧ t (terminal n).all = 0
  paidL : ∀ k : Slot n, k.val = 2 → a*β ≤ t k
  paidR : ∀ k : Slot n, k.val = n-2 → b*(1-β) ≤ t k
  four : n = 4 → a = 0

namespace Shared

variable {P a b : ℝ} {t : Slot n → ℝ} [IsProbabilityMeasure ν]
  (h : Shared P a b β t) (B : Mask ν 2 β)

def tryL (h : Shared P a b β t) (B : Mask ν 2 β) :
    Attempt ν (initial n) (terminal n) :=
  ⟨2,1-β,pair S h.range,B.complement,a,h.left.1,sub_pos.mpr h.prob.2,
    sub_lt_self _ h.prob.1⟩

def tryR (h : Shared P a b β t) (B : Mask ν 2 β) :
    Attempt ν (terminal n) (initial n) :=
  ⟨2,β,pairR S h.range,B,b,h.right.1,h.prob.1,h.prob.2⟩

include h in
lemma admissible : Admissible P t (h.tryL B) (h.tryR B) := by
  refine ⟨h.mass.pos,?_,?_,?_,h.mass.total⟩
  · intro x
    let e := (pairR S h.range).e.trans (pairR S h.range).σ.toEmbedding
    change 0 ≤ P - (a+b) +
      a * B.complement.view ((pair S h.range).e.trans (pair S h.range).σ.toEmbedding) x +
      b * B.view e x
    rw [common_port,B.complement_view]
    have v := B.view_bounds e x
    change 0 ≤ P - (a+b) + a*(1-B.view e x) + b*B.view e x
    linarith [mul_le_mul_of_nonneg_right h.left.2.le v.1,
      mul_le_mul_of_nonneg_right h.right.2.le (sub_nonneg.mpr v.2)]
  · change 0 < P - (a*(1-(1-β)) + b*(1-β))
    linarith [mul_lt_mul_of_pos_right h.left.2 h.prob.1,
      mul_lt_mul_of_pos_right h.right.2 (sub_pos.mpr h.prob.2)]
  · intro k
    change (if k = (pair S h.range).idx then a else 0)*(1-(1-β)) +
      (if k = (pairR S h.range).idx then b else 0)*(1-β) ≤ t k
    rw [sub_sub_cancel]
    have n4 := h.range
    split <;> split
    · next l r =>
      have i : k.val = 2 := congrArg Fin.val l
      have j : k.val = n-2 := congrArg Fin.val r
      rw [h.four (by omega),zero_mul,zero_add]
      exact h.paidR _ j
    · next l _ =>
      rw [zero_mul,add_zero]
      exact h.paidL _ (congrArg Fin.val l)
    · next _ r =>
      rw [zero_mul,zero_add]
      exact h.paidR _ (congrArg Fin.val r)
    · simpa using h.mass.nonneg k

variable [StandardBorelSpace S] [NullSingletonClass ν]

include h in
theorem apply_pair :
    ∃ T : Outputs S n,
      (∀ U, MeasurableSet U → outcome ν P T.f U = target ν t (initial n) U +
        a * B.excessIntegral U) ∧
      (∀ U, MeasurableSet U → outcome ν P T.g U = target ν t (terminal n) U -
        b * B.excessIntegral U) := by
  have hn := h.range
  obtain ⟨T,f,g⟩ := trial_layer (h.admissible B) (by omega) h.axis.1 h.axis.2
  refine ⟨T,fun U hu => ?_,g⟩
  have m : outcome ν P T.f U = target ν t (initial n) U -
      a * B.complement.excessIntegral U := f U hu
  rwa [B.complement_excess hu,mul_neg,sub_neg_eq_add] at m

end Shared
end Trial
end FinitePoissonSplitting
