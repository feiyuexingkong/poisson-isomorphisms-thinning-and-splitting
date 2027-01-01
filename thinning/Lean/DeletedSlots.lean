module

public import DeletedPrefix

@[expose] public section

/-!
# Choosing any number strictly below the original count
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

namespace Source

variable {F} {m : ℕ} (R : F.Source m)

open Counts

variable {b : Counts.Seq} {w : ℝ}

def slab (b : Counts.Seq) (w : ℝ) (i : Fin (m+1)) :=
  {x | R.V x ∈ Ioc (cut b w i) (cut b w (i.val+1))}

lemma simple (s : Schedule (m+1) b w) : UniqueCell (R.slab b w) := by
  intro x i j a c
  apply Fin.ext
  apply le_antisymm
  · by_contra! h
    exact a.1.not_ge (c.2.trans (s.mono h))
  · by_contra! h
    exact c.1.not_ge (a.2.trans (s.mono h))

lemma slab_pos (s : Schedule (m+1) b w) {x} {i} (p : x ∈ R.slab b w i) :
    0 < R.V x := (s.lo i).trans_lt p.1

variable [MeasurableEq S]

lemma slab_meas (i : Fin (m+1)) : MeasurableSet (R.slab b w i) :=
  measurableSet_Ioc.preimage R.V_meas

lemma slab_law (s : Schedule (m+1) b w) (i : Fin (m+1))
    {B : Set (Cloud S)} (p : MeasurableSet B) :
    (iid F.law (m+1)).real (R.slab b w i ∩ R.keepN i ⁻¹' B) =
      b i / w * pointProb F.law i B := by
  have q := R.keepN_law i (s.lo i) (s.mono (Nat.le_succ _)) (s.hi _) p
  rw [show cut b w (i.val+1) - cut b w i = b i / w by
    rw [cut,cut,before_succ,add_div,add_sub_cancel_left]] at q
  exact q

lemma slab_full (s : Schedule (m+1) b w) : ∀ᵐ x ∂iid F.law (m+1), ∃ i, x ∈ R.slab b w i := by
  have p (i : Fin (m+1)) : (iid F.law (m+1)).real (R.slab b w i) = b i / w := by
    simpa [pointProb_univ] using R.slab_law s i MeasurableSet.univ
  have one : (iid F.law (m+1)).real (⋃ i, R.slab b w i) = 1 := by
    rw [measureReal_iUnion_fintype (R.simple s).disjoint R.slab_meas]
    simp only [p,← Finset.sum_div,s.sum,div_self s.pos.ne']
  rw [ae_iff,show {x | ¬∃ i, x ∈ R.slab b w i} = (⋃ i, R.slab b w i)ᶜ by ext; simp,
    ← measureReal_eq_zero_iff,measureReal_compl (MeasurableSet.iUnion R.slab_meas),one]
  simp [Measure.real]

def deliver (b : Counts.Seq) (w : ℝ) := patch (R.slab b w) R.keepN ∅

theorem deliver_law (s : Schedule (m+1) b w) : Delivers F.law w b (R.deliver b w) := by
  apply delivers_finite s.supp
  intro B p
  rw [deliver,patch_real (R.simple s) R.slab_meas R.keepN_meas _ (R.slab_full s) p,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [R.slab_law s i p,← mul_assoc,mul_div_cancel₀ _ s.pos.ne']

end Source

end Family
end Tori
end EquivariantThinning
