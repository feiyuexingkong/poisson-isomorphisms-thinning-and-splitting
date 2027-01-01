module

public import FundedSupports
public import RowPayments

@[expose] public section

/-!
# Exact high-output payments at all rates of growth
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

local notation "M" => Fintype.card I

namespace Pools
variable (R : Anchor I) {y : I → ℕ}

theorem large_payment (w : Window M a b) (h : high y) :
    Payment a y (CircleRows.weight b y) (sources R y) := by
  by_cases k : 2*(length y + 2) ≤ M
  · obtain ⟨f,u,r⟩ := bonus_exists R w h k
    let g t := extend y (f t)
    have m : Function.Injective g := by
      intro s t e
      exact u ((extend_support (r s).grows).symm.trans
        ((congrArg support e).trans (extend_support (r t).grows)))
    have e (t) : CircleRows.weight a (g t) = unit a y := by
      unfold g
      rw [CircleRows.weight,extend_len (r t).grows (r t).size,extend_denom,unit]
    have p := Payment.whole w.pos.le g m e (fun t => extend_projects y (f t))
    have q := leftover R w k
    have j := Payment.cut (main_member R h) (show main R y = _ from rfl) q.1 q.2
    have l : Disjoint (range g) {main R y} := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨t,rfl⟩ s
      exact (r t).not_main h (show g t = main R y from s).symm
    have d := p.add j l
    rw [add_comm,sub_add_cancel] at d
    refine d.widen ?_
    rintro z (⟨t,rfl⟩|s)
    · exact Or.inr ⟨f t,r t,rfl⟩
    exact Or.inl s
  exact (Payment.cut (main_member R h) (show main R y = _ from rfl) (weight_nonneg w.lo y)
    (only_main R w (not_le.mp k))).widen fun _ e => Or.inl e

end Pools

end EquivariantThinning.Tori.Large
