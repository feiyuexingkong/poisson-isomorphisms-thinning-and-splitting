module

public import AllLow
public import PaymentLedger

@[expose] public section

/-!
# A disjoint allocation for every positive target count
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Large
open TV Counts CircleRows Bands Rounding

variable {I : Type*} [Fintype I] {a b : ℝ} {m n r j k d t : ℕ}

local notation "M" => Fintype.card I

def live (y : I → ℕ) := 0 < length y

theorem complete_ledger (w : Window M a b) (e : 2*k < M)
    (v : scale M a b ∈ Icc (k:ℝ) (k + innerWidth M a)) :
    ∃ f, Ledger a b (live (I := I)) (fun _ => True) f := by
  obtain ⟨t,h,u⟩ := w.block v
  have p : 3 ≤ M := by have := w.width; omega
  obtain ⟨T⟩ := make_tickets (I := I) w.card e
  obtain ⟨D⟩ := draw (I := I) p (w.requests h)
  obtain ⟨R⟩ := anchor I p
  let S (y : I → ℕ) := if high y then Pools.sources R y else Stock.low T D y
  refine collect S ?_ (fun _ _ _ _ => trivial) ?_
  · intro y hy
    unfold S
    split
    · exact Pools.large_payment R w (by assumption)
    exact Stock.low_payment T D w u hy (by assumption)
  intro y z q _ _ x c
  by_cases l : high y <;> by_cases m : high z <;> simp only [S,l,m,ite_true,ite_false] at x c
  · exact Pools.unique l m x c
  · exact (Stock.unused c (Pools.used l x)).elim
  · exact (Stock.unused x (Pools.used m c)).elim
  exact Stock.unique x c

end EquivariantThinning.Tori.Large
