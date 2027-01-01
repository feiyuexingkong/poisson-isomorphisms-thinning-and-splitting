module

public import RationalStar

@[expose] public section

/-!
# Checking arbitrary binary rational weights
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
open TV Counts

namespace StarData

variable {K : Type*} [Fintype K] (D : StarData K)

namespace Encoding

variable {D} (e : D.Encoding)

lemma common_width (width : Idx K → ℕ) (p : ∀ i, e.den i < 2 ^ width i) :
    e.integer.fits ((∑ i, width i) + 1) := by
  apply e.integer.fits_of_den
  rw [e.den_integer,pow_succ]
  have q : e.denom ≤ 2 ^ ∑ i, width i := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun i _ => (p i).le)
  have a := e.denom_pos
  omega

theorem certificate [Nonempty K] (c : 1/3 ≤ D.c) :
    Universal D.model.law D.model.G ↔ ∃ mask, e.integer.verify mask = true := by
  have p : 1/3 ≤ e.integer.data.c := by rwa [e.data_integer]
  have t := e.integer.verifier (e.integer.large_iff.mp p)
  rwa [e.data_integer] at t

end Encoding

end StarData
end Tori
end EquivariantThinning
