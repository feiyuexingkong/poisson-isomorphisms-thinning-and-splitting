module

public import TripleCycle
public import TripleBalance
public import TripleTable

@[expose] public section

/-!
# The matching inequalities supply the required label table
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Flow TV

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

variable {F}

theorem Matching.triple_kernel (m : F.Matching) (a : F.FullTest) : F.TripleKernel F.cycle :=
  ⟨F.cycle_sym,m.cycle_pos a,m.cycle_sum,m.cycle_allowed,m.cycle_output a⟩

theorem Matching.triple_rule (m : F.Matching) (a : F.FullTest) : F.TripleRule :=
  F.triple_iff.mpr ⟨_,m.triple_kernel a⟩

end Family
end Tori
end EquivariantThinning
