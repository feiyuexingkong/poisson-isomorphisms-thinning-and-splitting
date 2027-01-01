module

public import MatchingScale

@[expose] public section

/-!
# Symmetric densities for randomized deletion on three labels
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

/-- k(x,y,z)/3 is the probability of deleting x in a triple whose
other labels are y,z. Symmetry removes the order of the survivor pair.
The last identity says that the ordered survivor pair has product law. -/
structure TripleKernel (k : I → I → I → ℝ) : Prop where
  sym : ∀ x y z, k x y z = k x z y
  pos : ∀ x y z, 0 ≤ k x y z
  sum : ∀ x y z, k x y z + k y z x + k z x y = 3
  allowed : ∀ x y z, F.edge x y → F.edge x z → k x y z = 0
  output : ∀ y z, ∑ x, F.w x * k x y z = 1

/-- A randomized rule need not be exchangeable. The three arrays
specify deletion probabilities in the original positions. -/
structure RandomTriple (I : Type*) where
  first : I → I → I → ℝ
  second : I → I → I → ℝ
  third : I → I → I → ℝ

def survivorRatio (p : RandomTriple I) (x y z : I) :=
  p.first x y z + p.second z x y + p.third y z x

def pairColumn (p : RandomTriple I) (y z : I) :=
  ∑ x, F.w x * F.w y * F.w z * survivorRatio p x y z

/-- Survivors are read in cyclic order after the deleted index.
Adding both orders computes the unordered mass, counting diagonal
pairs twice on both sides. -/
structure Valid (p : RandomTriple I) : Prop where
  first : ∀ x y z, 0 ≤ p.first x y z
  second : ∀ x y z, 0 ≤ p.second x y z
  third : ∀ x y z, 0 ≤ p.third x y z
  total : ∀ x y z, p.first x y z + p.second x y z + p.third x y z = 1
  legalFirst : ∀ x y z, F.edge x y → F.edge x z → p.first x y z = 0
  legalSecond : ∀ x y z, F.edge y z → F.edge y x → p.second x y z = 0
  legalThird : ∀ x y z, F.edge z x → F.edge z y → p.third x y z = 0
  unordered : ∀ y z, F.pairColumn p y z + F.pairColumn p z y = 2 * F.w y * F.w z

def TripleRule := ∃ p, F.Valid p

def averaged (p : RandomTriple I) (x y z : I) :=
  (survivorRatio p x y z + survivorRatio p x z y)/2

def randomOf (k : I → I → I → ℝ) : RandomTriple I :=
  ⟨fun x y z => k x y z / 3,fun x y z => k y z x / 3,fun x y z => k z x y / 3⟩

end Family
end Tori
end EquivariantThinning
