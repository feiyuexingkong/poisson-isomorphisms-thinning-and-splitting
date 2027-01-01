module

public import CodeTape

@[expose] public section

/-! # Simultaneous inverse and symmetry on invariant full sets -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open RenewalSymmetry.Palm.Line UniversalPoisson.Codes

namespace Compression

variable {μ : Measure E} {s : E → ℝ} {φ : E → E}
variable (c : Compression μ s)

/-- Both local encodings must round-trip, so changing orientation or moving
the origin never requires discarding a new null set. -/
def Regular (φ : E → E) (x : Series E) :=
  Untied s x ∧ ∀ i, c.read (c.pack (x i)) = x i ∧
    c.read (c.pack (φ (x i))) = φ (x i)

def Complete (φ : E → E) (y : Series (ℝ × ℝ)) :=
  c.Regular φ (c.unzip φ y) ∧ c.zip φ (c.unzip φ y) = y

variable {c}

lemma Regular.roll {x : Series E} (r : c.Regular φ x) (n : ℤ) :
    c.Regular φ (Palm.Line.roll n x) := by
  refine ⟨fun i => ?_,fun i => r.2 (n+i)⟩
  simpa only [Palm.Line.roll,add_assoc,add_sub_assoc] using r.1 (n+i)

lemma Regular.mirror {x : Series E} (r : c.Regular φ x)
    (h : ∀ a, s (φ a) = s a) (inv : Involutive φ) :
    c.Regular φ (Segment.mirror φ x) := by
  constructor
  · intro i
    simp only [Segment.mirror,h,show -(i+1)-1 = -i-1-1 by omega,
      show -(i-1)-1 = -i-1+1 by omega]
    exact (r.1 (-i-1)).symm
  intro i
  refine ⟨(r.2 (-i-1)).2,?_⟩
  simp only [Segment.mirror,inv _]
  exact (r.2 (-i-1)).1

lemma Regular.unzip_zip {x : Series E} (r : c.Regular φ x)
    (h : ∀ a, s (φ a) = s a) (inv : Involutive φ) :
    c.unzip φ (c.zip φ x) = x := by
  have t : c.read ∘ c.zip φ x = orient s φ x := by
    funext i
    simp only [zip,comp_apply,orient]
    split
    · exact (r.2 i).2
    exact (r.2 i).1
  rw [unzip,t,orient_twice h inv x]

lemma Regular.complete {x : Series E} (r : c.Regular φ x)
    (h : ∀ a, s (φ a) = s a) (inv : Involutive φ) :
    c.Complete φ (c.zip φ x) := by
  rw [Complete,r.unzip_zip h inv]
  exact ⟨r,rfl⟩

lemma Complete.roll {y : Series (ℝ × ℝ)} (r : c.Complete φ y) (n : ℤ) :
    c.Complete φ (Palm.Line.roll n y) := by
  rw [Complete,c.unzip_roll,c.zip_roll,r.2]
  exact ⟨r.1.roll n,rfl⟩

lemma Complete.length {y : Series (ℝ × ℝ)} (r : c.Complete φ y)
    (h : ∀ a, s (φ a) = s a) (i : ℤ) : s (c.unzip φ y i) = (y i).1 := by
  have e := c.zip_len h (c.unzip φ y) i
  rw [r.2] at e
  exact e.symm

lemma Complete.unzip_mirror {y : Series (ℝ × ℝ)} (r : c.Complete φ y)
    (h : ∀ a, s (φ a) = s a) (inv : Involutive φ) :
    c.unzip φ (Segment.mirror id y) = Segment.mirror φ (c.unzip φ y) := by
  have q := (r.1.mirror h inv).unzip_zip h inv
  rw [c.zip_mirror h inv r.1.1,r.2] at q
  exact q

lemma Complete.mirror {y : Series (ℝ × ℝ)} (r : c.Complete φ y)
    (h : ∀ a, s (φ a) = s a) (inv : Involutive φ) :
    c.Complete φ (Segment.mirror id y) := by
  rw [Complete,r.unzip_mirror h inv,c.zip_mirror h inv r.1.1,r.2]
  exact ⟨r.1.mirror h inv,rfl⟩

end Compression

end RenewalSymmetry.Segment
