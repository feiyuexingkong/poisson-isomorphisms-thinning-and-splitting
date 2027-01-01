module

public import PalmBridge

@[expose] public section

/-! # Radius one changes of marks commute with re-rooting in continuous time -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*}


open RenewalSymmetry.Palm RenewalSymmetry.Palm.Line

variable {B : Type*}

/-- A change of marks that sees the adjacent records and fixes every interval. -/
structure RadiusOne (s : E → ℝ) (t : B → ℝ) (φ : E → E) (ψ : B → B)
    (S : Set (Series E)) (f : Series E → Series B) : Prop where
  rolls : ∀ x ∈ S, ∀ n, roll n x ∈ S
  mirrors : ∀ x ∈ S, rev φ x ∈ S
  length : ∀ x ∈ S, ∀ i, t (f x i) = s (x i)
  fixed : ∀ a, s (φ a) = s a
  shift : ∀ x ∈ S, ∀ n, f (roll n x) = roll n (f x)
  reverse : ∀ x ∈ S, f (rev φ x) = rev ψ (f x)
  near : ∀ (x y : Series E) (i : ℤ), x (i-1) = y (i-1) → x i = y i →
    x (i+1) = y (i+1) → f x i = f y i

namespace RadiusOne
variable {s : E → ℝ} {t : B → ℝ} {φ : E → E} {ψ : B → B}
    {S : Set (Series E)} {f : Series E → Series B}
    (r : RadiusOne s t φ ψ S f)

/-- Carry the phase unchanged. -/
def lift (f : Series E → Series B) (p : State E) : State B := (f p.1,p.2)
def domain (s : E → ℝ) (S : Set (Series E)) : Set (State E) := {p | Valid s p ∧ p.1 ∈ S}

variable {x : Series E} {p : State E}
include r

lemma positions (hx : x ∈ S) (i : ℤ) : pos t (f x) i = pos s x i := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i _ ih => rw [pos_succ,pos_succ,ih,r.length x hx i]
  | pred i _ ih => rw [pos_pred,pos_pred,ih,r.length x hx (i-1)]

lemma target_good (hx : x ∈ S) (g : Good s x) : Good t (f x) := by
  unfold Good
  simp only [r.length x hx,r.positions hx]
  exact g

lemma points (hx : p.1 ∈ S) (i : ℤ) : point t (lift f p) i = point s p i := by
  simp only [point,lift,r.positions hx]

lemma centered (hx : p.1 ∈ S) : lift f (center s p) = center t (lift f p) := by
  have e : index t (lift f p) = index s p := by
    simp only [index,lift,r.positions hx]
  rw [Line.center,Line.center,e]
  simp only [change,lift,r.positions hx,r.shift p.1 hx]

lemma stable : Stable (view s φ) (domain s S) := by
  constructor
  · intro p hp a
    exact ⟨center_valid (p := (p.1,p.2+a)) hp.1.1,
      r.rolls p.1 hp.2 (index s (p.1,p.2+a))⟩
  · intro p hp
    exact ⟨reflect_valid hp.1.1 r.fixed,
      r.rolls _ (r.mirrors p.1 hp.2) (index s (Palm.Line.turn φ p))⟩

lemma moves (hp : p ∈ domain s S) (a : ℝ) :
    lift f (translate s a p) = translate t a (lift f p) :=
  r.centered (p := (p.1,p.2+a)) hp.2

lemma flips (hp : p ∈ domain s S) :
    lift f (reflect s φ p) = reflect t ψ (lift f p) := by
  rw [reflect,r.centered (p := Palm.Line.turn φ p) (r.mirrors _ hp.2)]
  simp only [reflect,lift,Palm.Line.turn,r.reverse p.1 hp.2]

/-- A complete input block enlarged by one interval on both sides suffices. -/
lemma trim {q : State E} {l u : ℤ} (hp : p ∈ domain s S) (hq : q ∈ domain s S)
    (b : Block s (l-1) (u+1) p q) : Block t l u (lift f p) (lift f q) := by
  constructor
  · intro i hi
    rw [r.points hp.2,r.points hq.2]
    exact b.1 i (by rw [mem_Icc] at hi ⊢;omega)
  intro i hi
  rw [mem_Ico] at hi
  exact r.near _ _ i (b.2 (i-1) (by rw [mem_Ico];omega))
    (b.2 i (by rw [mem_Ico];omega)) (b.2 (i+1) (by rw [mem_Ico];omega))

end RadiusOne

end RenewalSymmetry.Segment
