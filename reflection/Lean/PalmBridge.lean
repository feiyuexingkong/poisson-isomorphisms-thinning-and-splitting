module

public import PalmBlocks

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


variable {X Y Z : Type*} {V : View X} {W : View Y} {U : View Z}

def Stable (V : View X) (S : Set X) : Prop :=
  (∀ x ∈ S, ∀ t, V.shift t x ∈ S) ∧ (∀ x ∈ S, V.reflect x ∈ S)

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A measurable finite input radius. On the designated set every completion
in that set must work. Completion.extend handles all other inputs. -/
def LocalOn (V : View X) (W : View Y) (S : Set X) (f : X → Y) : Prop :=
  ∃ r : ℕ → X → ℕ, (∀ n, Measurable (r n)) ∧
    ∀ n, ∀ x ∈ S, ∀ y ∈ S, V.agree (r n x) x y → W.agree n (f x) (f y)

/-- One direction of a coding on an invariant set of full measure. -/
structure On (V : View X) (W : View Y) (μ : Measure X) (ν : Measure Y)
    (f : X → Y) (S : Set X) : Prop where
  mp : MeasurePreserving f μ ν
  meas : MeasurableSet S
  full : ∀ᵐ x ∂μ, x ∈ S
  stable : Stable V S
  moves : ∀ x ∈ S, ∀ t, f (V.shift t x) = W.shift t (f x)
  flips : ∀ x ∈ S, f (V.reflect x) = W.reflect (f x)
  localOn : LocalOn V W S f

structure Bridge (V : View X) (W : View Y) (μ : Measure X) (ν : Measure Y) where
  forward : X → Y
  backward : Y → X
  source : Set X
  target : Set Y
  direct : On V W μ ν forward source
  inverse : On W V ν μ backward target
  left_inv : ∀ᵐ x ∂μ, backward (forward x) = x
  right_inv : ∀ᵐ y ∂ν, forward (backward y) = y

variable {μ : Measure X} {ν : Measure Y} {κ : Measure Z}
  {S : Set X} {T : Set Y} {f : X → Y} {g : Y → Z}

omit [MeasurableSpace Y] in
lemma LocalOn.of_certificates {C : ℕ → ℕ → Set X}
    (mc : ∀ n k, MeasurableSet (C n k)) (ms : MeasurableSet S)
    (cov : ∀ n, ∀ x ∈ S, ∃ k, x ∈ C n k)
    (h : ∀ n k, ∀ x ∈ C n k, ∀ y ∈ S, V.agree k x y → W.agree n (f x) (f y)) :
    LocalOn V W S f := by
  classical
  have ex (n : ℕ) (x : X) : ∃ k, x ∈ C n k ∨ x ∉ S := by
    by_cases hx : x ∈ S
    · obtain ⟨k,hk⟩ := cov n x hx
      exact ⟨k,Or.inl hk⟩
    · exact ⟨0,Or.inr hx⟩
  exact ⟨fun n x => Nat.find (ex n x),
    fun n => measurable_find (ex n) fun k => (mc n k).union ms.compl,
    fun n x hx => h n _ x ((Nat.find_spec (ex n x)).resolve_right (fun hn => hn hx))⟩

theorem On.comp (b : On W U ν κ g T) (a : On V W μ ν f S) :
    On V U μ κ (g ∘ f) (S ∩ f ⁻¹' T) where
  mp := b.mp.comp a.mp
  meas := a.meas.inter (a.mp.measurable b.meas)
  full := a.full.and (a.mp.quasiMeasurePreserving.ae b.full)
  stable := by
    constructor
    · intro x hx t
      exact ⟨a.stable.1 x hx.1 t,by rw [mem_preimage,a.moves x hx.1];exact b.stable.1 _ hx.2 t⟩
    · intro x hx
      exact ⟨a.stable.2 x hx.1,by rw [mem_preimage,a.flips x hx.1];exact b.stable.2 _ hx.2⟩
  moves := by
    intro x hx t
    simp only [Function.comp_apply,a.moves x hx.1,b.moves _ hx.2]
  flips := by
    intro x hx
    simp only [Function.comp_apply,a.flips x hx.1,b.flips _ hx.2]
  localOn := by
    obtain ⟨r,mr,hr⟩ := a.localOn
    obtain ⟨s,ms,hs⟩ := b.localOn
    have m : Measurable (fun p : ℕ × X => r p.1 p.2) :=
      measurable_from_prod_countable_right mr
    exact ⟨fun n x => r (s n (f x)) x,
      fun n => m.comp (((ms n).comp a.mp.measurable).prodMk measurable_id),
      fun n x hx y hy e => hs n _ hx.2 _ hy.2 (hr _ _ hx.1 _ hy.1 e)⟩

namespace Bridge

def symm (a : Bridge V W μ ν) : Bridge W V ν μ where
  forward := a.backward
  backward := a.forward
  source := a.target
  target := a.source
  direct := a.inverse
  inverse := a.direct
  left_inv := a.right_inv
  right_inv := a.left_inv

def trans (a : Bridge V W μ ν) (b : Bridge W U ν κ) : Bridge V U μ κ where
  forward := b.forward ∘ a.forward
  backward := a.backward ∘ b.backward
  source := a.source ∩ a.forward ⁻¹' b.source
  target := b.target ∩ b.backward ⁻¹' a.target
  direct := b.direct.comp a.direct
  inverse := a.inverse.comp b.inverse
  left_inv := by
    filter_upwards [a.left_inv,a.direct.mp.quasiMeasurePreserving.ae b.left_inv] with x hx hy
    simp only [Function.comp_apply,hy,hx]
  right_inv := by
    filter_upwards [b.right_inv,b.inverse.mp.quasiMeasurePreserving.ae a.right_inv] with y hy hx
    simp only [Function.comp_apply,hx,hy]

end Bridge
end RenewalSymmetry.Palm
