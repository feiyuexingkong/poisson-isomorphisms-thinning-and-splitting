module

public import PalmRebase

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


/-! Arbitrary-completion windows. No typicality is imposed on the
alternative input, even at intermediate stages of a composition. -/

structure View (X : Type*) where
  agree : ℕ → X → X → Prop
  shift : ℝ → X → X
  reflect : X → X

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {V : View X} {W : View Y} {U : View Z} {μ : Measure X} {ν : Measure Y} {κ : Measure Z}
  {f : X → Y} {g : Y → Z}

def View.sees (V : View X) (r : ℕ∞) (x y : X) : Prop :=
  if r = ⊤ then x = y else V.agree r.toNat x y

omit [MeasurableSpace X] in
lemma View.sees_coe (V : View X) (n : ℕ) (x y : X) :
    V.sees n x y ↔ V.agree n x y := by simp [sees]

omit [MeasurableSpace X] in
lemma View.sees_top (V : View X) (x y : X) :
    V.sees ⊤ x y ↔ x = y := by simp [sees]

structure Windows (V : View X) (W : View Y) (μ : Measure X) (f : X → Y)
    (r : ℕ → X → ℕ∞) : Prop where
  measurable : ∀ n, Measurable (r n)
  finite : ∀ n, ∀ᵐ x ∂μ, r n x ≠ ⊤
  determines : ∀ n x x', V.sees (r n x) x x' → W.agree n (f x) (f x')

def Local (V : View X) (W : View Y) (μ : Measure X) (f : X → Y) : Prop :=
  ∃ r, Windows V W μ f r

namespace Windows

variable {r : ℕ → X → ℕ∞} {s : ℕ → Y → ℕ∞}

def extend (r : ℕ → X → ℕ∞) (k : ℕ∞) (x : X) :=
  if k = ⊤ then ⊤ else r k.toNat x

omit [MeasurableSpace Y] in
lemma extend_meas (h : Windows V W μ f r) :
    Measurable (fun p : ℕ∞ × X => extend r p.1 p.2) := by
  apply measurable_from_prod_countable_right
  intro k
  by_cases hk : k = ⊤
  · simp [extend,hk]
  · simpa only [extend,hk,↓reduceIte] using h.measurable k.toNat

omit [MeasurableSpace Y] in
lemma determines_extended (h : Windows V W μ f r) (k : ℕ∞) (x x' : X)
    (hx : V.sees (extend r k x) x x') : W.sees k (f x) (f x') := by
  by_cases hk : k = ⊤
  · simp only [hk,extend,↓reduceIte,View.sees_top] at hx ⊢
    exact congrArg f hx
  · simp only [extend,hk,↓reduceIte] at hx
    simp only [View.sees,hk,↓reduceIte]
    exact h.determines _ _ _ hx

omit [MeasurableSpace Z] in
/-- The second stage chooses the first stage's output radius.
The completion's own windows are never used. -/
theorem compose (a : Windows V W μ f r) (b : Windows W U ν g s)
    (hf : MeasurePreserving f μ ν) :
    Windows V U μ (g ∘ f) (fun n x => extend r (s n (f x)) x) where
  measurable n := a.extend_meas.comp (((b.measurable n).comp hf.measurable).prodMk measurable_id)
  finite n := by
    filter_upwards [ae_all_iff.mpr a.finite,hf.quasiMeasurePreserving.ae (b.finite n)] with x hx hy
    simp only [extend, hy, ↓reduceIte]
    exact hx _
  determines n x x' h := b.determines n _ _ (a.determines_extended _ _ _ h)

end Windows

omit [MeasurableSpace Z] in
theorem Local.comp (b : Local W U ν g) (a : Local V W μ f) (hf : MeasurePreserving f μ ν) :
    Local V U μ (g ∘ f) := by
  obtain ⟨r,hr⟩ := a
  obtain ⟨s,hs⟩ := b
  exact ⟨_,hr.compose hs hf⟩

/-- Both families of isometries are quantified on one full-measure set,
including shifted reflections with arbitrary centers. -/
def Commutes (V : View X) (W : View Y) (f : X → Y) (x : X) : Prop :=
  (∀ t, f (V.shift t x) = W.shift t (f x)) ∧
  f (V.reflect x) = W.reflect (f x) ∧
  ∀ t, f (V.shift t (V.reflect x)) = W.shift t (W.reflect (f x))

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] in
lemma Commutes.comp {x : X} (b : Commutes W U g (f x)) (a : Commutes V W f x) :
    Commutes V U (g ∘ f) x := by
  simp only [Commutes,Function.comp_apply,a.1,a.2.1,a.2.2]
  exact b

/-- A finitary isomorphism with a simultaneous a.e. isometry law. -/
structure Iso (V : View X) (W : View Y) (μ : Measure X) (ν : Measure Y) where
  forward : X → Y
  backward : Y → X
  forward_mp : MeasurePreserving forward μ ν
  backward_mp : MeasurePreserving backward ν μ
  left_inv : ∀ᵐ x ∂μ, backward (forward x) = x
  right_inv : ∀ᵐ y ∂ν, forward (backward y) = y
  forward_local : Local V W μ forward
  backward_local : Local W V ν backward
  forward_commutes : ∀ᵐ x ∂μ, Commutes V W forward x
  backward_commutes : ∀ᵐ y ∂ν, Commutes W V backward y

namespace Iso

def Exact (a : Iso V W μ ν) : Prop :=
  (∀ x, Commutes V W a.forward x) ∧ (∀ y, Commutes W V a.backward y)

def symm (a : Iso V W μ ν) : Iso W V ν μ where
  forward := a.backward
  backward := a.forward
  forward_mp := a.backward_mp
  backward_mp := a.forward_mp
  left_inv := a.right_inv
  right_inv := a.left_inv
  forward_local := a.backward_local
  backward_local := a.forward_local
  forward_commutes := a.backward_commutes
  backward_commutes := a.forward_commutes

def trans (a : Iso V W μ ν) (b : Iso W U ν κ) : Iso V U μ κ where
  forward := b.forward ∘ a.forward
  backward := a.backward ∘ b.backward
  forward_mp := b.forward_mp.comp a.forward_mp
  backward_mp := a.backward_mp.comp b.backward_mp
  left_inv := by
    filter_upwards [a.left_inv,a.forward_mp.quasiMeasurePreserving.ae b.left_inv] with x hx hy
    simp only [Function.comp_apply,hy,hx]
  right_inv := by
    filter_upwards [b.right_inv,b.backward_mp.quasiMeasurePreserving.ae a.right_inv] with y hy hx
    simp only [Function.comp_apply,hx,hy]
  forward_local := b.forward_local.comp a.forward_local a.forward_mp
  backward_local := a.backward_local.comp b.backward_local b.backward_mp
  forward_commutes := by
    filter_upwards [a.forward_commutes,
      a.forward_mp.quasiMeasurePreserving.ae b.forward_commutes] with x hx hy
    exact hy.comp hx
  backward_commutes := by
    filter_upwards [b.backward_commutes,
      b.backward_mp.quasiMeasurePreserving.ae a.backward_commutes] with y hy hx
    exact hx.comp hy

lemma Exact.symm {a : Iso V W μ ν} (ha : a.Exact) : a.symm.Exact := ⟨ha.2,ha.1⟩

lemma Exact.trans {a : Iso V W μ ν} {b : Iso W U ν κ} (ha : a.Exact) (hb : b.Exact) :
    (a.trans b).Exact :=
  ⟨fun x => (hb.1 _).comp (ha.1 x),fun z => (ha.2 _).comp (hb.2 z)⟩

end Iso
end RenewalSymmetry.Palm
