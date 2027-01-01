module

public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-!
# Transfer under changes of the input law

A window is a measurable observation, for instance restriction of a
configuration to the ball of integral radius n. Agreement at a sufficient
window determines a readout for **all** completions of this input.
No measurability of the smallest sufficient radius is assumed.
-/

open MeasureTheory Filter Function Set

noncomputable section
namespace UniversalPoisson

variable {Ω I D T J : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
variable {μ ν : Measure Ω} {X : ℕ → Ω → I}

/-- Local constancy of one observable at the specified input. -/
def ReadsAt (X : ℕ → Ω → I) (f : Ω → D) (x : Ω) : Prop :=
  ∃ n, ∀ z, X n z = X n x → f z = f x

/-- Every bounded output restriction is read at a finite input window. -/
def Finitary (X : ℕ → Ω → I) (Y : ℕ → T → J) (μ : Measure Ω) (F : Ω → T) : Prop :=
  ∀ᵐ x ∂μ, ∀ n, ReadsAt X (Y n ∘ F) x

omit [MeasurableSpace Ω] [MeasurableSpace I] in
theorem ReadsAt.comp {Y : ℕ → T → J} {F : Ω → T} {g : T → D} {x : Ω}
    (hg : ReadsAt Y g (F x)) (hF : ∀ n, ReadsAt X (Y n ∘ F) x) :
    ReadsAt X (g ∘ F) x := by
  obtain ⟨k,hk⟩ := hg
  obtain ⟨n,hn⟩ := hF k
  exact ⟨n, fun z hz => hk (F z) (hn z hz)⟩

/-- A deterministic operation replacing the inside of a reference sample.
The law of the reference sample is unchanged by independent resampling.
For Poisson processes this is the independent increments property. -/
structure Windows (X : ℕ → Ω → I) (ν : Measure Ω) where
  cut : ∀ n, Measurable (X n)
  put : ℕ → I × Ω → Ω
  measurable_put : ∀ n, Measurable (put n)
  agree : ∀ n k, k ≤ n → ∀ x y, X k (put n (X n x, y)) = X k x
  resample : ∀ n, (((ν.map (X n)).prod ν).map (put n)) = ν

/-- Absolute continuity of restrictions only. -/
def LocalAC (X : ℕ → Ω → I) (μ ν : Measure Ω) : Prop :=
  ∀ n, μ.map (X n) ≪ ν.map (X n)

namespace Windows

variable (W : Windows X ν) [IsProbabilityMeasure ν]

/-- Insert a window from the new law into a reference sample. -/
def splice (n : ℕ) (z : Ω × Ω) := W.put n (X n z.1, z.2)

theorem splice_ac (h : LocalAC X μ ν) (n : ℕ) :
    QuasiMeasurePreserving (W.splice n) (μ.prod ν) ν := by
  have mx := (W.cut n).prodMap (measurable_id (α := Ω))
  refine ⟨((W.measurable_put n).comp mx).aemeasurable, ?_⟩
  change (μ.prod ν).map (W.put n ∘ Prod.map (X n) id) ≪ ν
  rw [← Measure.map_map (W.measurable_put n) mx,
    ← Measure.map_prod_map μ ν (W.cut n) measurable_id, Measure.map_id]
  have hp := (h n).prod (Measure.absolutelyContinuous_refl ν)
  have hm := hp.map (W.measurable_put n)
  rw [W.resample n] at hm
  exact hm

include W

/-- Transfer any almost sure property of a locally determined observable.
The reference input need not see finite windows for this observable. -/
theorem transfer {f : Ω → D} (h : LocalAC X μ ν)
    (hf : ∀ᵐ x ∂μ, ReadsAt X f x) {p : D → Prop}
    (hp : ∀ᵐ x ∂ν, p (f x)) : ∀ᵐ x ∂μ, p (f x) := by
  have hall : ∀ᵐ z ∂μ.prod ν, ∀ n, p (f (W.splice n z)) :=
    ae_all_iff.mpr fun n => (W.splice_ac h n).ae hp
  filter_upwards [hf, Measure.ae_ae_of_ae_prod hall] with x hx ha
  obtain ⟨y,hy⟩ := ha.exists
  obtain ⟨n,hn⟩ := hx
  rw [← hn (W.splice n (x,y)) (W.agree n n le_rfl x y)]
  exact hy n

/-- Two readouts can be tested jointly even with different windows. -/
theorem pair_transfer {f : Ω → D} {g : Ω → T} (h : LocalAC X μ ν)
    (hf : ∀ᵐ x ∂μ, ReadsAt X f x) (hg : ∀ᵐ x ∂μ, ReadsAt X g x)
    {p : D → T → Prop} (hp : ∀ᵐ x ∂ν, p (f x) (g x)) :
    ∀ᵐ x ∂μ, p (f x) (g x) := by
  have hall : ∀ᵐ z ∂μ.prod ν, ∀ n, p (f (W.splice n z)) (g (W.splice n z)) :=
    ae_all_iff.mpr fun n => (W.splice_ac h n).ae hp
  filter_upwards [hf, hg, Measure.ae_ae_of_ae_prod hall] with x hx hx' ha
  obtain ⟨y,hy⟩ := ha.exists
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hx'
  let n := max k l
  have ef := hk (W.splice n (x,y)) (W.agree n k (le_max_left k l) x y)
  have eg := hl (W.splice n (x,y)) (W.agree n l (le_max_right k l) x y)
  rw [← ef, ← eg]
  exact hy n

/-- Local joint absolute continuity of an input and an output window. -/
theorem joint_ac [MeasurableSpace T] [MeasurableSpace J]
    {Y : ℕ → T → J} {F : Ω → T} (mF : Measurable F)
    (mY : ∀ k, Measurable (Y k)) (h : LocalAC X μ ν)
    (hF : Finitary X Y μ F) (j k : ℕ) :
    μ.map (fun x => (X j x, Y k (F x))) ≪ ν.map (fun x => (X j x, Y k (F x))) := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs
  have mp : Measurable (fun x => (X j x, Y k (F x))) := (W.cut j).prodMk ((mY k).comp mF)
  rw [Measure.map_apply mp hs, Measure.map_apply mp hs]
  intro hp
  have hz : ∀ᵐ x ∂ν, (X j x, Y k (F x)) ∉ s := by
    rw [ae_iff]
    simp only [not_not]
    exact hp
  have ht := W.pair_transfer (p := fun a b => (a,b) ∉ s)
    (f := X j) (g := Y k ∘ F) h (Eventually.of_forall fun _ => ⟨j,fun _ e => e⟩)
    (hF.mono fun _ ha => ha k) hz
  rw [ae_iff] at ht
  simp only [not_not, comp_apply] at ht
  exact ht

end Windows
end UniversalPoisson
