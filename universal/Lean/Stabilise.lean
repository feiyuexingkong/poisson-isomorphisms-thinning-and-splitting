module

public import LayerLaw

@[expose] public section

/-!
# Almost sure stabilization along exact splices

The centered-window definition of a finitary factor need not require
equivariance outside a conull set. In the transfer argument we only
need stabilization for the splices in a particular coupling.
-/

open MeasureTheory Filter Function Set
noncomputable section
namespace UniversalPoisson
namespace Windows

variable {Ω I D T : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
  {X : ℕ → Ω → I} {μ ν : Measure Ω} {W : Windows X ν}

/-- Along mixed samples, the local readout is eventually exactly right. -/
def Stable (W : Windows X ν) (μ : Measure Ω) (f : Ω → D) : Prop :=
  ∀ᵐ z ∂μ.prod ν, ∀ᶠ n in atTop, f (W.splice n z) = f z.1

theorem stable_of_reads (W : Windows X ν) {f : Ω → D}
    (h : ∀ᵐ x ∂μ, ReadsAt X f x) : W.Stable μ f := by
  have hf : ∀ᵐ z ∂μ.prod ν, ReadsAt X f z.1 := Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [hf] with z hz
  obtain ⟨k,hk⟩ := hz
  exact (eventually_ge_atTop k).mono fun n hn =>
    hk _ (W.agree n k hn z.1 z.2)

theorem Stable.eval {f : Ω → D} (hf : W.Stable μ f) (g : D → T) :
    W.Stable μ (g ∘ f) :=
  hf.mono fun _ h => h.mono fun _ e => congrArg g e

theorem Stable.pair {f : Ω → D} {g : Ω → T}
    (hf : W.Stable μ f) (hg : W.Stable μ g) :
    W.Stable μ (fun x => (f x, g x)) := by
  filter_upwards [hf,hg] with z hz hw
  exact (hz.and hw).mono fun _ h => Prod.ext h.1 h.2

variable [IsProbabilityMeasure ν]

theorem Stable.transfer {f : Ω → D} (hf : W.Stable μ f)
    (h : LocalAC X μ ν) {p : D → Prop} (hp : ∀ᵐ x ∂ν, p (f x)) :
    ∀ᵐ x ∂μ, p (f x) := by
  have hh : ∀ᵐ z ∂μ.prod ν, ∀ n, p (f (W.splice n z)) :=
    ae_all_iff.mpr fun n => (W.splice_ac h n).ae hp
  have hi : ∀ᵐ z ∂μ.prod ν, p (f z.1) := by
    filter_upwards [hf,hh] with z hz ha
    obtain ⟨n,hn⟩ := hz.exists
    rw [← hn]
    exact ha n
  exact (Measure.ae_ae_of_ae_prod hi).mono fun _ hx => hx.exists.choose_spec

theorem Stable.map_ac [MeasurableSpace D] {f : Ω → D}
    (hf : W.Stable μ f) (h : LocalAC X μ ν) (mf : Measurable f) :
    μ.map f ≪ ν.map f := by
  apply Measure.AbsolutelyContinuous.mk
  intro U hu
  rw [Measure.map_apply mf hu,Measure.map_apply mf hu]
  intro he
  have hp : ∀ᵐ x ∂ν, f x ∉ U := by
    rw [ae_iff]
    simp only [not_not]
    exact he
  have ht := hf.transfer (p := fun a => a ∉ U) h hp
  rw [ae_iff] at ht
  simp only [not_not] at ht
  exact ht

end Windows
end UniversalPoisson
