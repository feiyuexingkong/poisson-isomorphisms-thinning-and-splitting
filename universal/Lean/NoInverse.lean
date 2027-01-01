module

public import LocalCoding

@[expose] public section

/-!
# A common local factor cannot have a local inverse

The source laws need not be mutually singular. A discrepancy of a
single window suffices. Decoding at the reference law is required
only for that one observable.
-/
open MeasureTheory Filter Function
noncomputable section
namespace UniversalPoisson

variable {Ω I D T J : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
  [MeasurableSpace T] {μ ν : Measure Ω} [IsProbabilityMeasure ν]
  {X : ℕ → Ω → I} {Y : ℕ → T → J} {F : Ω → T}

namespace Windows
variable (W : Windows X ν)
include W

/-- Decoding one feature with a finite certificate transfers to the other law.
Only its output law needs to be absolutely continuous. -/
theorem decode_transfer (h : LocalAC X μ ν) (mF : Measurable F)
    (hF : Finitary X Y μ F) (ho : μ.map F ≪ ν.map F)
    {b : Ω → D} {g : T → D} (hb : ∀ᵐ x ∂μ, ReadsAt X b x)
    (hg : ∀ᵐ y ∂ν.map F, ReadsAt Y g y)
    (he : ∀ᵐ x ∂ν, g (F x) = b x) : ∀ᵐ x ∂μ, g (F x) = b x := by
  have hg' : ∀ᵐ x ∂μ, ReadsAt Y g (F x) :=
    ae_of_ae_map mF.aemeasurable (ho.ae_le hg)
  have hf : ∀ᵐ x ∂μ, ReadsAt X (g ∘ F) x := by
    filter_upwards [hg', hF] with x hx ha using hx.comp ha
  exact W.pair_transfer (p := Eq) h hf hb he

/-- If the feature laws differ, no such decoder exists, even at one source. -/
theorem no_feature [MeasurableSpace D] (h : LocalAC X μ ν) (mF : Measurable F)
    (hF : Finitary X Y μ F) (ho : μ.map F = ν.map F)
    {b : Ω → D} (hb : ∀ᵐ x ∂μ, ReadsAt X b x) (hd : μ.map b ≠ ν.map b)
    {g : T → D} (mg : Measurable g) (hg : ∀ᵐ y ∂ν.map F, ReadsAt Y g y)
    (he : ∀ᵐ x ∂ν, g (F x) = b x) : False := by
  have hac : μ.map F ≪ ν.map F := ho ▸ Measure.AbsolutelyContinuous.rfl
  have he' : g ∘ F =ᵐ[μ] b := W.decode_transfer h mF hF hac hb hg he
  apply hd
  calc
    μ.map b = μ.map (g ∘ F) := Measure.map_congr he'.symm
    _ = (μ.map F).map g := (Measure.map_map mg mF).symm
    _ = (ν.map F).map g := by rw [ho]
    _ = ν.map (g ∘ F) := Measure.map_map mg mF
    _ = ν.map b := Measure.map_congr he

/-- A measurable finitary left inverse at the reference law is enough
to force equality of the input laws if the windows separate points. -/
theorem no_inverse (h : LocalAC X μ ν) (mF : Measurable F) (hF : Finitary X Y μ F)
    (ho : μ.map F = ν.map F) (sep : ∀ x z, (∀ n, X n x = X n z) → x = z)
    (hd : μ ≠ ν) {G : T → Ω} (mG : Measurable G)
    (hg : Finitary Y X (ν.map F) G) (he : ∀ᵐ x ∂ν, G (F x) = x) : False := by
  have hac : μ.map F ≪ ν.map F := ho ▸ Measure.AbsolutelyContinuous.rfl
  have hh : ∀ᵐ x ∂μ, ∀ n, X n (G (F x)) = X n x := by
    apply ae_all_iff.mpr
    intro n
    exact W.decode_transfer (b := X n) (g := X n ∘ G) h mF hF hac
      (Eventually.of_forall fun _ => ⟨n,fun _ e => e⟩)
      (hg.mono fun _ h' => h' n) (he.mono fun _ e => congrArg (X n) e)
  have hs : G ∘ F =ᵐ[μ] id := hh.mono fun x ha => sep (G (F x)) x ha
  have ht : G ∘ F =ᵐ[ν] id := he
  apply hd
  calc
    μ = μ.map (G ∘ F) := by rw [Measure.map_congr hs, Measure.map_id]
    _ = (μ.map F).map G := (Measure.map_map mG mF).symm
    _ = (ν.map F).map G := by rw [ho]
    _ = ν.map (G ∘ F) := Measure.map_map mG mF
    _ = ν := by rw [Measure.map_congr ht, Measure.map_id]

end Windows
end UniversalPoisson
