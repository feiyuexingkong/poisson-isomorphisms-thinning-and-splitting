module

public import PalmRadii

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {V : View X} {W : View Y} {μ : Measure X} {ν : Measure Y}
  {S : Set X} {f : X → Y}

theorem On.bridge_of_injective [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace.CountablySeparated Y]
    (a : On V W μ ν f S) (hi : InjOn f S)
    (loc : ∀ g : Y → X, Measurable g → (∀ x ∈ S, g (f x) = x) → LocalOn W V (f '' S) g) :
    Nonempty (Bridge V W μ ν) := by
  have := a.meas.standardBorel
  have mv : Measurable (Subtype.val : S → X) := measurable_subtypeVal
  obtain ⟨g,mg,eg⟩ := Completion.factor (a.mp.measurable.comp mv) mv
    (fun x y e => hi x.2 y.2 e)
  have inv (x : X) (hx : x ∈ S) : g (f x) = x := (congrFun eg ⟨x,hx⟩).symm
  have leftInv : ∀ᵐ x ∂μ, g (f x) = x := a.full.mono inv
  have mp : MeasurePreserving g ν μ := by
    refine ⟨mg,?_⟩
    rw [← a.mp.map_eq,Measure.map_map mg a.mp.measurable]
    exact (Measure.map_congr (show g ∘ f =ᵐ[μ] id from leftInv)).trans Measure.map_id
  have mb : MeasurableSet (f '' S) := a.meas.image_of_measurable_injOn a.mp.measurable hi
  have full : ∀ᵐ y ∂ν, y ∈ f '' S := by
    rw [← a.mp.map_eq]
    exact (ae_map_iff a.mp.measurable.aemeasurable mb).mpr
      (a.full.mono fun x hx => ⟨x,hx,rfl⟩)
  refine ⟨⟨f,g,S,f '' S,a,⟨mp,mb,full,?_,?_,?_,loc g mg inv⟩,leftInv,?_⟩⟩
  · constructor
    · rintro _ ⟨x,hx,rfl⟩ t
      exact ⟨V.shift t x,a.stable.1 x hx t,a.moves x hx t⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨V.reflect x,a.stable.2 x hx,a.flips x hx⟩
  · rintro _ ⟨x,hx,rfl⟩ t
    rw [← a.moves x hx t,inv _ (a.stable.1 x hx t),inv x hx]
  · rintro _ ⟨x,hx,rfl⟩
    rw [← a.flips x hx,inv _ (a.stable.2 x hx),inv x hx]
  · filter_upwards [full] with y hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [inv x hx]

namespace Line

open RenewalSymmetry.Segment (Piece duration)

variable {A : Type*} {len : A → ℝ} {E : Set (Series A)}
  {p q : State (Piece A)} {d : ℕ}

theorem expand_inj (test : FiniteTest E d) : InjOn (expand len) (Admitted len E) := by
  intro p hp q hq he
  have b (l r : ℤ) (hl : l ≤ 0) (hr : 0 < r) : Block (duration len) l r p q :=
    compress_block test hp hq hl hr (by rw [he];exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩)
  apply Prod.ext
  · funext j
    exact (b (min j 0) (max j 0 + 1) (by omega) (by omega)).2 j ⟨by omega,by omega⟩
  · simpa [point] using (b 0 1 le_rfl (by decide)).1 0 ⟨le_rfl,by decide⟩

end Line
end RenewalSymmetry.Palm
