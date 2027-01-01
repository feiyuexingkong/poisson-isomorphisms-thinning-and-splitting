module

public import ProductLocal

@[expose] public section

/-!
# Coding radii for the isomorphism, its inverse and the change of intensity
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}

abbrev InjectExtra (E : Type*) [MetricSpace E] := Config E → Config E × Config E
abbrev PackExtra (E : Type*) [MetricSpace E] := Config E × Config E → Config E

def readsSplit (o : E) (f : InjectExtra E) (X : Config E) (s R : ℝ) :=
  ∀ X', Agree o R X X' → Agree o s (f X).1 (f X').1 ∧ Agree o s (f X).2 (f X').2

def readsPack (o : E) (f : PackExtra E) (X : Config E × Config E) (s R : ℝ) :=
  ∀ X' : Config E × Config E, Agree o R X.1 X'.1 → Agree o R X.2 X'.2 → Agree o s (f X) (f X')

def reads (o : E) (f : Config E → Config E) (X : Config E) (s R : ℝ) :=
  ∀ X', Agree o R X X' → Agree o s (f X) (f X')

variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

namespace Layout
variable (p : Layout F r) [BorelSpace E] [ProperSpace E] [NoncompactSpace E] [Nonempty E]
  [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]
  (t : Pattern p) {μ ν : Measure (Config E)} [IsProbabilityMeasure ν]
  {a b : ℝ≥0} (geo : Geodesic E) (P : Poisson η a μ) (ha : 0 < a)
include t geo P ha

theorem both_radii (ν : Measure (Config E)) [IsProbabilityMeasure ν] :
    Certified S μ (readsSplit S.o (p.split ν)) ∧
    Certified S (μ.prod ν) (readsPack S.o (p.pack ν)) := by
  have := P.prob
  have R := p.reliable geo t P ha
  constructor
  · apply R.certify
    intro n X h s hs Y e
    have u : p.Lens X Y s n := ⟨p.enough h,by linarith,e.mono (by linarith)⟩
    exact u.split_local geo ν
  have w : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  apply (R.preimage w).certify
  intro n X h s hs Y e f
  have u : p.Lens X.1 Y.1 s n := ⟨p.enough h,by linarith,e.mono (by linarith)⟩
  exact u.pack_local geo ν (f.mono (by linarith))

def convertRate (μ ν : Measure (Config E)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :=
  p.pack μ ∘ Prod.swap ∘ p.split ν

theorem converted_radius [IsProbabilityMeasure μ] (Q : Poisson η b ν) (hb : 0 < b) :
    Certified S μ (reads S.o (p.convertRate μ ν)) := by
  have g := t.regular P ha alone_meas (p.alone_pos ha)
  have m := (p.split_iso ν P Q g).direct
  have n : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  have R := (p.reliable geo t P ha).inter
    ((p.reliable geo t Q hb).preimage (n.comp m))
  apply R.certify
  intro k X h s hs Y e
  have u : p.Lens X Y (5*k) k := ⟨p.enough h.1,le_rfl,e.mono (by linarith)⟩
  obtain ⟨h1,h2⟩ := u.split_local geo ν
  have v : p.Lens (p.split ν X).2 (p.split ν Y).2 s k :=
    ⟨p.enough h.2,by linarith,h2.mono (by linarith)⟩
  exact v.pack_local geo μ (h1.mono (by linarith))


end Layout
end Homogeneous
