module

public import SeedHeight
public import FiberIso

@[expose] public section

/-!
# The maps between a public description and its mark arrays
-/
open MeasureTheory Set Function Filter
noncomputable section
namespace UniversalPoisson.Tree
open Forest

variable {X H I : Type*} [MeasurableSpace X] [MeasurableSpace H]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure H} [IsProbabilityMeasure ν]
    [Countable I]

abbrev Public (H I : Type*) := H × (I → ℝ)
abbrev Marked (H I : Type*) := Public H I × (I × ℕ → ℝ)

def openMarks (x : Public H I) : Marked H I :=
  ((x.1,(expose x.2).1),(expose x.2).2)

def closeMarks (x : Marked H I) : Public H I := (x.1.1,hide (x.1.2,x.2))

theorem openMarks_iso (ν : Measure H) [IsProbabilityMeasure ν] (I : Type*) [Countable I] :
    IsoAt (ν.prod (seeds I)) ((ν.prod (seeds I)).prod (seeds (I × ℕ)))
      openMarks :=
  (IsoAt.unassoc _ _ _).comp ((IsoAt.identity ν).prod (expose_iso I))

theorem closeMarks_iso (ν : Measure H) [IsProbabilityMeasure ν] (I : Type*) [Countable I] :
    IsoAt ((ν.prod (seeds I)).prod (seeds (I × ℕ))) (ν.prod (seeds I))
      closeMarks :=
  ((IsoAt.identity ν).prod (hide_iso I)).comp (IsoAt.assoc _ _ _)

def beforeTree (read : X → Public H I) (p : X × X) :
    Public H I × X × (I × ℕ → ℝ) :=
  ((openMarks (read p.2)).1,p.1,(openMarks (read p.2)).2)

def afterTree (back : Public H I → X) (p : Marked H I) : X := back (closeMarks p)

def absorb (read : X → Public H I) (back : Public H I → X)
    (tree : Public H I × X × (I × ℕ → ℝ) → (I × ℕ → ℝ)) : X × X → X :=
  afterTree back ∘ keepFirst tree ∘ beforeTree read

theorem absorb_iso {ρ : Measure X} [IsProbabilityMeasure ρ]
    {read : X → Public H I} (h : IsoAt ρ (ν.prod (seeds I)) read)
    {back : Public H I → X} (g : IsoAt (ν.prod (seeds I)) ρ back)
    {tree : Public H I × X × (I × ℕ → ℝ) → (I × ℕ → ℝ)}
    (q : IsoAt ((ν.prod (seeds I)).prod (μ.prod (seeds (I × ℕ))))
      ((ν.prod (seeds I)).prod (seeds (I × ℕ))) (keepFirst tree)) :
    IsoAt (μ.prod ρ) ρ (absorb read back tree) := by
  have b : IsoAt (μ.prod ρ) ((ν.prod (seeds I)).prod (μ.prod (seeds (I × ℕ))))
      (beforeTree read) :=
    (IsoAt.rotate _ _ _).comp ((IsoAt.identity μ).prod ((openMarks_iso ν I).comp h))
  exact (g.comp (closeMarks_iso ν I)).comp (q.comp b)

def adjoin (read : X → Public H I) (back : Public H I → X)
    (unpack : Public H I → H × X × (I → ℝ)) (x : X) : X × X :=
  let z := unpack (read x)
  (back (z.1,z.2.2),z.2.1)

omit [Countable I] [IsProbabilityMeasure μ] in
theorem adjoin_iso {ρ : Measure X} [IsProbabilityMeasure ρ]
    {read : X → Public H I} (h : IsoAt μ (ν.prod (seeds I)) read)
    {back : Public H I → X} (g : IsoAt (ν.prod (seeds I)) μ back)
    {unpack : Public H I → H × X × (I → ℝ)}
    (u : IsoAt (ν.prod (seeds I)) (ν.prod (ρ.prod (seeds I))) unpack) :
    IsoAt μ (μ.prod ρ) (adjoin read back unpack) :=
  ((g.prod (IsoAt.identity ρ)).comp (IsoAt.unassoc ν (seeds I) ρ)).comp
    (((IsoAt.identity ν).prod (IsoAt.swap ρ (seeds I))).comp (u.comp h))

end UniversalPoisson.Tree
