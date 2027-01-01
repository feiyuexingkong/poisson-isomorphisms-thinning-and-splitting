module

public import Requests

@[expose] public section

/-!
# Only the active sites supply the requested uniform variates
-/

open MeasureTheory MeasurableSpace Set Filter Function
open UniversalPoisson.Codes FinitePoissonSplitting IIDCloud
open PoissonGroups PoissonGroups.Binary EquivariantThinning.Cube
open scoped ENNReal

noncomputable section
namespace Homogeneous
variable {E : Type*} [MeasurableSpace E]
variable {T H : Type*} [MeasurableSpace T] [MeasurableSpace H]
    {μ : Measure T} [IsProbabilityMeasure μ]
    {δ : Measure H} [IsProbabilityMeasure δ]
    {κ : Measure (Cloud E)} [IsProbabilityMeasure κ]
    {x : T → H} {c : T → ℕ → Cloud E}


variable [StandardBorelSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
    [NullSingletonClass ν]
    {u : Source E} {f : Cloud E → Cloud E} {j : Requests H}

lemma send_congr {g k : ℕ → ℝ} {z : ℕ → Address ℕ}
    (h : ∀ i, g (z i).1 = k (z i).1) :
    send g z = send k z := by
  funext i
  simp only [send,comp_apply,openSeeds,h i]

variable (R : Cloud E → Report E 2) (r : Detail ν ∅ 2 f R)
    (e : ∀ c, c ∈ u.V ↔ useful (R c).1)

omit [StandardBorelSpace E] [IsProbabilityMeasure ν] [NullSingletonClass ν] in
lemma signals (e : ∀ c, c ∈ u.V ↔ useful (R c).1) (L : ℕ → Cloud E) :
    visible (compileReports R L) = lights u L := by
  classical
  ext i
  by_cases h : L i ∈ u.V
  · simp only [visible,lights,compileReports,comp_apply,h,(e _).mp h,↓reduceIte]
  simp only [visible,lights,compileReports,comp_apply,h,mt (e _).mpr h,↓reduceIte]

include r e

omit [MeasurableSpace H] in
lemma report_actual {d : H} {L : ℕ → Cloud E}
    (g : ∀ c ∈ u.V, (R c).2.1 = u.seed c) (v : Valid u (request j u d L) L) :
    outputs j (d,compileReports R L) = ((d,f ∘ L),issued j u d L) := by
  unfold outputs
  rw [signals R e]
  refine Prod.ext (Prod.ext rfl (funext fun i => r.actual (L i))) ?_
  dsimp only
  unfold issued request
  apply send_congr
  exact fun i => g _ (v.2 i)

omit [MeasurableSpace H] in
lemma report_fresh {d : H} {L : ℕ → Cloud E}
    (v : Valid u (request j u d L) L) (w : ℕ → ℝ) :
    outputs j (d,reroll ν (observed (compileReports R L),w)) =
      ((d,f ∘ L),send w (request j u d L)) := by
  have h : visible (reroll ν (observed (compileReports R L),w)) = lights u L :=
    signals R e L
  unfold outputs
  rw [h]
  refine Prod.ext (Prod.ext rfl (funext fun i => r.actual (L i))) ?_
  dsimp only
  unfold request
  apply send_congr
  intro i
  let k := (request j u d L i).1
  obtain ⟨hn,_,hm⟩ := (e _).mp (v.2 i)
  change 2 < (R (L k)).1.2.1 at hn
  change (R (L k)).1.1.card < (R (L k)).1.2.1 at hm
  change (rebuild ν ((R (L k)).1,w k)).2.1 = w k
  simp only [rebuild,hm,hn.not_ge,↓reduceIte]

end Homogeneous
