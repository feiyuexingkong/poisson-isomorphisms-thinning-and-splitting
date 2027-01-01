module

public import PairDestination
public import PricePairs

@[expose] public section

/-!
# Realizing every fractional rate by a deterministic angular threshold
-/
open Set Filter MeasureTheory IIDCloud
open scoped Classical ENNReal
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open TV Pair

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable {F : Family I S} {a : I → I → ℝ}

def winner (F : Family I S) (a : I → I → ℝ) :=
  {p : S × S | if F.edge (F.label p.1) (F.label p.2)
    then a (F.label p.1) (F.label p.2) = 1 else F.angle p < a (F.label p.1) (F.label p.2)}

lemma winner_meas (F : Family I S) (a : I → I → ℝ) : MeasurableSet (F.winner a) := by
  let W (i j : I) := {p | if F.edge i j then a i j = 1 else F.angle p < a i j}
  have m (i j : I) : MeasurableSet (W i j) := by
    by_cases e : F.edge i j
    · by_cases h : a i j = 1 <;> simp [W,e,h]
    · simpa [W,e] using measurableSet_lt F.measurable (measurable_const (a := a i j))
  have eq : F.winner a = ⋃ i, ⋃ j,
      ({x | F.label x = i} ×ˢ {y | F.label y = j}) ∩ W i j := by
    ext p
    simp [winner,W,and_assoc]
  rw [eq]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    ((F.fibre i).prod (F.fibre j)).inter (m i j)

lemma Rates.admissible (h : F.Rates a) : Admissible F.G (F.winner a) := by
  refine ⟨F.winner_meas a,?_,?_⟩
  · intro g hg x y
    simp only [winner,mem_ofPred_eq,F.stable g hg,F.invariant g hg]
  · intro x y b c
    have l := h.bound (F.label x) (F.label y)
    by_cases e : F.edge (F.label x) (F.label y)
    · simp only [winner,mem_ofPred_eq,e,F.symm e,ite_true] at b c
      linarith only [l,b,c]
    · have ne := mt F.symm e
      simp only [winner,mem_ofPred_eq,e,ne,ite_false] at b c
      linarith only [l,b,c,F.opposite x y e]

lemma Rates.section_mass (h : F.Rates a) {x : S} {i : I} (hx : F.label x = i) (j : I) :
    (F.comp j).real (Prod.mk x ⁻¹' F.winner a) = a i j := by
  have eq : Prod.mk x ⁻¹' F.winner a =ᵐ[F.comp j]
      {y | if F.edge i j then a i j = 1 else F.angle (x,y) < a i j} := by
    filter_upwards [F.support j] with y hy
    simp only [winner,mem_preimage,mem_ofPred_eq,hx,hy]
  rw [measureReal_congr eq]
  by_cases e : F.edge i j
  · rcases h.rigid i j e with b|b <;> simp [e,b,Measure.real]
  · simpa [e] using F.uniform x j (by rw [hx]; exact e) (a i j)
      ⟨h.nonneg i j,h.le_one i j⟩

lemma Rates.rectangle (h : F.Rates a) (i j : I) {A : Set S} (m : MeasurableSet A) :
    ((F.comp i).prod (F.comp j)).real (F.winner a ∩ Prod.fst ⁻¹' A) =
      a i j * (F.comp i).real A := by
  have g : (fun x => (F.comp j) (Prod.mk x ⁻¹' (F.winner a ∩ Prod.fst ⁻¹' A))) =ᵐ[F.comp i]
      A.indicator (fun _ => ENNReal.ofReal (a i j)) := by
    filter_upwards [F.support i] with x hx
    by_cases b : x ∈ A
    · have e : Prod.mk x ⁻¹' (F.winner a ∩ Prod.fst ⁻¹' A) = Prod.mk x ⁻¹' F.winner a := by
        ext y; simp [b]
      rw [e,Set.indicator_of_mem b,← h.section_mass hx j,measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have e : Prod.mk x ⁻¹' (F.winner a ∩ Prod.fst ⁻¹' A) = ∅ := by ext y; simp [b]
      rw [e,Set.indicator_of_notMem b,measure_empty]
  rw [measureReal_def,Measure.prod_apply ((F.winner_meas a).inter (m.preimage measurable_fst)),
    lintegral_congr_ae g,lintegral_indicator m,lintegral_const,Measure.restrict_apply_univ,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (h.nonneg i j)]
  rfl

lemma Rates.first (h : F.Rates a) {A : Set S} (m : MeasurableSet A) :
    2 * firstMass F.law (F.winner a) A = ∑ i, F.amount a i * (F.comp i).real A := by
  rw [firstMass,F.pair_real ((F.winner_meas a).inter (m.preimage measurable_fst)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [amount,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [h.rectangle _ _ m]; ring

lemma Rates.output [StandardBorelSpace S] (h : F.Rates a) :
    PairOutput F.G (Pair.select (F.winner a)) := pick_limited h.admissible

lemma Rates.mass [StandardBorelSpace S] (h : F.Rates a)
    {B : Set (Cloud S)} (m : MeasurableSet B) (no : (∅ : Cloud S) ∉ B) :
    TV.mass F.law (Pair.select (F.winner a)) B =
      ∑ i, F.amount a i * (F.comp i).real (single ⁻¹' B) := by
  let C := F.winner a
  have eq : pick C ⁻¹' B = pick C ⁻¹' B ∩ covered C := by
    ext p
    by_cases hp : p ∈ covered C
    · simp [hp]
    · have a := not_or.mp hp
      have e : pick C p = ∅ := by
        simp only [pick,ite_eq_right a.1,ite_eq_right (show p.swap ∉ C from a.2)]
      simp [hp,e,no]
  change TV.mass F.law (asRow (pick C)) B = _
  rw [asRow_mass (pick_meas h.admissible.1) m,eq,
    hit_winner h.admissible (m.preimage measurable_single)]
  exact h.first (m.preimage measurable_single)

end Family
end Tori
end EquivariantThinning
