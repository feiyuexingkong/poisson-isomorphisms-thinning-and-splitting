module

public import ExteriorPair
public import PriorityLaw
public import PricePairs

@[expose] public section

/-!
# Full and fractional exterior supply from two-point inputs
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Pair EquivariantThinning.Ordering

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
variable {G : Set (S ≃ᵐ S)} {D C : Set (S × S)} {K : Set S} {t : ℝ}

def available (ν : Measure S) (D : Set (S × S)) (K : Set S) :=
  (ν.prod ν).real (covered D \ K ×ˢ K)

lemma max_contains (hd : Maximal ν G D) (hc : Admissible G C) :
    ∀ᵐ p ∂ν.prod ν, p ∈ covered C → p ∈ covered D := by
  have z : (ν.prod ν) (C \ covered D) = 0 := by
    refine maximal_blocked hd _ (fun _ h => h.2) (hc.1.diff (covered_meas hd.1.1)) ?_
      (fun x y a b => hc.2.2 x y a.1 b.1)
    exact fun g hg x y => and_congr (hc.2.1 g hg x y) (uncovered_stable hd.1.2.1 g hg x y)
  have a : ∀ᵐ p ∂ν.prod ν, p ∉ C \ covered D := by
    rw [ae_iff]
    simp only [not_not,ofPred_mem_eq]
    exact z
  have sw : MeasurePreserving Prod.swap (ν.prod ν) (ν.prod ν) :=
    Measure.measurePreserving_swap
  filter_upwards [a,sw.quasiMeasurePreserving.ae a] with p h j
  rcases p with ⟨x,y⟩
  rintro (l|r)
  · exact Classical.byContradiction fun ne => h ⟨l,ne⟩
  · exact Classical.byContradiction fun ne => j ⟨r,fun e => ne ((covered_flip D x y).mpr e)⟩

lemma available_split (hd : Maximal ν G D) (k : InvariantSet G K) :
    available ν D K = (ν.prod ν).real (Kᶜ ×ˢ Kᶜ ∩ covered D) +
      2 * ν.real Kᶜ * ν.real K := by
  have a : Admissible G (Kᶜ ×ˢ K) := by
    refine ⟨k.meas.compl.prod k.meas,?_,fun x y h j => h.1 j.2⟩
    exact fun g hg x y => and_congr (not_congr (k.stable g hg x)) (k.stable g hg y)
  let A := Kᶜ ×ˢ Kᶜ ∩ covered D
  let B := Kᶜ ×ˢ K
  have eq : (covered D \ K ×ˢ K) =ᵐ[ν.prod ν] A ∪ (B ∪ K ×ˢ Kᶜ) := by
    filter_upwards [max_contains hd a] with p h
    rcases p with ⟨x,y⟩
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · simp [A,B,hx,hy]
    · have d : (x,y) ∈ covered D := h (Or.inr ⟨hy,hx⟩)
      simp [A,B,hx,hy,d]
    · have d : (x,y) ∈ covered D := h (Or.inl ⟨hx,hy⟩)
      simp [A,B,hx,hy,d]
    · simp [A,B,hx,hy]
  have dj : Disjoint A (B ∪ K ×ˢ Kᶜ) := by
    refine disjoint_left.mpr ?_
    rintro p x (y|y)
    · exact x.1.2 y.2
    · exact x.1.1 y.1
  have ds : Disjoint B (K ×ˢ Kᶜ) := disjoint_left.mpr fun _ x y => x.1 y.1
  have m := k.meas.prod k.meas.compl
  rw [available,measureReal_congr eq,measureReal_union dj ((k.meas.compl.prod k.meas).union m),
    measureReal_union ds m]
  unfold A B
  rw [measureReal_prod_prod,measureReal_prod_prod]
  ring

lemma exterior_winner (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (stat : PairStatistic ν G) (hd : Maximal ν G D) (k : InvariantSet G K)
    (hp : 0 < ν.real Kᶜ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    ∃ W, Admissible G W ∧ ∀ E, MeasurableSet E →
      2 * firstMass ν W E = t * available ν D K * (ν.real (Kᶜ ∩ E) / ν.real Kᶜ) := by
  have s : ∀ g ∈ G, ∀ x, g x ∈ Kᶜ ↔ x ∈ Kᶜ :=
    fun g hg x => not_congr (k.stable g hg x)
  obtain ⟨W,hw,law⟩ := within_choice hG stat hd.1 k.meas.compl s hp
  have ad := external_admissible k.meas.compl s hw
  have cuts : PairCuts ν G := by
    obtain ⟨r,mr,dr,sr,ir⟩ := stat
    exact Boxes.cuts_of_diffuse hG mr dr sr ir
  have weight : ValidWeight G (fun _ => t) :=
    ⟨measurable_const,fun _ => ⟨lo,hi⟩,fun _ _ _ _ => rfl⟩
  obtain ⟨C,sub,m,st,z⟩ := cuts _ ad.1 ad.2.1 _ weight
  refine ⟨C,⟨m,st,fun x y h j => ad.2.2 x y (sub h) (sub j)⟩,?_⟩
  intro E e
  rw [first_slice ad.1 m ⟨lo,hi⟩ e (z E e).1,external_mass k.meas.compl e,compl_compl,
    mul_left_comm (2:ℝ) t,mul_add,law _ e,available_split hd k]
  field_simp

variable [StandardBorelSpace S]

theorem exterior_pair (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (stat : PairStatistic ν G) (hd : Maximal ν G D) (k : InvariantSet G K)
    (hp : 0 < ν.real Kᶜ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    ∃ f : LabelRule S 2, Row G f ∧ ∀ B, MeasurableSet B → (∅ : Cloud S) ∉ B →
      mass ν f B = t * available ν D K * exterior ν K B := by
  obtain ⟨W,hw,law⟩ := exterior_winner hG stat hd k hp lo hi
  refine ⟨select W,pick_row hw,?_⟩
  intro B mb no
  have e : pick W ⁻¹' B = pick W ⁻¹' B ∩ covered W := by
    ext p
    by_cases h : p ∈ covered W
    · simp [h]
    · have z : pick W p = ∅ := by
        simp only [covered,mem_union,mem_preimage,not_or] at h
        simp [pick,h.1,h.2]
      simp [h,z,no]
  rw [show select W = asRow (pick W) from rfl,asRow_mass (pick_meas hw.1) mb,e,
    hit_winner hw (mb.preimage measurable_single),law _ (mb.preimage measurable_single)]
  rfl

end TV
end EquivariantThinning
