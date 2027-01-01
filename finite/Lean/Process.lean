module

public import ProcessLaw
public import PoissonTails
public import CloudRule

@[expose] public section

/-! # The actual partition problem on a diffuse standard Borel space -/
open MeasureTheory Set Real IIDCloud Filter
noncomputable section
namespace FinitePoissonSplitting

variable {S : Type*} [MeasurableSpace S] {a b : ℝ}

def positions (ν : Measure S) (n : ℕ) := (iid ν n).map sample

/-- A pointwise partition. For each input and each location, the point occurs
in the input precisely when it occurs in one output, and never in both. -/
structure Partitions (A B : Cloud S → Cloud S) : Prop where
  left : Measurable A
  right : Measurable B
  disjoint : ∀ x, Disjoint (A x).pts (B x).pts
  cover : ∀ x y, y ∈ x.pts ↔ y ∈ (A x).pts ∨ y ∈ (B x).pts

def Admits (ν : Measure S) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ∃ A B : Cloud S → Cloud S, Partitions A B ∧
    (process ν (a+b)).map A = process ν a ∧ (process ν (a+b)).map B = process ν b

variable {A B T : Cloud S → Cloud S}

theorem Partitions.swap (p : Partitions A B) : Partitions B A where
  left := p.right
  right := p.left
  disjoint x := (p.disjoint x).symm
  cover x y := (p.cover x y).trans or_comm

theorem Partitions.card (p : Partitions A B) (x : Cloud S) :
    x.card = (A x).card + (B x).card := by
  classical
  have e : x.pts = (A x).pts ∪ (B x).pts := Finset.ext fun y => (p.cover x y).trans
    Finset.mem_union.symm
  rw [Cloud.card, e, Finset.card_union_of_disjoint (p.disjoint x)]
  rfl

theorem Partitions.whole (p : Partitions A B) (x : Cloud S) (h : (B x).card = 0) :
    A x = x := by
  have e := card_zero.mp h
  apply Cloud.ext
  ext y
  simp [p.cover x y, e]

variable (ν : Measure S) [IsProbabilityMeasure ν] [MeasurableEq S]

instance positions_probability (n : ℕ) : IsProbabilityMeasure (positions ν n) where
  measure_univ := by
    rw [positions, Measure.map_apply measurable_sample MeasurableSet.univ, preimage_univ,
      measure_univ]

variable [NullSingletonClass ν]

theorem process_layer (ha : 0 ≤ a) (n : ℕ) (D : Set (Cloud S)) (hD : MeasurableSet D) :
    (process ν a).real {x | x.card = n ∧ x ∈ D} = mass a n * (positions ν n).real D := by
  let E := {x : Cloud S | x.card = n ∧ x ∈ D}
  have me : MeasurableSet E :=
    (measurableSet_eq_fun measurable_card measurable_const).inter hD
  have h := process_sum_real ν ha me
  change (process ν a).real E = _
  rw [← h.tsum_eq, tsum_eq_single n]
  · have e : sample ⁻¹' E =ᵐ[iid ν n] sample ⁻¹' D := by
      filter_upwards [ae_injective ν n] with x hx
      exact (show ((sample x).card = n ∧ sample x ∈ D) ↔ sample x ∈ D by
        simp [card_sample hx])
    rw [mass_eq, measureReal_congr e, positions, measureReal_def, measureReal_def,
      Measure.map_apply measurable_sample hD]
  · intro j hj
    have e : sample ⁻¹' E =ᵐ[iid ν j] ∅ := by
      filter_upwards [ae_injective ν j] with x hx
      exact (show ((sample x).card = n ∧ sample x ∈ D) ↔ False by
        simp [card_sample hx, hj])
    rw [measureReal_congr e, measureReal_empty, mul_zero]

theorem map_law {μ : Measure (Cloud S)} (ha : 0 ≤ a)
    (m : Measurable T) (h : μ.map T = process ν a) :
    Law μ (positions ν) Cloud.card T a := by
  intro n D hD
  have t := process_layer ν ha n D hD
  have e : MeasurableSet {x : Cloud S | x.card = n ∧ x ∈ D} :=
    (measurableSet_eq_fun measurable_card measurable_const).inter hD
  rw [← h, measureReal_def, Measure.map_apply m e] at t
  exact t

theorem Partitions.toSplit (ha : 0 < a) (hb : 0 < b)
    (p : Partitions A B) (eA : (process ν (a+b)).map A = process ν a)
    (eB : (process ν (a+b)).map B = process ν b) :
    Split (process ν (a+b)) (positions ν) Cloud.card A B a b where
  ma := ha
  mb := hb
  size := measurable_card
  left := p.left
  right := p.right
  total := p.card
  allA := p.whole
  allB := p.swap.whole
  input := map_law ν (add_pos ha hb).le measurable_id Measure.map_id
  outA := map_law ν ha.le p.left eA
  outB := map_law ν hb.le p.right eB

theorem Admits.split (h : Admits ν a b) :
    ∃ A B, Partitions A B ∧
      Split (process ν (a+b)) (positions ν) Cloud.card A B a b := by
  obtain ⟨ha,hb,A,B,p,e,f⟩ := h
  exact ⟨A,B,p,p.toSplit ν ha hb e f⟩

omit [IsProbabilityMeasure ν] [MeasurableEq S] [NullSingletonClass ν] in
theorem Admits.swap (h : Admits ν a b) : Admits ν b a := by
  obtain ⟨ha,hb,A,B,p,e,f⟩ := h
  exact ⟨hb,ha,B,A,p.swap,by rwa [add_comm],by rwa [add_comm]⟩

/-- The uniform base law on the closed unit interval, with its Borel structure. -/
def uniformInterval : Measure unitInterval := volume.comap Subtype.val

instance uniformInterval_probability : IsProbabilityMeasure uniformInterval where
  measure_univ := by
    rw [uniformInterval, (MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply,
      image_univ, Subtype.range_coe, Real.volume_Icc]
    norm_num

instance uniformInterval_diffuse : NullSingletonClass uniformInterval where
  measure_singleton x := by
    rw [uniformInterval, (MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply,
      image_singleton, Real.volume_singleton]

/-- Angel, Holroyd and Soo, Question 4 on the unit interval. -/
abbrev Feasible := Admits uniformInterval

end FinitePoissonSplitting
