module

public import CountObstruction
public import LocalActions

@[expose] public section

/-!
# Small supported symmetries obstruct every splitting

This implication uses only almost-sure equivariance for each fixed
transformation. It applies before any choice of a coding window.
-/

open MeasureTheory Set Filter Function TopologicalSpace
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Config

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
  {η : Measure S} {μ : Measure (Config S)} {a b : ℝ}
  {F H : Config S → Config S} {D : Set S}

structure Split (η : Measure S) (a b : ℝ) (μ : Measure (Config S))
    (F H : Config S → Config S) : Prop where
  input : Poisson η (a+b) μ
  measF : Measurable F
  measH : Measurable H
  lawF : Poisson η a (μ.map F)
  lawH : Poisson η b (μ.map H)
  part : ∀ᵐ X ∂μ, ∀ z, (z ∈ X.pts ↔ z ∈ (F X).pts ∨ z ∈ (H X).pts) ∧
    (z ∈ (F X).pts → z ∉ (H X).pts)

omit [MeasurableSpace S] in
lemma count_zero (bd : bounded D) (X : Config S) :
    count D X = 0 ↔ ∀ z ∈ X.pts, z ∉ D :=
  (Set.ext_iff.mp (miss_count bd) X).symm

lemma Split.zero (s : Split η a b μ F H) (bd : bounded D) :
    ∀ᵐ X ∂μ, count D X = 0 → count D (F X) = 0 ∧ count D (H X) = 0 := by
  filter_upwards [s.part] with X hx
  intro h
  rw [count_zero bd] at h
  rw [count_zero bd,count_zero bd]
  exact ⟨fun z hz => h z ((hx z).1.mpr (Or.inl hz)),fun z hz => h z ((hx z).1.mpr (Or.inr hz))⟩

lemma Split.two (s : Split η a b μ F H) (bd : bounded D)
    (pair : ∀ᵐ X ∂μ, ∀ x y, X.pts ∩ D = {x,y} → x ∈ (F X).pts → y ∈ (F X).pts) :
    ∀ᵐ X ∂μ, count D X ≤ 2 → count D (F X) = 0 ∨ count D (H X) = 0 := by
  filter_upwards [s.part,pair] with X hp hx
  intro h
  rw [count_zero bd,count_zero bd]
  by_contra! bad
  obtain ⟨⟨x,fx,dx⟩,⟨y,hy,dy⟩⟩ := bad
  have ne : x ≠ y := fun e => (hp y).2 (e ▸ fx) hy
  have sub : ({x,y} : Set S) ⊆ X.pts ∩ D := by
    rintro z (rfl|hz)
    · exact ⟨(hp _).1.mpr (Or.inl fx),dx⟩
    · rw [Set.mem_singleton_iff] at hz
      exact hz.symm ▸ (show y ∈ X.pts ∩ D from ⟨(hp _).1.mpr (Or.inr hy),dy⟩)
  have e := Set.eq_of_subset_of_ncard_le sub
    (by rw [Set.ncard_pair ne]; exact h) (bd.finite X)
  exact (hp y).2 (hx x y e.symm fx) hy

variable [SecondCountableTopology S] [T2Space S] [BorelSpace S] [StandardBorelSpace S]
  [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]

lemma output_mass (bd : bounded D) (md : MeasurableSet D) (ha : 0 < a)
    (mf : Measurable F) (h : Poisson η a (μ.map F)) :
    Mass μ (count D ∘ F) (a * η.real D) := by
  intro k
  have m := h.count_law ha.le |>.mass ha.le md bd k
  rwa [measureReal_def,Measure.map_apply mf (measurable_count md bd (measurableSet_singleton k))]
    at m

theorem Split.obstruction [SigmaCompactSpace S] (s : Split η a b μ F H)
    (ha : 0 < a) (hb : 0 < b) (bd : bounded D) (md : MeasurableSet D)
    (hv : 0 < η.real D) (hs : (a+b) * η.real D ≤ 1) (ht : (a+b)^3 * η.real D < a*b)
    {K : Type*} [MeasurableSpace K] (κ : Measure K) [IsProbabilityMeasure κ]
    {σ τ : K → S → S}
    (ms : Measurable (fun p : K × S => σ p.1 p.2))
    (mt : Measurable (fun p : K × S => τ p.1 p.2))
    (fs : ∀ k z, z ∉ D → σ k z = z) (ft : ∀ k z, z ∉ D → τ k z = z)
    (inj : ∀ k, Injective (τ k)) (w : Interchanges D κ σ τ)
    (cs : ∀ k, Commutes (σ k) F μ) (ct : ∀ k, Commutes (τ k) F μ) : False := by
  have := s.input.probability
  have mc := measurable_count md bd
  have he := same_color bd md κ ms mt fs ft inj w s.measF cs ct
  have hab := (add_pos ha hb).le
  exact small_count_obstruction mc (mc.comp s.measH) ha hb hv hs ht
    ((s.input.count_law hab).mass hab md bd)
    (output_mass bd md ha s.measF s.lawF) (output_mass bd md hb s.measH s.lawH)
    (s.zero bd) (s.two bd he)

end Config
end PoissonGroups
