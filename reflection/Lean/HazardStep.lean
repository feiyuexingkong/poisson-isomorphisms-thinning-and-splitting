module

public import HazardConvert

@[expose] public section

/-! # A first-success law with bounded hazard, without a renewal density theorem -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RenewalSymmetry.Hazard

variable {J U V A B : Measure ℝ} {a : ℝ}

theorem Reaches.probability [IsProbabilityMeasure J] (h : Reaches J U) :
    IsProbabilityMeasure U := by
  obtain ⟨A,B,rfl,ne,rfl⟩ := h
  exact first_probability ne

theorem Reaches.positive [IsProbabilityMeasure J] (h : Reaches J U)
    (p : ∀ᵐ t ∂J, 0 < t) : ∀ᵐ t ∂U, 0 < t := by
  obtain ⟨A,B,rfl,_,rfl⟩ := h
  have ble : B ≤ A+B := Measure.le_add_left le_rfl
  have := isFiniteMeasure_of_le _ ble
  exact positive_first (ae_mono (Measure.le_add_right le_rfl) p) (ae_mono ble p)

theorem Reaches.moment [IsProbabilityMeasure J] (h : Reaches J U)
    (p : ∀ᵐ t ∂J, 0 < t) (m : HasExpMoment J) : HasExpMoment U := by
  obtain ⟨A,B,rfl,ne,rfl⟩ := h
  exact first_moment p m ne

theorem Reaches.ac [IsProbabilityMeasure J] (h : Reaches J U)
    (ac : J ≪ volume) : U ≪ volume := by
  obtain ⟨A,B,rfl,ne,rfl⟩ := h
  have ale : A ≤ A+B := Measure.le_add_right le_rfl
  have ble : B ≤ A+B := Measure.le_add_left le_rfl
  have := isFiniteMeasure_of_le _ ale
  have := isFiniteMeasure_of_le _ ble
  have := first_probability (B := B) ne
  rw [first_equation,Measure.conv_comm]
  exact (ale.absolutelyContinuous.trans ac).add_left
    (Measure.conv_absolutelyContinuous (ble.absolutelyContinuous.trans ac))

theorem bounded_hazard_step [IsProbabilityMeasure J] (p : ∀ᵐ t ∂J, 0 < t)
    (cont : ContinuousPDF J) (m : HasExpMoment J) :
    ∃ U : Measure ℝ, Reaches J U ∧ IsProbabilityMeasure U ∧ U ≪ volume ∧
      HasExpMoment U ∧ (∀ t : ℝ, 0 < U (Ioi t)) ∧
      ∃ (f : ℝ → ℝ) (K l d : ℝ), 0 < K ∧ 0 < l ∧ 0 < d ∧ Bounds U f K l d := by
  obtain ⟨A,B,u,v,a,c,rfl,h⟩ := choose_seed p cont m
  have r : Reaches (A+B) (firstLaw A B) := ⟨A,B,rfl,h.nonzero,rfl⟩
  have := isFiniteMeasure_of_le (A+B) (show B ≤ A+B from Measure.le_add_left le_rfl)
  obtain ⟨_,_,pdf,_⟩ := cont
  exact ⟨_,r,r.probability,r.ac pdf.ac,r.moment p m,
    first_unbounded (ae_mono h.common h.support) h.support h.nonzero h.failure_ne,h.bounds⟩

theorem continuous_to_exponential [IsProbabilityMeasure J] (p : ∀ᵐ t ∂J, 0 < t)
    (cont : ContinuousPDF J) (m : HasExpMoment J) (ha : 0 < a) :
    ∃ U V : Measure ℝ, Reaches J U ∧ Reaches U V ∧ Reaches (exponential a) V ∧
      IsProbabilityMeasure U ∧ (∀ᵐ t ∂U, 0 < t) ∧ U ≪ volume ∧ HasExpMoment U ∧
      IsProbabilityMeasure V ∧ (∀ᵐ t ∂V, 0 < t) ∧ V ≪ volume ∧ HasExpMoment V := by
  obtain ⟨U,r,q,ac,exp,_,f,K,l,d,hK,hl,hd,b⟩ := bounded_hazard_step p cont m
  obtain ⟨V,prob,supp,s,t⟩ := to_exponential b hK hl hd ha
  exact ⟨U,V,r,s,t,q,b.positive,ac,exp,prob,supp,s.ac ac,s.moment b.positive exp⟩

end RenewalSymmetry.Hazard
