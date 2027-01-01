module

public import TorusFamily
public import SubsetProduct

@[expose] public section

/-!
# Finite disintegration along the row of labels
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

variable {n : ℕ}

def labels (x : Fin n → S) := F.label ∘ x

def row (l : Fin n → I) := {x : Fin n → S | F.labels x = l}

def freq (l : Fin n → I) := ∏ i, F.w (l i)

abbrev components (l : Fin n → I) := Measure.pi fun i => F.comp (l i)

lemma row_meas (l : Fin n → I) : MeasurableSet (F.row l) := by
  have e : F.row l = ⋂ i, {x : Fin n → S | F.label (x i) = l i} := by
    ext x
    simp [row,labels,funext_iff]
  rw [e]
  exact MeasurableSet.iInter fun i => (F.fibre (l i)).preimage (measurable_pi_apply i)

lemma row_stable (l : Fin n → I) : Cube.Stable F.G (F.row l) := by
  intro g hg x
  have a : F.labels (move g x) = F.labels x := funext (fun _ => F.stable g hg _)
  exact congrArg (· = l) a |>.to_iff

lemma row_support (l : Fin n → I) : ∀ᵐ x ∂F.components l, F.labels x = l := by
  simp only [funext_iff,labels,Function.comp_apply]
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun j => F.comp (l j)) i).quasiMeasurePreserving.ae (F.support _)

lemma freq_pos (l : Fin n → I) : 0 < F.freq l := Finset.prod_pos fun i _ => F.pos (l i)

lemma freq_weights (n : ℕ) : Label.Weights (F.freq (n := n)) := by
  refine ⟨fun l => (F.freq_pos l).le,?_⟩
  have e : ∑ l : Fin n → I, F.freq l = 1 := by
    simpa [freq,F.total] using (Fintype.prod_sum (fun (_ : Fin n) (i : I) => F.w i)).symm
  rw [← e]
  exact hasSum_fintype _

theorem iid_mix (n : ℕ) : iid F.law n = Label.mix F.freq F.components := by
  apply Measure.pi_eq
  intro A m
  have p := MeasurableSet.univ_pi m
  have := Label.mix_probability (μ := F.components) (F.freq_weights n)
  have h : (Label.mix F.freq F.components).real (univ.pi A) =
      ∏ i, F.law.real (A i) := by
    rw [Label.mix_real (F.freq_weights n) p,tsum_fintype]
    simp only [fun i => F.law_real (m i),Fintype.prod_sum,freq,components,measureReal_def,
      Measure.pi_pi,ENNReal.toReal_prod,Finset.prod_mul_distrib]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ (univ.pi A))]
  change ENNReal.ofReal ((Label.mix F.freq F.components).real (univ.pi A)) = _
  rw [h]
  simp only [measureReal_def,← ENNReal.toReal_prod]
  exact ENNReal.ofReal_toReal (ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _)

lemma iid_real {B : Set (Fin n → S)} (m : MeasurableSet B) :
    (iid F.law n).real B = ∑ l, F.freq l * (F.components l).real B := by
  rw [F.iid_mix,Label.mix_real (F.freq_weights n) m,tsum_fintype]

lemma row_real (l : Fin n → I) {B : Set (Fin n → S)} (m : MeasurableSet B) :
    (iid F.law n).real (F.row l ∩ B) = F.freq l * (F.components l).real B := by
  rw [F.iid_real ((F.row_meas l).inter m),Finset.sum_eq_single l]
  · have e : F.row l ∩ B =ᵐ[F.components l] B := by
      filter_upwards [F.row_support l] with x hx
      simp [row,hx]
    rw [measureReal_congr e]
  · intro k _ d
    have e : F.row l ∩ B =ᵐ[F.components k] ∅ := by
      filter_upwards [F.row_support k] with x hx
      simp [row,hx,d]
    simp [measureReal_congr e]
  · simp

end Family
end Tori
end EquivariantThinning
