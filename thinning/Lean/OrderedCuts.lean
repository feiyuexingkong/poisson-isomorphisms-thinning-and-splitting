module

public import PermutationWeights

@[expose] public section

/-!
# Intervals for the weighted permutation and the residual uniform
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

namespace Source

variable {F} {m : ℕ} (R : F.Source m)

variable {l : Fin (m+1) → I} {σ ρ : P (m+1)} {x : Fin (m+1) → S}

def region (l : Fin (m+1) → I) (σ : P (m+1)) (t : ℝ) :=
  {x | R.U l x ∈ Ioc (R.startAt l σ) (R.startAt l σ + R.mass l σ * t)} ∩ F.cell l

def residual (l : Fin (m+1) → I) (σ : P (m+1)) (x : Fin (m+1) → S) :=
  (R.U l x - R.startAt l σ) / R.mass l σ

lemma region_meas [MeasurableEq S] (l : Fin (m+1) → I) (σ : P (m+1)) (t : ℝ) :
    MeasurableSet (R.region l σ t) :=
  (measurableSet_Ioc.preimage (R.cond l).meas).inter (F.cell_meas _)

lemma residual_meas (l : Fin (m+1) → I) (σ : P (m+1)) :
    Measurable (R.residual l σ) := ((R.cond l).meas.sub_const _).div_const _

lemma region_stable (l : Fin (m+1) → I) (σ : P (m+1)) (t : ℝ) :
    Cube.Stable F.G (R.region l σ t) := by
  intro g hg x
  exact and_congr (by simp only [mem_ofPred_eq,(R.cond l).stable g hg]) (F.cell_stable l g hg x)

lemma residual_stable (l : Fin (m+1) → I) (σ : P (m+1)) :
    Invariant F.G (R.residual l σ) := by
  intro g hg x
  rw [residual,residual,(R.cond l).stable g hg]

lemma region_unique (p : x ∈ R.region l σ 1) (q : x ∈ R.region l ρ 1) : σ = ρ := by
  have a := p.1
  have b := q.1
  simp only [mem_ofPred_eq,mem_Ioc,mul_one] at a b
  rcases lt_trichotomy (rank σ) (rank ρ) with h|h|h
  · exact (b.1.not_ge (a.2.trans (R.start_before l h))).elim
  · exact (Fintype.equivFin _).injective (Fin.ext h)
  · exact (a.1.not_ge (b.2.trans (R.start_before l h))).elim

lemma region_sub {t : ℝ} (b : t ≤ 1) :
    R.region l σ t ⊆ R.region l σ 1 := by
  rintro y ⟨⟨u,v⟩,w⟩
  exact ⟨⟨u,v.trans (add_le_add_right (mul_le_mul_of_nonneg_left b
    (R.mass_nonneg l σ)) _)⟩,w⟩

lemma region_pos {t : ℝ} (p : x ∈ R.region l σ t) : 0 < R.mass l σ := by
  refine (R.mass_nonneg l σ).lt_of_ne ?_
  intro h
  have e := p.1.1.trans_le p.1.2
  simp [← h] at e

lemma residual_unit (p : x ∈ R.region l σ 1) :
    R.residual l σ x ∈ Ioc (0:ℝ) 1 := by
  have h := R.region_pos p
  exact ⟨div_pos (sub_pos.mpr p.1.1) h,(div_le_iff₀ h).mpr (by
    have q := p.1.2
    linarith only [q])⟩

lemma residual_threshold {t : ℝ} (p : x ∈ R.region l σ 1) :
    R.residual l σ x ≤ t ↔ x ∈ R.region l σ t := by
  rw [residual,div_le_iff₀ (R.region_pos p)]
  refine ⟨fun b => ⟨⟨p.1.1,by linarith only [b]⟩,p.2⟩,?_⟩
  intro q
  linarith only [q.1.2]

end Source

end Family
end Tori
end EquivariantThinning
