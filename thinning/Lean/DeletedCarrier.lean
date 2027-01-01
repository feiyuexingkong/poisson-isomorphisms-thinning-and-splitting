module

public import DeletedOrder
public import OrderCarrier

@[expose] public section

/-!
# Exact transport of survivor tests and uniform thresholds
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

def hit (A : Set (Fin m → S)) (t : ℝ) (r : Index I m) :=
  perm r.2.2 ⁻¹' (R.region r.2.1 r.1 t ∩ kept r.1 ⁻¹' A)

lemma hit_sub {A : Set (Fin m → S)} {t : ℝ} (hi : t ≤ 1) (r : Index I m) :
    R.hit A t r ⊆ R.event r := fun _ p => R.region_sub hi p.1

lemma hit_disjoint [MeasurableEq S] (A : Set (Fin m → S)) {t : ℝ} (hi : t ≤ 1) :
    Pairwise (Function.onFun Disjoint (R.hit A t)) :=
  fun _ _ ne => (R.event_unique.disjoint ne).mono (R.hit_sub hi _) (R.hit_sub hi _)

variable [MeasurableEq S] {A : Set (Fin m → S)} {t : ℝ}

lemma hit_meas (a : MeasurableSet A) (t : ℝ) (r : Index I m) : MeasurableSet (R.hit A t r) :=
  ((R.region_meas _ _ _).inter (a.preimage (kept_meas _))).preimage (meas_perm _)

lemma joint_event (hi : t ≤ 1) :
    {x | R.V x ∈ Ioc 0 t ∧ R.Y x ∈ A} = ⋃ r, R.hit A t r := by
  ext x
  constructor
  · rintro ⟨b,c⟩
    obtain ⟨r,p⟩ : ∃ r, x ∈ R.event r := by
      by_contra e
      exact b.1.ne' (R.off_event e)
    refine mem_iUnion.mpr ⟨r,?_⟩
    rw [V,R.on_event p] at b
    rw [Y,R.on_event p] at c
    exact ⟨(R.residual_threshold (x := perm r.2.2 x) (l := r.2.1) (σ := r.1) p).mp b.2,c⟩
  · intro h
    obtain ⟨r,p⟩ := mem_iUnion.mp h
    have v := R.hit_sub hi r p
    simp only [mem_ofPred_eq,V,Y,R.on_event v]
    have q : perm r.2.2 x ∈ R.region r.2.1 r.1 1 := v
    exact ⟨⟨(R.residual_unit q).1,(R.residual_threshold q).mpr p.1⟩,p.2⟩

lemma hit_law (a : MeasurableSet A) (lo : 0 ≤ t) (hi : t ≤ 1) (r : Index I m) :
    (iid F.law (m+1)).real (R.hit A t r) =
      R.mass r.2.1 r.1 * t * (iid F.law (m+1)).real (F.cell r.2.1 ∩ kept r.1 ⁻¹' A) := by
  rw [hit,(mp_perm F.law _).measureReal_preimage
    ((R.region_meas _ _ _).inter (a.preimage (kept_meas _))).nullMeasurableSet]
  exact R.region_law _ _ lo hi a

theorem joint (a : MeasurableSet A) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (iid F.law (m+1)).real {x | R.V x ∈ Ioc 0 t ∧ R.Y x ∈ A} =
      t * (iid F.law m).real A := by
  rw [R.joint_event hi,measureReal_iUnion_fintype (R.hit_disjoint _ hi) (R.hit_meas a t),
    ← R.carrier_law a,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [R.hit_law a lo hi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mass]
  change size (m+1) * _ = _
  field_simp [(size_pos (m+1)).ne']

end Source

end Family
end Tori
end EquivariantThinning
