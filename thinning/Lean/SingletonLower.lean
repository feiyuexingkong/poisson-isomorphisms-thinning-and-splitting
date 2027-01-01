module

public import SingletonRows

@[expose] public section

/-!
# Sharp lower tests at a fixed singleton decision set
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace TV
open Counts Pair Necessity EquivariantThinning.Ordering

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]
variable {G : Set (S ≃ᵐ S)} {K : Set S} {D : Set (S × S)} {T : Cloud S → Cloud S}
variable {p : Counts.Seq} {s : ℝ}

def cost (ν : Measure S) (p : Counts.Seq) (D : Set (S × S)) (s : ℝ) (K : Set S) :=
  max (ν.real K * (p 1 - s)) (s * (1 - ν.real K) - supply ν p D K)

lemma real_le_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A B : Set X} (h : ∀ᵐ x ∂μ, x ∈ A → x ∈ B) : μ.real A ≤ μ.real B := by
  have e : A =ᵐ[μ] A ∩ B := by
    filter_upwards [h] with _ a
    exact ⟨fun b => ⟨b,a b⟩,And.left⟩
  rw [measureReal_congr e]
  exact measureReal_mono inter_subset_right

omit [MeasurableSpace S] [StandardBorelSpace S] in
lemma points_witness {c : Cloud S} (h : c ∈ onPoints K) :
    ∃ x, x ∈ c.pts ∧ x ∈ K := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h.1
  have e : c = single x := Cloud.ext hx
  rw [e] at h
  exact ⟨x,by rw [e]; exact mem_single.mpr rfl,points_single.mp h⟩

omit [NullSingletonClass ν] in
lemma outside_pair_bound (hd : Maximal ν G D) (ht : Thinning G T) (m : MeasurableSet K) :
    pointProb ν 2 (T ⁻¹' onPoints Kᶜ) ≤ available ν D K := by
  have mp : MeasurePreserving Cube.duo (ν.prod ν) (iid ν 2) :=
    (measurePreserving_finTwoArrow ν).symm _
  have a := ((points_meas m.compl).preimage ht.meas).preimage (measurable_sample (n := 2))
  rw [pointProb,← mp.measureReal_preimage a.nullMeasurableSet]
  apply real_le_ae
  filter_upwards [max_contains hd (admissible_first ht)] with z hz
  rcases z with ⟨x,y⟩
  intro h
  change T (two (x,y)) ∈ onPoints Kᶜ at h
  refine ⟨hz (first_covers_one ht h.1),?_⟩
  intro kk
  obtain ⟨w,hw,c⟩ := points_witness h
  have xy : x ≠ y := (first_covers_one ht h.1).elim (fun j => j.1) (fun j => j.1.symm)
  have win := (mem_two xy).mp (ht.sub _ hw)
  exact win.elim (fun e => c (e.symm ▸ kk.1)) (fun e => c (e.symm ▸ kk.2))

lemma outside_high_bound (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (ht : Thinning G T) (m : MeasurableSet K) (n : ℕ) :
    pointProb ν n (T ⁻¹' onPoints Kᶜ) ≤ 1 - ν.real K ^ n := by
  have e : (iid ν n).real (inside K n)ᶜ = 1 - ν.real K ^ n := by
    rw [measureReal_compl (inside_meas m n),inside_real]
    simp [Measure.real]
  rw [← e]
  apply real_le_ae
  filter_upwards [ae_injective ν n] with x hx
  intro h k
  obtain ⟨w,hw,c⟩ := points_witness (show T (sample x) ∈ onPoints Kᶜ from h)
  obtain ⟨i,rfl⟩ := (mem_sample hx).mp (ht.sub _ hw)
  exact c (k i)

lemma outside_bound (hd : Maximal ν G D) (ht : Thinning G T)
    (m : MeasurableSet K) (keeps : kept T = K) (n : ℕ) :
    pointProb ν n (T ⁻¹' onPoints Kᶜ) ≤ capacity ν D K n := by
  rcases n with _|(_|(_|n))
  · exact (point_empty ν (B := T ⁻¹' onPoints Kᶜ)
      (by rw [mem_preimage,ht.empty]; exact points_empty)).le
  · have a : single ⁻¹' (T ⁻¹' onPoints Kᶜ) = ∅ := by
      ext x
      refine iff_of_false ?_ (by simp)
      intro h
      change T (single x) ∈ onPoints Kᶜ at h
      have e := eq_of_subset (ht.sub (single x)) (by rw [card_single,h.1])
      rw [e] at h
      exact (points_single.mp h) (keeps ▸ (show x ∈ kept T from e))
    rw [pointProb_one ν ((points_meas m.compl).preimage ht.meas),a]
    simp [capacity]
  · exact outside_pair_bound hd ht m
  · exact outside_high_bound ν ht m _

theorem singleton_lower (hd : Maximal ν G D) (ht : Thinning G T)
    (hp : Law p) (lo : 0 ≤ s) (hi : s ≤ 1) :
    cost ν p D s (kept T) ≤ loss ν p (binary s) T := by
  have m := kept_meas ht
  have a := kept_test (ν := ν) hp ht lo hi
  rw [mul_comm] at a
  refine max_le a ?_
  have b := test_loss_rev (ν := ν) hp (binary_law lo hi) ht (points_meas m.compl)
  rw [binary_points ν lo hi m.compl,measureReal_compl m,
    show ν.real univ = 1 by simp [Measure.real]] at b
  refine le_trans (sub_le_sub le_rfl ?_) b
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_left (outside_bound hd ht m rfl n) (hp.nonneg n))
    (process_sum ν hp ((points_meas m.compl).preimage ht.meas)) (supply_sum ν hp D _)

end TV
end EquivariantThinning
