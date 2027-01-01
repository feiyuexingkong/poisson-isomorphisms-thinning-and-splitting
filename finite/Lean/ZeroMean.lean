module

public import OrbitPurification

@[expose] public section

/-!
# Extending deletion identities to larger samples

If a centered contribution is orthogonal to all tests omitting one
coordinate, its conditional mean over that coordinate is zero. This
continues to hold when the contribution is evaluated on any subtuple
of a larger independent sample. The test may use every extra point.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {n m : ℕ} {ν : Measure S}
  [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)}

def freshMean (ν : Measure S) (r : Tuple S n → ℝ) (i : Fin n) (x : Tuple S n) :=
  ∫ y, r (firstFresh i (x,y)) ∂iid ν n

lemma freshMean_test {r : Tuple S n → ℝ} (mr : Measurable r)
    (br : ∀ x, ‖r x‖ ≤ 1) (i : Fin n) : Measurable (freshMean ν r i) ∧
    (∀ x, ‖freshMean ν r i x‖ ≤ 1) ∧ Omits i (freshMean ν r i) := by
  have mp := mp_firstFresh (fun _ : Fin n => ν) i
  have m := mr.comp mp.measurable
  refine ⟨m.stronglyMeasurable.integral_prod_right'.measurable,?_,?_⟩
  · intro x
    have hi : Integrable (fun y => r (firstFresh i (x,y))) (iid ν n) :=
      EquivariantThinning.Boxes.int_bdd (m.comp measurable_prodMk_left) fun _ => br _
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hi.norm (integrable_const (1:ℝ)) (fun _ => br _)).trans (by simp))
  · intro x y he
    apply integral_congr_ae
    filter_upwards with z
    apply congrArg r
    funext j
    by_cases h : j = i
    · subst j
      rw [fresh_eq,fresh_eq]
    · rw [fresh_neq h,fresh_neq h,he j h]

lemma freshMean_integral {r f : Tuple S n → ℝ} (mr : Measurable r)
    (br : ∀ x, ‖r x‖ ≤ 1) {i : Fin n} (mf : Measurable f)
    (bf : ∀ x, ‖f x‖ ≤ 1) (hf : Omits i f) :
    ∫ x, r x * f x ∂iid ν n = ∫ x, freshMean ν r i x * f x ∂iid ν n := by
  have mp := mp_firstFresh (fun _ : Fin n => ν) i
  have change : ∫ x, r x * f x ∂iid ν n =
      ∫ p, r (firstFresh i p) * f (firstFresh i p) ∂twice (fun _ => ν) := by
    have m : AEStronglyMeasurable (fun x => r x * f x) (iid ν n) :=
      (mr.mul mf).aestronglyMeasurable
    unfold iid
    rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact m)]
  have e (p : Tuple S n × Tuple S n) : f (firstFresh i p) = f p.1 :=
    hf _ _ fun _ hj => fresh_neq hj _ _
  have it : Integrable (fun p => r (firstFresh i p) * f p.1) (twice (fun _ => ν)) :=
    integral_bdd_mul (mr.comp mp.measurable) (fun _ => br _) (mf.comp measurable_fst)
      (fun _ => bf _)
  rw [change]
  simp_rw [e]
  rw [integral_prod _ it]
  simp only [integral_mul_const,freshMean]

/-- Signed density used for one endpoint and its later corrections. -/
structure Correction (ν : Measure S) (G : Set (S ≃ᵐ S)) (n : ℕ) where
  v : Tuple S n → ℝ
  meas : Measurable v
  stable : Invariant G v
  bound : ∀ x, ‖v x‖ ≤ 1
  osc : ∀ x y, v x - v y ≤ 1/2
  tiny : n ≤ 1 → ∀ x, v x = 0
  law : ∀ f ∈ Tests (Fin n) S, ∫ x, v x * f x ∂iid ν n = 0

namespace Correction

def zero (ν : Measure S) (G : Set (S ≃ᵐ S)) (n : ℕ) : Correction ν G n where
  v := fun _ => 0
  meas := measurable_const
  stable _ _ _ := rfl
  bound _ := by simp
  osc _ _ := by norm_num
  tiny _ _ := rfl
  law _ _ := by simp

variable (A : Correction ν G n)

lemma fresh_zero (i : Fin n) : ∀ᵐ x ∂iid ν n, freshMean ν A.v i x = 0 := by
  obtain ⟨mf,bf,hf⟩ := freshMean_test (ν := ν) A.meas A.bound i
  have law := A.law _ ⟨mf,bf,i,hf⟩
  rw [freshMean_integral A.meas A.bound mf bf hf] at law
  have hi := integral_bdd_mul (μ := iid ν n) mf bf mf bf
  have h := (integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _) hi).mp law
  filter_upwards [h] with x hx
  exact mul_self_eq_zero.mp hx

def proj (e : Fin n ↪ Fin m) (x : Tuple S m) := A.v (x ∘ e)

omit [IsProbabilityMeasure ν] in
lemma proj_meas (e : Fin n ↪ Fin m) : Measurable (A.proj e) :=
  A.meas.comp (Measurable.of_eval fun i => measurable_pi_apply (e i))

lemma mean_proj (e : Fin n ↪ Fin m) (i : Fin n) (x : Tuple S m) :
    freshMean ν (A.proj e) (e i) x = freshMean ν A.v i (x ∘ e) := by
  have mp := mp_proj ν e.injective
  have me : Measurable (fun y => A.v (firstFresh i (x ∘ e,y))) :=
    A.meas.comp ((mp_firstFresh (fun _ => ν) i).measurable.comp measurable_prodMk_left)
  unfold freshMean
  have eq : ∫ y, A.v (firstFresh i (x ∘ e,y)) ∂iid ν n =
      ∫ y, A.v (firstFresh i (x ∘ e,y ∘ e)) ∂iid ν m := by
    unfold iid
    rw [← mp.map_eq,integral_map mp.measurable.aemeasurable
      (by rw [mp.map_eq]; exact me.aestronglyMeasurable)]
  rw [eq]
  apply integral_congr_ae
  filter_upwards with y
  unfold proj
  apply congrArg A.v
  funext j
  by_cases hj : j = i
  · subst j
    simp only [comp_apply,fresh_eq]
  · have ne : e j ≠ e i := fun he => hj (e.injective he)
    simp only [comp_apply,fresh_neq ne,fresh_neq hj]

theorem forget (e : Fin n ↪ Fin m) {i : Fin n} {f : Tuple S m → ℝ}
    (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ 1) (hf : Omits (e i) f) :
    ∫ x, A.proj e x * f x ∂iid ν m = 0 := by
  rw [freshMean_integral (A.proj_meas e) (fun _ => A.bound _) mf bf hf]
  have h := (mp_proj ν e.injective).quasiMeasurePreserving.ae (A.fresh_zero i)
  exact integral_eq_zero_of_ae (by
    filter_upwards [h] with x hx
    rw [A.mean_proj,hx,zero_mul]
    rfl)

end Correction
end PoissonGroups
