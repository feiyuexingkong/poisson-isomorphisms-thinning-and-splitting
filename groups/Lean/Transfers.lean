module

public import ZeroMean

@[expose] public section

/-!
# Transferring a centered density through a split

For two disjoint lists of indices, exchange their first indices. Subtract
the correction on the first list from the correction on its exchanged
copy. The sum over all permutations is zero. The other list sees zero
change and the first list receives exactly the negative of its correction.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube

noncomputable section
namespace PoissonGroups

abbrev Port (k n : ℕ) := Fin k ↪ Fin n

variable {i j n : ℕ} {S : Type*} [MeasurableSpace S] {ν : Measure S}
  {G : Set (S ≃ᵐ S)}

def Apart (e : Port i n) (f : Port j n) := ∀ u v, e u ≠ f v

lemma Apart.symm {e : Port i n} {f : Port j n} (h : Apart e f) : Apart f e :=
  fun u v => (h v u).symm

omit [MeasurableSpace S] in
lemma proj_omits {r : Tuple S i → ℝ} (e : Port i n) {k : Fin n}
    (hk : ∀ a, e a ≠ k) : Omits k (fun x => r (x ∘ e)) := by
  intro x y h
  exact congrArg r (funext fun a => h (e a) (hk a))

lemma proj_meas (e : Port i n) : Measurable (fun x : Tuple S n => x ∘ e) :=
  Measurable.of_eval fun t => measurable_pi_apply (e t)

def exchange (e : Port i n) (f : Port j n) : Perm n :=
  if h : 0 < i ∧ 0 < j then Equiv.swap (e ⟨0,h.1⟩) (f ⟨0,h.2⟩) else 1

def exchanged (e : Port i n) (f : Port j n) : Port i n :=
  e.trans (exchange e f).toEmbedding

lemma exchanged_first (e : Port i n) (f : Port j n) (hi : 0 < i) (hj : 0 < j) :
    exchanged e f ⟨0,hi⟩ = f ⟨0,hj⟩ := by
  change exchange e f (e ⟨0,hi⟩) = _
  simp [exchange,hi,hj]

lemma exchanged_second {e : Port i n} {f : Port j n} (h : Apart e f)
    (hi : 1 < i) (hj : 0 < j) :
    exchanged e f ⟨1,hi⟩ = e ⟨1,hi⟩ := by
  have hi' : 0 < i := by omega
  change exchange e f (e ⟨1,hi⟩) = _
  rw [exchange,dite_eq_left ⟨hi',hj⟩,Equiv.swap_apply_of_ne_of_ne _ (h _ _)]
  exact fun he => by simpa using congrArg Fin.val (e.injective he)

namespace Correction

variable (A : Correction ν G i) (e : Port i n) (f : Port j n)

def delta (x : Tuple S n) := A.proj (exchanged e f) x - A.proj e x

lemma delta_meas : Measurable (A.delta e f) :=
  (A.proj_meas _).sub (A.proj_meas _)

lemma delta_stable : Invariant G (A.delta e f) := by
  intro g hg x
  unfold delta proj
  exact congrArg₂ (· - ·) (A.stable g hg _) (A.stable g hg _)

lemma delta_bound (x : Tuple S n) : ‖A.delta e f x‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  unfold delta proj
  constructor <;> linarith [A.osc (x ∘ exchanged e f) (x ∘ e), A.osc (x ∘ e) (x ∘ exchanged e f)]

lemma delta_end (h : i = 0 ∨ j = 0) (x : Tuple S n) : A.delta e f x = 0 := by
  have no : ¬(0 < i ∧ 0 < j) := by omega
  unfold delta exchanged
  rw [exchange,dite_eq_right no]
  exact sub_self _

lemma delta_sum (x : Tuple S n) : ∑ π : Perm n, A.delta e f (perm π x) = 0 := by
  unfold delta
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.mulRight (exchange e f))
    (fun π : Perm n => A.proj e (perm π x))

variable [IsProbabilityMeasure ν]

lemma proj_integral (e : Port i n) {r : Tuple S i → ℝ} (mr : Measurable r) :
    ∫ x, r (x ∘ e) ∂iid ν n = ∫ x, r x ∂iid ν i := by
  have mp := mp_proj ν e.injective
  exact (integral_map mp.measurable.aemeasurable mr.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ x, r x ∂μ) mp.map_eq)

lemma delta_integral {r : Tuple S n → ℝ}
    (mr : Measurable r) (br : ∀ x, ‖r x‖ ≤ 1) :
    ∫ x, A.delta e f x * r x ∂iid ν n =
      (∫ x, A.proj (exchanged e f) x * r x ∂iid ν n) -
        ∫ x, A.proj e x * r x ∂iid ν n := by
  simp only [delta,sub_mul]
  rw [integral_sub (integral_bdd_mul (A.proj_meas _) (fun _ => A.bound _) mr br)
    (integral_bdd_mul (A.proj_meas _) (fun _ => A.bound _) mr br)]

lemma own {e : Port i n} {f : Port j n} (h : Apart e f) (hj : 0 < j) {r : Tuple S i → ℝ}
    (mr : Measurable r) (br : ∀ x, ‖r x‖ ≤ 1) :
    ∫ x, A.delta e f x * r (x ∘ e) ∂iid ν n =
      -(∫ x, A.v x * r x ∂iid ν i) := by
  by_cases hi : 0 < i
  · have ho : Omits (exchanged e f ⟨0,hi⟩) (fun x => r (x ∘ e)) := by
      rw [exchanged_first e f hi hj]
      exact proj_omits e (fun _ => h _ _)
    have mp : Measurable (fun x => r (x ∘ e)) := mr.comp (PoissonGroups.proj_meas e)
    rw [A.delta_integral e f mp (fun _ => br _), A.forget _ mp (fun _ => br _) ho,zero_sub]
    exact congrArg Neg.neg (proj_integral e (mr := A.meas.mul mr))
  simp [A.delta_end e f (Or.inl (by omega)), A.tiny (by omega)]

lemma other {e : Port i n} {f : Port j n} (h : Apart e f) {r : Tuple S j → ℝ}
    (mr : Measurable r) (br : ∀ x, ‖r x‖ ≤ 1) :
    ∫ x, A.delta e f x * r (x ∘ f) ∂iid ν n = 0 := by
  by_cases hi : 1 < i
  · by_cases hj : 0 < j
    · have ho : Omits (e ⟨1,hi⟩) (fun x => r (x ∘ f)) := proj_omits _ (fun _ => h.symm _ _)
      have ho' : Omits (exchanged e f ⟨1,hi⟩) (fun x => r (x ∘ f)) :=
        (exchanged_second h hi hj).symm ▸ ho
      have mp : Measurable (fun x => r (x ∘ f)) := mr.comp (PoissonGroups.proj_meas f)
      rw [A.delta_integral e f mp (fun _ => br _), A.forget _ mp (fun _ => br _) ho',
        A.forget _ mp (fun _ => br _) ho,sub_zero]
    simp [A.delta_end e f (Or.inr (by omega))]
  simp [delta,proj,A.tiny (by omega)]

end Correction

variable (A : Correction ν G i) (B : Correction ν G j) (e : Port i n) (f : Port j n)

def density (x : Tuple S n) := 1 + A.delta e f x + B.delta f e x

lemma density_comm : density A B e f = density B A f e := by
  funext x
  unfold density
  ring

lemma density_meas : Measurable (density A B e f) :=
  (measurable_const.add (A.delta_meas _ _)).add (B.delta_meas _ _)

lemma density_stable : Invariant G (density A B e f) := by
  intro g hg x
  simp only [density,A.delta_stable _ _ g hg,B.delta_stable _ _ g hg]

lemma density_nonneg (x : Tuple S n) : 0 ≤ density A B e f x := by
  unfold density Correction.delta Correction.proj
  linarith [A.osc (x ∘ e) (x ∘ exchanged e f),B.osc (x ∘ f) (x ∘ exchanged f e)]

lemma density_end (h : i = 0 ∨ j = 0) (x : Tuple S n) : density A B e f x = 1 := by
  simp only [density,A.delta_end e f h,B.delta_end f e h.symm,add_zero]

lemma density_sum (x : Tuple S n) :
    ∑ π : Perm n, density A B e f (perm π x) = (Fintype.card (Perm n) : ℝ) := by
  simp only [density, Finset.sum_add_distrib, Correction.delta_sum,add_zero,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

theorem density_integral [IsProbabilityMeasure ν] {e : Port i n} {f : Port j n}
    (h : Apart e f) (hj : 0 < j) {r : Tuple S i → ℝ}
    (mr : Measurable r) (br : ∀ x, ‖r x‖ ≤ 1) :
    ∫ x, density A B e f x * r (x ∘ e) ∂iid ν n =
      (∫ x, r x ∂iid ν i) - ∫ x, A.v x * r x ∂iid ν i := by
  have mt : Measurable (fun x => r (x ∘ e)) := mr.comp (proj_meas e)
  have bt (x : Tuple S n) := br (x ∘ e)
  have t : Integrable (fun x => r (x ∘ e)) (iid ν n) :=
    EquivariantThinning.Boxes.int_bdd mt bt
  have p := integral_bdd_mul (μ := iid ν n) (A.delta_meas e f) (A.delta_bound e f) mt bt
  have q := integral_bdd_mul (μ := iid ν n) (B.delta_meas f e) (B.delta_bound f e) mt bt
  have tp : Integrable (fun x => r (x ∘ e) + A.delta e f x * r (x ∘ e)) (iid ν n) := t.add p
  simp only [density,add_mul,one_mul]
  rw [integral_add tp q,integral_add t p,A.own h hj mr br,B.other h.symm mr br,
    Correction.proj_integral e mr,add_zero,sub_eq_add_neg]

end PoissonGroups
