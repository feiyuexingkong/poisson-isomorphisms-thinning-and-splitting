module

public import CubeGain
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An objective from a conditionally diffuse code

It suffices to separate the base corner from every other corner.
Clear the denominators of a rational function and evaluate the numerator
at the distinguished pole. The exceptional set is finite.
-/
open MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Cube

variable {I S : Type*} [Fintype I] [DecidableEq I]

def numerator (v : Word I → ℝ) : ℝ[X] :=
  ∑ w, C (parity w) * ∏ u ∈ Finset.univ.erase w, (X + C (v u))

lemma eval_num (v : Word I → ℝ) (t : ℝ) :
    (numerator v).eval t =
      ∑ w, parity w * ∏ u ∈ Finset.univ.erase w, (t + v u) := by
  simp only [numerator,eval_finsetSum,eval_mul,eval_prod,eval_add,eval_C,eval_X]

lemma num_ne {v : Word I → ℝ} (h : ∀ w, w ≠ base I → v w ≠ v (base I)) :
    numerator v ≠ 0 := by
  have hn : (numerator v).eval (-v (base I)) ≠ 0 := by
    rw [eval_num,Finset.sum_eq_single (base I)]
    · apply mul_ne_zero
      · simp [parity,base]
      · apply Finset.prod_ne_zero_iff.mpr
        intro w hw
        have ne := h w (Finset.mem_erase.mp hw).1
        exact fun he => ne (by linarith)
    · intro w _ hw
      have mem : base I ∈ (Finset.univ.erase w) :=
        Finset.mem_erase.mpr ⟨Ne.symm hw,Finset.mem_univ _⟩
      rw [Finset.prod_eq_zero mem (neg_add_cancel _),mul_zero]
    · simp
  exact fun he => hn (by simp [he])

lemma num_identity (v : Word I → ℝ) (t : ℝ) (h : ∀ w, t + v w ≠ 0) :
    (numerator v).eval t = (∏ u, (t + v u)) * ∑ w, parity w * (1 / (t + v w)) := by
  rw [eval_num,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [← Finset.mul_prod_erase Finset.univ (fun u => t + v u) hw]
  have hne := h w
  field_simp

lemma exceptions {v : Word I → ℝ} (h : ∀ w, w ≠ base I → v w ≠ v (base I)) :
    {t : ℝ | (∀ w, t + v w ≠ 0) ∧ (∑ w, parity w * (1 / (t + v w))) = 0}.Finite := by
  apply (Polynomial.finite_setOfPred_isRoot (num_ne h)).subset
  rintro t ⟨no,zero⟩
  change (numerator v).eval t = 0
  rw [num_identity v t no,zero,mul_zero]


variable [MeasurableSpace S]
variable {μ : I → Measure S} [∀ i, IsProbabilityMeasure (μ i)]
variable {G : Set (S ≃ᵐ S)} {z : (I → S) → ℝ}

/-- Conditional on the other coordinates, replacing coordinate i has
a diffuse image. The null set in x is independent of the target t. -/
def DiffuseCode (μ : I → Measure S) (z : (I → S) → ℝ) :=
  ∀ i, ∀ᵐ x ∂Measure.pi μ, ∀ t : ℝ, ∀ᵐ y ∂Measure.pi μ, z (firstFresh i (x,y)) ≠ t

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma norm_code (hd : DiffuseCode μ z) : DiffuseCode μ (fun p => ‖z p‖) := by
  intro i
  filter_upwards [hd i] with x hx
  intro t
  filter_upwards [hx t,hx (-t)] with y hp hn
  intro he
  rw [Real.norm_eq_abs] at he
  have nt : 0 ≤ t := he ▸ abs_nonneg _
  exact ((abs_eq nt).mp he).elim hp hn

lemma code_flat [Nonempty I] (mz : Measurable z) (hd : DiffuseCode μ z) (t : ℝ) :
    ∀ᵐ x ∂Measure.pi μ, z x ≠ t := by
  let i := Classical.arbitrary I
  have mp := mp_firstFresh μ i
  rw [← mp.map_eq]
  apply (ae_map_iff mp.measurable.aemeasurable
    (measurableSet_eq_fun mz measurable_const).compl).mpr
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (mz.comp mp.measurable) measurable_const).compl).mpr
  filter_upwards [hd i] with x hx using hx t

omit [Fintype I] [MeasurableSpace S] in
lemma freeze {w : Word I} {i : I} (hi : w i = true) (p : Twins I S) (r : I → S) :
    (turn w (freshOne i (p,r))).1 = (turn w p).1 := by
  funext j
  by_cases h : j=i
  · subst j
    simp [turn,freshOne,hi]
  · simp [turn,freshOne,fresh_neq h]

lemma avoid_corner (mz : Measurable z) (hd : DiffuseCode μ z)
    {w : Word I} (hw : w ≠ base I) :
    ∀ᵐ p ∂twice μ, z (turn w p).1 ≠ z p.1 := by
  obtain ⟨i,hi⟩ : ∃ i, w i = true := by
    by_contra! h
    exact hw (by funext i; simp [base,h i])
  have mp := mp_freshOne μ i
  have me : MeasurableSet {p : Twins I S | z (turn w p).1 ≠ z p.1} :=
    (measurableSet_eq_fun (mz.comp (measurable_turn w).fst) (mz.comp measurable_fst)).compl
  rw [← mp.map_eq]
  apply (ae_map_iff mp.measurable.aemeasurable me).mpr
  apply (Measure.ae_prod_iff_ae_ae (me.preimage mp.measurable)).mpr
  have fst : MeasurePreserving Prod.fst (twice μ) (Measure.pi μ) := measurePreserving_fst
  filter_upwards [fst.quasiMeasurePreserving.ae (hd i)] with p hp
  filter_upwards [hp (z (turn w p).1)] with r hr
  rw [freeze hi]
  exact Ne.symm hr

lemma corners (mz : Measurable z) (hd : DiffuseCode μ z) :
    ∀ᵐ p ∂twice μ, ∀ w, w ≠ base I → z (turn w p).1 ≠ z p.1 := by
  apply ae_all_iff.mpr
  intro w
  by_cases hw : w = base I
  · exact ae_of_all _ (fun _ h => (h hw).elim)
  · filter_upwards [avoid_corner mz hd hw] with _ h using fun _ => h


def param (z : (I → S) → ℝ) (q : I → S) := 1 + z q

def obj (z : (I → S) → ℝ) (q x : I → S) := 1 / (param z q + z x)

omit [Fintype I] [DecidableEq I] in
lemma obj_meas (mz : Measurable z) (q : I → S) : Measurable (obj z q) :=
  measurable_const.div (measurable_const.add mz)

omit [Fintype I] [DecidableEq I] [MeasurableSpace S] in
lemma obj_bound (hz : ∀ x, 0 ≤ z x) (q x : I → S) : ‖obj z q x‖ ≤ 1 := by
  have u := hz q
  have v := hz x
  unfold obj param
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (by linarith)

lemma param_avoids [Nonempty I] (mz : Measurable z) (hd : DiffuseCode μ z)
    {A : Set ℝ} (ha : A.Finite) : ∀ᵐ q ∂Measure.pi μ, param z q ∉ A := by
  have h : ∀ᵐ q ∂Measure.pi μ, ∀ t ∈ A, param z q ≠ t := by
    apply (ae_ball_iff ha.countable).mpr
    intro t _
    filter_upwards [code_flat mz hd (t-1)] with q hq
    exact fun he => hq (by unfold param at he; linarith)
  filter_upwards [h] with q hq using fun h' => hq _ h' rfl

lemma exists_obj [Nonempty I] (mz : Measurable z) (hd : DiffuseCode μ z)
    (hz : ∀ p, 0 ≤ z p) : ∃ q, ∀ᵐ p ∂twice μ, change (obj z q) p ≠ 0 := by
  have me (w : Word I) :
      Measurable (fun x : Twins I S × (I → S) => obj z x.2 (turn w x.1).1) :=
    measurable_const.div ((measurable_const.add (mz.comp measurable_snd)).add
       (mz.comp ((measurable_turn w).fst.comp measurable_fst)))
  have mc : Measurable (fun x : Twins I S × (I → S) => change (obj z x.2) x.1) :=
    Finset.measurable_fun_sum _ (fun w _ => measurable_const.mul (me w))
  have h : ∀ᵐ p ∂twice μ, ∀ᵐ q ∂Measure.pi μ, change (obj z q) p ≠ 0 := by
    filter_upwards [corners mz hd] with p hp
    let v := fun w => z (turn w p).1
    have bad := exceptions (v := v) hp
    filter_upwards [param_avoids mz hd bad] with q hq
    intro h0
    apply hq
    refine ⟨?_,h0⟩
    intro w
    unfold param v
    linarith [hz (turn w p).1,hz q]
  exact ((Measure.ae_ae_comm (p := fun p q => change (obj z q) p ≠ 0)
      (measurableSet_eq_fun mc measurable_const).compl).mp h).exists

/-- The main sufficiency direction of the invariant cut theorem. -/
theorem cuts_of_code [Nonempty I] (hG : ∀ g ∈ G, ∀ i, MeasurePreserving g (μ i) (μ i))
    (mz : Measurable z) (hd : DiffuseCode μ z) (sz : Invariant G z) : Cuts μ G := by
  obtain ⟨q,hq⟩ := exists_obj mz.norm (norm_code hd) (fun _ => norm_nonneg _)
  apply cuts_of_change hG (obj_meas mz.norm q) (obj_bound (fun x => norm_nonneg (z x)) q) _ hq
  intro g hg x
  simp only [obj,sz g hg]


end Cube
end EquivariantThinning
