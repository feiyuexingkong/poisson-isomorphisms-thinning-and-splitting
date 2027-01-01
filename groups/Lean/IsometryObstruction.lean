module

public import Reflections
public import SplittingObstruction

@[expose] public section

/-!
# No splitting invariant under all isometries

This covers all proper nondiscrete ultrametric normed abelian groups.
The hypothesis of equivariance is separate for each surjective
isometry. The null set may depend on that isometry.
-/

open MeasureTheory Set Function Filter Metric TopologicalSpace
open scoped ENNReal Topology

noncomputable section
namespace PoissonGroups
namespace Local

variable {S : Type*} [NormedAddCommGroup S] [ProperSpace S]
  [MeasurableSpace S] [BorelSpace S]

lemma small_ball (η : Measure S) [IsFiniteMeasureOnCompacts η] [NullSingletonClass η]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ (a+b)*η.real (closedBall 0 r) ≤ 1 ∧
      (a+b)^3 * η.real (closedBall 0 r) < a*b := by
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  let B (n : ℕ) := closedBall (0:S) (r n)
  have hr (n) : 0 < r n := by unfold r; positivity
  have h : Antitone B := by
    intro i j h
    apply closedBall_subset_closedBall
    exact one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1) (by exact_mod_cast (Nat.add_le_add_right h 1))
  have eq : ⋂ n, B n = {0} := by
    ext x
    rw [mem_iInter,mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      have d := dist_pos.mpr hne
      obtain ⟨n,hn⟩ := exists_nat_gt (1 / dist x 0)
      have hn' : 1 / dist x 0 < (n:ℝ)+1 := by linarith
      have le := (le_div_iff₀ (show 0 < (n:ℝ)+1 by positivity)).mp (mem_closedBall.mp (hx n))
      linarith [(div_lt_iff₀ d).mp hn']
    · rintro rfl n
      exact mem_closedBall_self (hr n).le
  have z := tendsto_measure_iInter_atTop (μ := η)
    (s := B) (fun _ => measurableSet_closedBall.nullMeasurableSet) h
    ⟨0,(isCompact_closedBall _ _).measure_lt_top.ne⟩
  rw [eq,measure_singleton] at z
  have t : Tendsto (fun n => η.real (B n)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,Function.comp_def,measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp z
  have t1 := t.const_mul (a+b)
  have t2 := t.const_mul ((a+b)^3)
  rw [mul_zero] at t1 t2
  obtain ⟨n,h1,h2⟩ := ((t1.eventually (gt_mem_nhds zero_lt_one)).and
    (t2.eventually (gt_mem_nhds (mul_pos ha hb)))).exists
  exact ⟨r n,hr n,le_of_lt h1,h2⟩

variable [SecondCountableTopology S] {η : Measure S} [η.IsAddHaarMeasure]
  {μ : Measure (Config S)} {F H : Config S → Config S} {a b : ℝ}

/-- The negative assertion of the full-isometry theorem. -/
theorem no_full_isometry_split (u : Strong S) (hnd : ¬ DiscreteTopology S)
    (ha : 0 < a) (hb : 0 < b) (s : Config.Split η a b μ F H)
    (comm : ∀ f : S → S, Isometry f → Surjective f → Config.Commutes f F μ) : False := by
  have : (𝓝[≠] (0:S)).NeBot := ⟨fun h => hnd
    (discreteTopology_iff_isOpen_singleton_zero.mpr
      ((isOpen_singleton_iff_punctured_nhds 0).mpr h))⟩
  have : NullSingletonClass η := inferInstance
  obtain ⟨r,hr,hs,ht⟩ := small_ball η ha hb
  let D := disk u hr
  have cp : IsCompact (D : Set S) := isCompact_closedBall _ _
  have op : IsOpen (D : Set S) := open_disk u hr
  have md := op.measurableSet
  have bd : Config.bounded (D : Set S) := ⟨_,cp,Subset.rfl⟩
  have hp : 0 < η.real D := ENNReal.toReal_pos (op.measure_pos η ⟨0,D.zero_mem⟩).ne'
    cp.measure_lt_top.ne
  have := prob_total D η op cp
  exact s.obstruction ha hb bd md hp hs ht (probability D η)
    (refl_meas D md) (trans_meas D md) (refl_fix D) (trans_fix D)
    (fun k => (trans_iso u hr k).injective) (interchange D η md)
    (fun k => comm _ (refl_iso u hr k) (refl_onto D k))
    (fun k => comm _ (trans_iso u hr k) (trans_onto D k))

end Local
end PoissonGroups
