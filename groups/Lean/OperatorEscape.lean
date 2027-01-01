module

public import OperatorCompact

@[expose] public section

/-!
# Escape from compact sets for an unbounded group of linear maps

Rescale the operators into a compact annulus. A nonzero limiting operator
has a Haar-null kernel. Outside that kernel the original images tend to
infinity along the extracted subsequence.
-/

open MeasureTheory Set Filter Function TopologicalSpace Multiplicative Metric
open scoped Topology
noncomputable section
namespace PoissonGroups
namespace Affine

variable {F E : Type*} [NontriviallyNormedField F] [ProperSpace F]
    [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
    {M : Subgroup (Operators F E)}

lemma rescaled (h : ¬ IsCompact (M.topologicalClosure : Set (Operators F E))) :
    ∃ (g : ℕ → Operators F E) (d : ℕ → F) (L : E →L[F] E),
      (∀ n, g n ∈ M) ∧ L ≠ 0 ∧
      (∀ n, ‖d n‖ * (n:ℝ) ≤ 1) ∧
      Tendsto (fun n => d n • (g n).val) atTop (𝓝 L) := by
  have := FiniteDimensional.proper F (E →L[F] E)
  have out (n : ℕ) : ∃ g ∈ M, (n:ℝ) < ‖g.val‖ := by
    by_contra! bad
    exact h (compact_closure_of_bound M n bad)
  choose g mg hg using out
  obtain ⟨c,hc⟩ := NormedField.exists_one_lt_norm F
  choose d _ hd low _ using (fun n => rescale_to_shell hc zero_lt_one
    (show (g n).val ≠ 0 from norm_pos_iff.mp ((Nat.cast_nonneg n).trans_lt (hg n))))
  let U := closedBall (0 : E →L[F] E) 1 ∩ {T | 1 / ‖c‖ ≤ ‖T‖}
  have cp : IsCompact U := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have mem (n) : d n • (g n).val ∈ U :=
    ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact (hd n).le),low n⟩
  obtain ⟨L,hL,φ,mono,conv⟩ := cp.tendsto_subseq mem
  have ne : L ≠ 0 := norm_pos_iff.mp
    ((one_div_pos.mpr (zero_lt_one.trans hc)).trans_le hL.2)
  refine ⟨g ∘ φ,d ∘ φ,L,fun n => mg _,ne,?_,conv⟩
  intro n
  have le : (n:ℝ) ≤ ‖(g (φ n)).val‖ :=
    le_trans (by exact_mod_cast mono.id_le n) (hg (φ n)).le
  refine (mul_le_mul_of_nonneg_left le (norm_nonneg (d (φ n)))).trans ?_
  rw [← norm_smul]
  exact (hd _).le

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  (η : Measure (V E)) [η.IsHaarMeasure]

theorem escape (h : ¬ IsCompact (M.topologicalClosure : Set (Operators F E))) :
    ∃ g : ℕ → Operators F E, (∀ n, g n ∈ M) ∧
      ∀ᵐ x ∂η, Tendsto (fun n => ‖toAdd (lin (g n) x)‖) atTop atTop := by
  obtain ⟨g,d,L,mg,ne,bd,conv⟩ := rescaled h
  let P := (LinearMap.ker L.toLinearMap).toAffineSubspace
  have nt : P ≠ ⊤ := by
    intro e
    have e' := LinearMap.ker_eq_top.mp (Submodule.toAffineSubspace_eq_top.mp e)
    exact ne (ContinuousLinearMap.ext fun x => congrArg (fun f : E →ₗ[F] E => f x) e')
  refine ⟨g,mg,?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (flat_null η P nt)] with z hz
  let x := toAdd z
  have hp : 0 < ‖L x‖ := norm_pos_iff.mpr hz
  let δ := ‖L x‖ / 2
  have hp' : 0 < δ := half_pos hp
  have me : Continuous (fun T : E →L[F] E => ‖T x‖) :=
    (continuous_id.clm_apply continuous_const).norm
  have big := ((me.tendsto L).comp conv).eventually (lt_mem_nhds (half_lt_self hp))
  apply Filter.tendsto_atTop.2
  intro r
  have lim : Tendsto (fun n : ℕ => (n:ℝ) * δ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp'
  filter_upwards [big,lim.eventually (eventually_ge_atTop r)] with n hn hr
  change δ < ‖d n • (g n).val x‖ at hn
  rw [norm_smul] at hn
  change r ≤ ‖(g n).val x‖
  refine hr.trans ((mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg n)).trans ?_)
  rw [← mul_assoc,mul_comm (n:ℝ)]
  exact mul_le_of_le_one_left (norm_nonneg _) (bd n)

end Affine
end PoissonGroups
