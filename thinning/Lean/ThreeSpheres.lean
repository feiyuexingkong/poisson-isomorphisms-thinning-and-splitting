module

public import SO3Action
public import FiniteHead

@[expose] public section

/-!
# Three labelled spheres

Both minima are attained. The improving rule has an explicit density
on the first sphere and on its complement.
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Label
namespace Three
open TV Counts Pair EquivariantThinning.Ordering

def weights (i : Fin 3) : ℝ := if i = 0 then 1/5 else 2/5

lemma low (i : Fin 3) : 1/5 ≤ weights i := by unfold weights; split <;> norm_num

lemma hw : Weights weights := by
  refine ⟨fun i => (by norm_num : (0:ℝ) ≤ 1/5).trans (low i),?_⟩
  have h := hasSum_fintype weights
  norm_num [Fin.sum_univ_succ,weights] at h
  exact h

def μ := clouds (tags (Fin 3)) weights

instance : IsProbabilityMeasure μ := probability _ hw
instance : NullSingletonClass μ := diffuse _ _

lemma obstruction : tau μ action = 9/25 := by
  rw [μ,sphere_tau (tags _).injective hw,energy,tsum_fintype]
  norm_num [Fin.sum_univ_succ,weights]

def K : Set World := {x | x.1 = tags (Fin 3) 0}

lemma kept_set : InvariantSet action K := by
  refine ⟨measurableSet_eq_fun measurable_fst measurable_const,?_⟩
  rintro _ ⟨g,hg,rfl⟩ _
  exact Iff.rfl

lemma first_mass : μ.real K = 1/5 := by
  have h (i : Fin 3) (x : Ball) : (tags _ i,x) ∈ K ↔ i ∈ ({0} : Set (Fin 3)) :=
    (tags _).injective.eq_iff
  rw [μ,clouds,part_eq hw kept_set.meas h,part_singleton]
  norm_num [weights]

lemma rest_mass : μ.real Kᶜ = 4/5 := by
  rw [measureReal_compl kept_set.meas,first_mass]
  norm_num [Measure.real]

def p : Counts.Seq
  | 0 => 0
  | 1 => 1/2
  | 2 => 1/2
  | _+3 => 0

def q := binary (21/50)

lemma hp : Law p := by
  constructor
  · rintro (_|(_|(_|n))) <;> norm_num [p]
  · have h : HasSum p (before p 3) := by
      refine hasSum_sum_of_ne_finset_zero (fun i hi => ?_)
      have l : 3 ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
      rcases i with _|(_|(_|i)) <;> first | omega | rfl
    norm_num [before,Finset.sum_range_succ,p] at h
    exact h

lemma enough : supply μ p forward K = 8/25 := by
  have e : covered forward \ K ×ˢ K = covered forward := by
    refine sdiff_eq_self_iff_disjoint.mpr (disjoint_left.mpr ?_)
    rintro ⟨x,y⟩ ⟨hx,hy⟩ c
    have h : (x,y) ∈ (covered forward)ᶜ := by
      rw [forward_covers]
      exact Eq.trans (show x.1 = tags (Fin 3) 0 from hx) (show y.1 = tags (Fin 3) 0 from hy).symm
    exact h c
  have h := obstruction
  rw [tau_maximal (forward_maximal μ),measureReal_compl (covered_meas forward_admissible.1),
    show (μ.prod μ).real univ = 1 by simp [Measure.real]] at h
  rw [supply_explicit μ hp,e]
  norm_num [p]
  linarith only [h]

lemma bound {T : Cloud World → Cloud World} (ht : Thinning action T) :
    μ.real (kept T) * (2/25) +
      max (1/10 - 1/2 * μ.real (kept T)) 0 ≤ loss μ p q T := by
  have a := ((cost_bracket hp (forward_maximal μ) (kept_meas ht) (21/50)).1).trans
    (singleton_lower (forward_maximal μ) ht hp (by norm_num) (by norm_num))
  norm_num [candidate,shortfall,p,obstruction] at a
  exact a

theorem constant_minimum :
    IsLeast {d : ℝ | ∃ T, Thinning action T ∧ Constant μ T ∧ loss μ p q T = d}
      (2/25) := by
  constructor
  · have k : InvariantSet action univ :=
      ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩
    have h := singleton_attained (ν := μ) (G := action) (preserving _ _) (statistic _ hw) (forward_maximal μ) k hp
      (s := 21/50) (by norm_num) (by norm_num [p])
    obtain ⟨T,ht,e,d⟩ := h.1
    refine ⟨T,ht,Or.inr (by simp [e,Measure.real]),?_⟩
    rw [q,d,cost,supply_explicit μ hp]
    norm_num [p,Measure.real]
  · rintro _ ⟨T,ht,h,rfl⟩
    have z := bound ht
    rcases h with e|e <;> rw [e] at z <;> norm_num at z <;> linarith

lemma global_lower {T : Cloud World → Cloud World} (ht : Thinning action T) :
    2/125 ≤ loss μ p q T := by
  have z := bound ht
  rcases eq_or_lt_of_le (show 0 ≤ μ.real (kept T) from measureReal_nonneg) with e|e
  · rw [← e] at z
    norm_num at z
    linarith
  · have x : μ.real (kept T) ∈ massSet μ action :=
      ⟨_,⟨kept_meas ht,kept_stable ht⟩,rfl⟩
    rw [μ,sphere_mass (tags _).injective hw] at x
    have l : 1/5 ≤ μ.real (kept T) := no_small_subsums hw low x e
    linarith only [z,l,le_max_right (1/10 - 1/2 * μ.real (kept T)) 0]

theorem improving_rule :
    ∃ T, Thinning action T ∧ kept T = K ∧ loss μ p q T = 2/125 ∧
      ∀ B, MeasurableSet B → (∅ : Cloud World) ∉ B →
        (process μ p).real (T ⁻¹' B) =
          1/2 * μ.real (K ∩ single ⁻¹' B) + 2/5 * μ.real (Kᶜ ∩ single ⁻¹' B) := by
  obtain ⟨T,ht,e,h⟩ := singleton_map (ν := μ) (G := action) (preserving _ _) (statistic _ hw) (forward_maximal μ)
    kept_set hp (t := 1) zero_le_one le_rfl
  have law (B) (m : MeasurableSet B) (no : (∅ : Cloud World) ∉ B) :
      (process μ p).real (T ⁻¹' B) =
        1/2 * μ.real (K ∩ single ⁻¹' B) + 2/5 * μ.real (Kᶜ ∩ single ⁻¹' B) := by
    rw [h B m no,enough,exterior,rest_mass,p]
    ring
  refine ⟨T,ht,e,le_antisymm ?_ (global_lower ht),law⟩
  have a := out_prob μ hp ht
  have b := process_probability μ (binary_law (s := 21/50) (by norm_num) (by norm_num))
  unfold q loss
  refine dist_noempty ∅ fun B mb no => ?_
  let A := single ⁻¹' B
  have m : MeasurableSet A := mb.preimage measurable_single
  have total : μ.real A = μ.real (K ∩ A) + μ.real (Kᶜ ∩ A) := by
    have d : Disjoint (K ∩ A) (Kᶜ ∩ A) := disjoint_left.mpr fun _ x y => y.1 x.1
    rw [← measureReal_union d (kept_set.meas.compl.inter m),← union_inter_distrib_right,
      union_compl_self,univ_inter]
  have l : μ.real (K ∩ A) ≤ 1/5 := (measureReal_mono inter_subset_left).trans_eq first_mass
  have r : μ.real (Kᶜ ∩ A) ≤ 4/5 := (measureReal_mono inter_subset_left).trans_eq rest_mass
  rw [binary_noempty μ (by norm_num) (by norm_num) mb no,measureReal_def,
    Measure.map_apply ht.meas mb]
  change |(process μ p).real (T ⁻¹' B) - 21/50 * μ.real A| ≤ _
  rw [law B mb no,total,abs_le]
  constructor <;> linarith only [l,r,show 0 ≤ μ.real (K ∩ A) from measureReal_nonneg,
    show 0 ≤ μ.real (Kᶜ ∩ A) from measureReal_nonneg]

theorem global_minimum :
    IsLeast {d : ℝ | ∃ T, Thinning action T ∧ loss μ p q T = d} (2/125) := by
  obtain ⟨T,ht,_,d,_⟩ := improving_rule
  refine ⟨⟨T,ht,d⟩,?_⟩
  rintro _ ⟨U,hU,rfl⟩
  exact global_lower hU

end Three
end Label
end EquivariantThinning
