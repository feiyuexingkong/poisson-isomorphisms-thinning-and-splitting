module

public import BufferedLaw

@[expose] public section

/-!
# Resampling a selected ball

The unit collar is empty and no change to the ball can affect
selection, the frame, or the protected event. A countable partition
of possible centers reduces the conditional law to the calculation
inside a deterministic outer ball.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E]
variable {η : Measure E} {a : ℝ≥0} {μ : Measure (Config E)}
  {A : Set (Config E)} {V : Set (Cloud E)} {w : E} {r : ℝ}
  {g : Config E → E ≃ᵢ E}

def Collar (w : E) (r : ℝ) (g : Config E → E ≃ᵢ E) (A : Set (Config E)) :=
  ∀ X ∈ A, ∀ z ∈ X.pts, dist z (g X w) ≤ r+1 → dist z (g X w) ≤ r

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
lemma outer_ball (d : Collar w r g A) {z : E} (h : ∀ X ∈ A, dist (g X w) z < 1/2) :
    Buffered (closedBall z (r+1/2)) (closedBall w r) g A := by
  intro X hx
  rw [region_ball]
  constructor
  · intro y hy
    exact mem_closedBall.mpr ((dist_triangle y _ z).trans
      (add_le_add (mem_closedBall.mp hy) (h _ hx).le))
  intro y hy hv
  apply d X hx y hy
  linarith [mem_closedBall.mp hv,h X hx,dist_triangle y z (g X w),dist_comm z (g X w)]

def readBall (w : E) (r : ℝ) (g : Config E → E ≃ᵢ E) :=
  record (closedBall w r) isBounded_closedBall g

lemma readBall_meas (mg : Measurable (fun p : Config E × E => (g p.1).symm p.2)) :
    Measurable (readBall w r g) :=
  inChart_meas measurableSet_closedBall isBounded_closedBall mg measurable_id

theorem protected_law [NullSingletonClass η] (P : Poisson η a μ)
    (hp : η (closedBall w r) ≠ 0) (ma : MeasurableSet A)
    (mg : ∀ X ∈ A, MeasurePreserving (g X).symm η η)
    (s : Stable (closedBall w r) g A) (d : Collar w r g A)
    (c : Measurable (fun X => g X w))
    (m : Measurable (fun p : Config E × E => (g p.1).symm p.2)) (mv : MeasurableSet V) :
    μ (A ∩ readBall w r g ⁻¹' V) =
      μ A * process (onSet η (closedBall w r)) (a * η.real (closedBall w r)) V := by
  have : Nonempty E := ⟨w⟩
  let R (i : ℕ) := ball (denseSeq E i) (1/2)
  let H (i : ℕ) := A ∩ (fun X => g X w) ⁻¹' disjointed R i
  let T := readBall w r g ⁻¹' V
  have mt : MeasurableSet T := readBall_meas m mv
  have mh (i) : MeasurableSet (H i) :=
    ma.inter (c (MeasurableSet.disjointed (fun _ => measurableSet_ball) i))
  have cov : ⋃ i, H i = A := by
    simp only [H,← inter_iUnion,← preimage_iUnion,iUnion_disjointed]
    apply inter_eq_self_of_subset_left
    intro X _
    exact mem_iUnion.mpr ((denseRange_denseSeq E).exists_dist_lt (g X w) (by norm_num : (0:ℝ)<1/2))
  have dis : Pairwise (Disjoint on H) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (disjoint_disjointed R h) hx.2 hy.2
  have step (i : ℕ) : μ (H i ∩ T) =
      μ (H i) * process (onSet η (closedBall w r)) (a * η.real (closedBall w r)) V := by
    have a0 : Stable (closedBall w r) g (H i) := by
      rintro X ⟨hx,hi⟩ Y hy
      obtain ⟨q,e⟩ := s X hx Y hy
      refine ⟨⟨q,?_⟩,e⟩
      change g Y w ∈ disjointed R i
      rwa [e]
    have b0 : Collar w r g (H i) := fun X hx => d _ hx.1
    have t (X) (hx : X ∈ H i) : dist (g X w) (denseSeq E i) < 1/2 :=
      disjointed_subset R i hx.2
    exact buffered_law P measurableSet_closedBall isBounded_closedBall hp
      (fun X hx => mg X hx.1) a0 measurableSet_closedBall isBounded_closedBall (outer_ball b0 t)
      (mh i) (readBall_meas m) mv
  change μ (A ∩ T) = _
  rw [← cov,iUnion_inter,measure_iUnion (fun i j h => (dis h).mono
    inter_subset_left inter_subset_left) (fun i => (mh i).inter mt),
    measure_iUnion dis mh,← ENNReal.tsum_mul_right]
  exact tsum_congr step

end Homogeneous
