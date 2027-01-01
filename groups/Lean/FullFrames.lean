module

public import RigidTransport
public import FiniteFrames

@[expose] public section

/-!
# Full isometry frames from uniform local models
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E]

variable {η : Measure E} {n : ℕ}

namespace OrderedDomain

variable (U : OrderedDomain E n)

def describe (Q : Config E) (x : Fin n → E) := x ∈ U.A ∧ ofCloud (sample x) = Q

lemma test [Nonempty E] : MeasurableSet {p : Config E × (Fin n → E) | U.describe p.1 p.2} :=
  (U.opened.measurableSet.preimage measurable_snd).inter
    (measurableSet_eq_fun (measurable_ofCloud.comp (measurable_sample.comp measurable_snd))
      measurable_fst)

omit [ProperSpace E] [BorelSpace E] [MeasurableSpace E] in
lemma uniq (Q : Config E) (x y : Fin n → E) (hx : U.describe Q x) (hy : U.describe Q y) :
    x = y := by
  have e : sample x = sample y := by
    apply IIDCloud.Cloud.ext
    exact Finset.coe_injective (congrArg Config.pts (hx.2.trans hy.2.symm))
  obtain ⟨π,rfl⟩ := perm_of_sample_eq (U.inj hx.1) (U.inj hy.1) e
  have hh := U.perm x hx.1 π hy.1
  subst π
  rfl

omit [ProperSpace E] [BorelSpace E] [MeasurableSpace E] in
lemma elem {Q : Config E} {x : Fin n → E} (hx : U.describe Q x) {z : E} :
    z ∈ Q.pts ↔ ∃ i, x i = z := by
  rw [← hx.2]
  exact mem_sample (U.inj hx.1)

omit [ProperSpace E] [BorelSpace E] [MeasurableSpace E] in
lemma holds {Q : Config E} {x : Fin n → E} (hx : U.describe Q x) (g : E ≃ᵢ E) :
    U.describe (carry g Q) (g ∘ x) := by
  refine ⟨U.action x hx.1 g,?_⟩
  apply Config.ext
  ext z
  change z ∈ (sample _).pts ↔ ∃ y ∈ Q.pts, g y = z
  rw [mem_sample (U.inj (U.action x hx.1 g))]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨x i,(U.elem hx).mpr ⟨i,rfl⟩,rfl⟩
  rintro ⟨y,hq,rfl⟩
  obtain ⟨i,rfl⟩ := (U.elem hx).mp hq
  exact ⟨i,rfl⟩

def family := {Q | ∃ x, U.describe Q x}

variable [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η]

omit [BorelSpace E] in
lemma positive (o : E) : ∃ d : ℝ, 0 < d ∧ (Measure.pi (fun _ : Fin n => η))
    {x | (∀ i, x i ∈ closedBall o d) ∧ ofCloud (sample x) ∈ U.family} ≠ 0 := by
  obtain ⟨c,hc⟩ := U.ne
  obtain ⟨R,hR⟩ := (finite_range c).isBounded.subset_closedBall o
  refine ⟨|R|+1,by positivity,?_⟩
  let V := U.A ∩ ball c 1
  have mo : IsOpen V := U.opened.inter isOpen_ball
  have ne : V.Nonempty := ⟨c,hc,mem_ball_self zero_lt_one⟩
  have hp : 0 < (Measure.pi (fun _ : Fin n => η)) V := mo.measure_pos _ ne
  apply ne_of_gt
  apply hp.trans_le
  apply measure_mono
  intro x hx
  refine ⟨fun i => mem_closedBall.mpr ?_,x,hx.1,rfl⟩
  have hi := (dist_le_pi_dist x c i).trans_lt (mem_ball.mp hx.2)
  linarith [mem_closedBall.mp (hR ⟨i,rfl⟩),dist_triangle (x i) (c i) o,le_abs_self R]

include U in
theorem frames (S : Scene η) (all : S.moves = univ) (hn : 3 ≤ n) :
    Nonempty (FrameFamily S) := by
  have : Nonempty E := ⟨S.o⟩
  let i := (⟨0,by omega⟩ : Fin n)
  obtain ⟨F,mf,mb,ho,he⟩ := U.transport S.o (fun x => by
    obtain ⟨g,_,hg⟩ := S.trans x
    exact ⟨g,hg⟩) i
  obtain ⟨f,m,hf⟩ := pick_unique (R := U.describe) U.test U.uniq
  refine ⟨⟨n,by omega,U.u,U.pos.le,U.family,unique_graph (R := U.describe) U.test U.uniq,
    ?_,?_,?_,(fun Q => F (f Q)),mf.comp ((m.comp measurable_fst).prodMk measurable_snd),
    mb.comp ((m.comp measurable_fst).prodMk measurable_snd),
    fun _ _ => by rw [all]; exact mem_univ _,?_,?_,U.positive S.o⟩⟩
  · rintro Q ⟨x,hx⟩
    rw [← hx.2]
    exact (sample x).pts.finite_toSet
  · rintro Q ⟨x,hx⟩
    rw [← hx.2]
    exact (Set.ncard_coe_finset _).trans (card_sample (U.inj hx.1))
  · rintro Q ⟨x,hx⟩ y hy z hz
    obtain ⟨j,rfl⟩ := (U.elem hx).mp hy
    obtain ⟨k,rfl⟩ := (U.elem hx).mp hz
    exact U.small x hx.1 j k
  · rintro Q ⟨x,hx⟩
    rw [hf Q x hx,ho x hx.1]
    exact (U.elem hx).mpr ⟨i,rfl⟩
  rintro g _ Q ⟨x,hx⟩
  have h := U.holds hx g
  refine ⟨⟨_,h⟩,fun y => ?_⟩
  rw [hf _ _ h,hf _ _ hx,he x hx.1 g y]

end OrderedDomain

theorem full_frames [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η]
    [Nontrivial E] (S : Scene η) (all : S.moves = univ) (geo : Geodesic E)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r : ℝ} (models : ∀ o : E, Nonempty (ModelAt V o r)) (hr : 0 < r) :
    Nonempty (FrameFamily S) := by
  obtain ⟨n,hn,⟨U⟩⟩ := ordered_domain geo (rigidOpen models hr S.o geo)
  exact U.frames S all hn

end Homogeneous
