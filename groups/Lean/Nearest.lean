module

public import Activity

@[expose] public section

/-!
# Nearest active site, with ties resolved by its label
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace Metric Bornology
open UniversalPoisson UniversalPoisson.Config FinitePoissonSplitting
open scoped ENNReal NNReal

noncomputable section
namespace Homogeneous
open IIDCloud
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] {η : Measure E}
variable {S : Scene η} {F : FrameFamily S} {r : ℝ}

namespace Layout
variable (p : Layout F r) {X Y : Config E} {q y : E}
variable [BorelSpace E] [ProperSpace E] {A B : Config E} {z : E} {V : Set (Cloud E)}


def ahead (X : Config E) (z q y : E) :=
  dist q z < dist y z ∨ (dist q z = dist y z ∧ p.label X q < p.label X y)

def wins (X A : Config E) (z q : E) :=
  q ∈ A.pts ∧ ∀ y ∈ A.pts, q ≠ y → p.ahead X z q y

lemma wins_unique (a : p.wins X A z q) (b : p.wins X A z y) : q = y := by
  by_contra n
  have m := a.2 _ b.1 n
  have t := b.2 _ a.1 (Ne.symm n)
  unfold ahead at m t
  rcases m with m|⟨e,m⟩ <;> rcases t with t|⟨f,t⟩ <;> linarith

lemma wins_dist (a : p.wins X A z q) (h : y ∈ A.pts) : dist q z ≤ dist y z := by
  by_cases e : q = y
  · rw [e]
  exact (a.2 _ h e).elim (fun h => h.le) (fun h => h.1.le)

lemma winner (X A : Config E) (z : E) (ha : A.pts.Nonempty)
    (inj : InjOn (p.label X) A.pts) : ∃ q, p.wins X A z q := by
  classical
  obtain ⟨x,hx⟩ := ha
  let C := A.pts ∩ closedBall z (dist x z)
  have h : C.Finite := A.locallyFinite _ isBounded_closedBall
  obtain ⟨v,hv,hmin⟩ := h.toFinset.exists_min_image (dist · z)
    ⟨x,h.mem_toFinset.mpr ⟨hx,mem_closedBall.mpr le_rfl⟩⟩
  simp only [Set.Finite.mem_toFinset] at hv hmin
  have best (y : E) (hy : y ∈ A.pts) : dist v z ≤ dist y z := by
    by_cases m : dist y z ≤ dist x z
    · exact hmin _ ⟨hy,mem_closedBall.mpr m⟩
    exact (mem_closedBall.mp hv.2).trans (le_of_not_ge m)
  let D := A.pts ∩ {y | dist y z = dist v z}
  have dh : D.Finite := h.subset fun _ hy => ⟨hy.1,
    mem_closedBall.mpr (le_trans (le_of_eq hy.2) (mem_closedBall.mp hv.2))⟩
  obtain ⟨q,hq,hle⟩ := dh.toFinset.exists_min_image (p.label X)
    ⟨v,dh.mem_toFinset.mpr ⟨hv.1,rfl⟩⟩
  simp only [Set.Finite.mem_toFinset] at hq hle
  refine ⟨q,hq.1,fun y hy ne => ?_⟩
  rcases (best y hy).lt_or_eq with m|m
  · exact Or.inl (lt_of_eq_of_lt hq.2 m)
  exact Or.inr ⟨Eq.trans hq.2 m,lt_of_le_of_ne (hle _ ⟨hy,m.symm⟩)
    (fun e => ne (inj hq.1 hy e))⟩

variable {T : Type*} [MeasurableSpace T] {f a : T → Config E} {b c d : T → E}

lemma ahead_meas (mf : Measurable f) (mb : Measurable b)
    (mc : Measurable c) (md : Measurable d) :
    MeasurableSet {t | p.ahead (f t) (b t) (c t) (d t)} :=
  (measurableSet_lt (mc.dist mb) (md.dist mb)).union
    ((measurableSet_eq_fun (mc.dist mb) (md.dist mb)).inter
      (measurableSet_lt (p.label_meas mf mc) (p.label_meas mf md)))

lemma wins_meas (mf : Measurable f) (ma : Measurable a)
    (mb : Measurable b) (mc : Measurable c) :
    MeasurableSet {t | p.wins (f t) (a t) (b t) (c t)} := by
  have h := Config.point_exists (P := fun u : T × E => c u.1 ≠ u.2 ∧
    ¬ p.ahead (f u.1) (b u.1) (c u.1) u.2) ma
    ((measurableSet_eq_fun (mc.comp measurable_fst) measurable_snd).compl.inter
      (p.ahead_meas (mf.comp measurable_fst) (mb.comp measurable_fst)
        (mc.comp measurable_fst) measurable_snd).compl)
  convert (Config.mem_graph.preimage (ma.prodMk mc)).inter h.compl using 1
  ext t
  simp [wins]

lemma choose_winner :
    ∃ g : Config E × Config E × E → E, Measurable g ∧
      ∀ t q, p.wins t.1 t.2.1 t.2.2 q → g t = q := by
  have : Nonempty E := ⟨S.o⟩
  exact pick_unique (R := fun (t : Config E × Config E × E) q =>
    p.wins t.1 t.2.1 t.2.2 q)
    (p.wins_meas measurable_fst.fst measurable_fst.snd.fst measurable_fst.snd.snd measurable_snd)
    (fun _ _ _ => p.wins_unique)

def nearest (X A : Config E) (z : E) := p.choose_winner.choose (X,A,z)

lemma nearest_meas (mf : Measurable f) (ma : Measurable a) (mb : Measurable b) :
    Measurable (fun t => p.nearest (f t) (a t) (b t)) :=
  p.choose_winner.choose_spec.1.comp (mf.prodMk (ma.prodMk mb))

lemma nearest_of (h : p.wins X A z q) : p.nearest X A z = q :=
  p.choose_winner.choose_spec.2 _ _ h

lemma nearest_wins (a : A.pts.Nonempty) (inj : InjOn (p.label X) A.pts) (z : E) :
    p.wins X A z (p.nearest X A z) := by
  obtain ⟨q,hq⟩ := p.winner X A z a inj
  rwa [p.nearest_of hq]

end Layout
end Homogeneous
