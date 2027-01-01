module

public import PairColors

@[expose] public section

/-! # A bipartite event with arbitrary degree up to one half -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Pairs
open Roles Trial



variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {s : ℝ}

structure Binary (ν : Measure S) (s : ℝ) where
  colors : Paint ν 2
  T : Graph S
  off : ∀ x y, colors.c x = colors.c y → T.edge x y = 0
  prob : Regular ν T (s/2)
  lo : 0 ≤ s
  hi : s ≤ 1

def accept (s : ℝ) (x y : Seed) : ℝ :=
  (1-matched (shade 2) (x (0,0,0)) (y (0,0,0))) *
    gate 0 s (x (1,0,0) + y (1,0,0))

lemma accept_meas (s : ℝ) : Measurable (uncurry (accept s)) := by
  have m (k : Key) : Measurable (fun z : Seed × Seed => z.1 k) :=
    (measurable_pi_apply _).comp measurable_fst
  have n (k : Key) : Measurable (fun z : Seed × Seed => z.2 k) :=
    (measurable_pi_apply _).comp measurable_snd
  have l : Measurable (fun z : Seed × Seed =>
      matched (shade 2) (z.1 (0,0,0)) (z.2 (0,0,0))) :=
    (matched_meas (shade_meas 2)).comp ((m _).prodMk (n _))
  unfold accept uncurry
  exact (measurable_const.sub l).mul ((gate_meas _ _).comp ((m _).add (n _)))

lemma fixed_first {X : Type*} [MeasurableSpace X] {g : X → X → ℝ}
    (mg : Measurable (uncurry g)) (x : X) : Measurable (g x) :=
  mg.comp measurable_prodMk_left

lemma joined {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {g : X → X → ℝ}
    (mg : Measurable (uncurry g)) {d : Y → X} (md : Measurable d) :
    Measurable (uncurry (fun x y => g (d x) (d y))) :=
  mg.comp ((md.comp measurable_fst).prodMk (md.comp measurable_snd))

set_option maxHeartbeats 600000 in
lemma accept_integral (lo : 0 ≤ s) (hi : s ≤ 1) (x : Seed) :
    (∫ y, accept s x y ∂bank) = s/2 := by
  let A (y : Seed) := matched (shade 2) (x (0,0,0)) (y (0,0,0))
  let B (y : Seed) := gate 0 s (x (1,0,0) + y (1,0,0))
  have ma : Measurable A := (fixed_first (matched_meas (shade_meas 2)) (x (0,0,0))).comp (measurable_pi_apply (0,0,0))
  have mb : Measurable B :=
    (gate_meas 0 s).comp (measurable_const.add (measurable_pi_apply (1,0,0)))
  have m : Measurable (accept s x) := fixed_first (accept_meas s) x
  let sel : Tags 1 → Address 1 := fun _ => (0,(0,0,0))
  have f : (∫ z, B (z 0) * (1-A (z 0)) ∂iid bank 1) =
      s * ∫ z, (1-A (z 0)) ∂iid bank 1 := by
    refine fresh_factor (p := fun z => B (z 0)) (f := fun z => 1-A (z 0))
      (s := sel) measurable_const (mb.comp (measurable_pi_apply _)) (fun _ => hit_norm _ _)
      (measurable_const.sub (ma.comp (measurable_pi_apply _))) ?_ ?_ ?_
    · intro z
      unfold A matched
      split <;> simp
    · intro z _
      have e (u : ℝ) : B (put z (sel (tags z)) u 0) = gate 0 s (x (1,0,0) + u) := by
        simp [B,sel,put]
      simp_rw [e]
      exact (gate_mean le_rfl hi lo _).trans (sub_zero _)
    · intro z _ u
      simp [A,sel,put]
  have h : Measurable (matched (shade 2) (x (0,0,0))) :=
    (matched_meas (shade_meas 2)).comp measurable_prodMk_left
  have a : (∫ y, A y ∂bank) = 1/2 :=
    (pull (bank_eval (0,0,0)) h).trans (by simpa using shade_integral (k := 2) (by decide) (x (0,0,0)))
  have ia := EquivariantThinning.Boxes.int_bdd (μ := bank) ma (fun y => by
    unfold A matched; split <;> simp)
  have l : (∫ z, 1-A (z 0) ∂iid bank 1) = ∫ y, 1-A y ∂bank :=
    avg_vertex (g := fun y => 1-A y) 0 (measurable_const.sub ma)
  rw [← avg_vertex (ν := bank) (0 : Fin 1) m]
  have e (z : Tuple Seed 1) : accept s x (z 0) = B (z 0)*(1-A (z 0)) := mul_comm _ _
  simp_rw [e]
  rw [f,l,integral_sub (integrable_const _) ia,integral_const,probReal_univ,one_smul,a]
  ring

def binary (d : Source ν) (lo : 0 ≤ s) (hi : s ≤ 1) : Binary ν s where
  colors := colors d (by decide)
  T := {
    edge := fun x y => accept s (d.read x) (d.read y)
    meas := joined (accept_meas s) d.unpack.measurable
    symm := fun x y => by
      unfold accept matched
      simp [eq_comm,add_comm]
    binary := fun x y => by
      unfold accept matched gate hit
      simp only [Set.indicator]
      split_ifs <;> simp
  }
  off x y e := by
    change shade 2 (d.read x (0,0,0)) = shade 2 (d.read y (0,0,0)) at e
    change accept s _ _ = _
    simp only [accept,matched,e,ite_true,sub_self,zero_mul]
  prob x := by
    have m : Measurable (accept s (d.read x)) := fixed_first (accept_meas s) (d.read x)
    exact (pull d.unpack m).trans (accept_integral lo hi _)
  lo := lo
  hi := hi

namespace Binary
variable (D : Binary ν s)

lemma two {x y z : S} (h : D.colors.c x ≠ D.colors.c y) (u : D.colors.c x ≠ D.colors.c z) :
    D.colors.c y = D.colors.c z := by
  have hx := D.colors.pos x
  have hy := D.colors.pos y
  have hz := D.colors.pos z
  have lx := D.colors.le x
  have ly := D.colors.le y
  have lz := D.colors.le z
  omega

def blocked : Graph S where
  edge x y := D.colors.unlike.edge x y - D.T.edge x y
  meas := by
    change Measurable (fun x : S × S => D.colors.unlike.edge x.1 x.2 - D.T.edge x.1 x.2)
    exact (D.colors.unlike.proj measurable_fst measurable_snd).sub
      (D.T.proj measurable_fst measurable_snd)
  symm x y := congrArg₂ (· - ·) (D.colors.unlike.symm x y) (D.T.symm x y)
  binary x y := by
    by_cases e : D.colors.c x = D.colors.c y
    · simp [Paint.unlike,D.colors.like,e,D.off x y e]
    · rcases D.T.binary x y with h|h <;> simp [Paint.unlike,D.colors.like,e,h]

lemma blocked_regular [IsProbabilityMeasure ν] : Regular ν D.blocked ((1-s)/2) := by
  intro x
  have i (G : Graph S) : Integrable (G.edge x) ν :=
    G.edge_it (x := fun _ => x) measurable_const measurable_id
  change (∫ y, D.colors.unlike.edge x y - D.T.edge x y ∂ν) = _
  rw [integral_sub (i _) (i _)]
  change D.colors.unlike.degree ν x - D.T.degree ν x = _
  rw [D.colors.unlike_regular x,D.prob x]
  norm_num
  ring

end Binary

end Pairs
end FinitePoissonSplitting
