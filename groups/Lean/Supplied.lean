module

public import GeometryRequests
public import TokenLaw

@[expose] public section

/-!
# Correctness of the addresses and the exterior seed at a point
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


open PoissonGroups.Binary (unpack unpack_mp)

lemma valid {u : Source E} (h : p.Regular u.V X) :
    Valid u (request p.address u (p.exterior X) (p.observations X)) (p.observations X) := by
  have : Nonempty E := ⟨S.o⟩
  let d := p.exterior X
  let z := numbered S.o d
  let q := fun i => p.host u.V X (z i)
  have zmem (i) : z i ∈ d.pts := (numbered_good S.o (p.exterior_infinite h.1) i).1
  have pos (i) : position S.o d (z i) = i := (numbered_good S.o (p.exterior_infinite h.1) i).2
  have hq (i) : p.owner u.V X (z i) (q i) := p.host_wins h _
  have site (i) : q i ∈ (p.sites X).pts := (p.is_site _ _).mpr (p.owner_site (hq i))
  have addr (i) :
      request p.address u d (p.observations X) i = (p.rank X (q i),p.slot X (q i) d (z i),0) := by
    have e := p.sent_to (hq i) (zmem i)
    rw [show position S.o (p.exterior X) (z i) = i from pos i] at e
    exact e
  constructor
  · intro i j he
    rw [addr,addr] at he
    obtain ⟨e,f⟩ := Prod.ext_iff.mp he
    have eq : q i = q j := position_inj _ _ (site i) (site j) e
    have v : p.slot X (q i) d (z i) = p.slot X (q j) d (z j) := (Prod.ext_iff.mp f).1
    rw [eq] at v
    exact numbered_injective S.o (p.exterior_infinite h.1)
      (p.slot_inj X _ d (zmem i) (zmem j) v)
  intro i
  rw [show request p.address u (p.exterior X) (p.observations X) i = _ from addr i]
  change p.observations X (p.rank X (q i)) ∈ u.V
  rw [p.observation_rank (site i)]
  exact (p.live_iff.mp (hq i).1).2

open scoped Classical in
def supply (u : Source E) (X : Config E) (z : E) :=
  let q := p.host u.V X z
  if p.owner u.V X z q then
    (unpack (u.seed (p.box X q))).2 (p.slot X q (p.exterior X) z,0) else 0

lemma supply_at {u : Source E} (h : p.owner u.V X z q) :
    p.supply u X z = (unpack (u.seed (p.box X q))).2 (p.slot X q (p.exterior X) z,0) := by
  simp only [supply,p.host_of h,h,↓reduceIte]

lemma local_supply {u : Source E} (h : p.owner u.V X z q)
    (e : Agree z (p.span+p.b+2*dist q z) X Y) :
    p.supply u X z = p.supply u Y z := by
  have a := p.owner_site h
  have hy := p.owner_forward u.test h (e.mono (by
    linarith [p.b_pos,show 0 ≤ dist q z from dist_nonneg]))
  have b : Agree q p.span X Y := e.within (by
    linarith [p.b_pos,show 0 ≤ dist q z from dist_nonneg])
  have c : Agree q (dist z q) (p.exterior X) (p.exterior Y) :=
    p.exterior_agree (e.within (by linarith [dist_comm z q]))
  rw [p.supply_at h,p.supply_at hy,p.box_agree a b,p.slot_agree a (p.small_range b) c]

lemma supply_eq {u : Source E} (h : p.Regular u.V X) (hz : z ∈ (p.exterior X).pts) :
    issued p.address u (p.exterior X) (p.observations X) (position S.o (p.exterior X) z) =
      p.supply u X z := by
  have a := p.host_wins h z
  have b := (p.is_site _ _).mpr (p.owner_site a)
  simp only [issued,send,comp_apply,p.sent_to a hz,PoissonGroups.Binary.openSeeds,
    p.observation_rank b,p.supply_at a]

end Layout
end Homogeneous
