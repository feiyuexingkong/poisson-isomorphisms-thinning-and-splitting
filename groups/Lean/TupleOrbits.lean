module

public import GeodesicVolume

@[expose] public section

/-!
# Orbit measurability for the full isometry group of a proper metric space
-/

open Metric Set Function TopologicalSpace
noncomputable section
namespace Homogeneous

variable {M : Type*} [MetricSpace M] {ι : Type*}

/-- Characterize an isometry and its inverse by mixed distances alone.
This is closed in the topology of pointwise convergence. -/
private def RigidPair (p : (M → M) × (M → M)) : Prop :=
  ∀ x y : M, dist (p.1 x) y = dist x (p.2 y)

private lemma RigidPair.equiv {p : (M → M) × (M → M)} (h : RigidPair p) :
    ∃ g : M ≃ᵢ M, ∀ x, g x = p.1 x := by
  have l : LeftInverse p.2 p.1 := fun x =>
    (dist_eq_zero.mp ((h x (p.1 x)).symm.trans (dist_self _))).symm
  have r : RightInverse p.2 p.1 := fun y =>
    dist_eq_zero.mp ((h (p.2 y) y).trans (dist_self _))
  have d : Isometry p.1 := Isometry.of_dist_eq fun x y =>
    (h x (p.1 y)).trans (by rw [l y])
  exact ⟨⟨⟨p.1,p.2,l,r⟩,d⟩,fun _ => rfl⟩

private lemma rigidPair_closed : IsClosed {p : (M → M) × (M → M) | RigidPair p} := by
  unfold RigidPair
  simp only [ofPred_forall]
  exact isClosed_iInter (fun x => isClosed_iInter (fun y =>
    isClosed_eq (((continuous_apply x).comp continuous_fst).dist continuous_const)
      (continuous_const.dist ((continuous_apply y).comp continuous_snd))))

private def cage (o : M) (R : ℝ) :=
  {p : (M → M) × (M → M) | RigidPair p ∧ dist (p.1 o) o ≤ R}

variable [ProperSpace M]

private lemma cage_compact (o : M) (R : ℝ) : IsCompact (cage o R) := by
  have hc : IsClosed (cage o R) :=
    rigidPair_closed.inter (isClosed_le
      (((continuous_apply o).comp continuous_fst).dist continuous_const) continuous_const)
  have C : IsCompact {f : M → M | ∀ x, f x ∈ closedBall o (dist x o + R)} :=
    isCompact_pi_infinite (fun x => isCompact_closedBall o _)
  apply (C.prod C).of_isClosed_subset hc
  rintro p ⟨hp,hd⟩
  obtain ⟨g,hg⟩ := hp.equiv
  constructor
  · intro x
    apply mem_closedBall.mpr
    have he : dist (p.1 x) (p.1 o) = dist x o := by rw [← hg,← hg,g.dist_eq]
    exact (dist_triangle _ (p.1 o) _).trans (by linarith)
  · intro x
    apply mem_closedBall.mpr
    rw [dist_comm,← hp o x]
    linarith [dist_triangle_right (p.1 o) x o]

omit [ProperSpace M] in
private lemma in_cage (g : M ≃ᵢ M) (o : M) (R : ℝ) (h : dist (g o) o ≤ R) :
    ((g : M → M),(g.symm : M → M)) ∈ cage o R := by
  refine ⟨?_,h⟩
  intro x y
  change dist (g x) y = dist x (g.symm y)
  rw [← g.dist_eq x (g.symm y),g.apply_symm_apply]

/-- Tuple orbits with a bound on displacement of the origin. -/
def orbitAt (o : M) (R : ℝ) : Set ((ι → M) × (ι → M)) :=
  {p | ∃ g : M ≃ᵢ M, dist (g o) o ≤ R ∧ ∀ i, g (p.1 i) = p.2 i}

lemma orbitAt_closed (o : M) (R : ℝ) :
    IsClosed (orbitAt (ι:=ι) o R) := by
  let A := cage o R
  let B : Set (((ι → M) × (ι → M)) × A) :=
    {p | ∀ i z, dist (p.2.1.1 z) (p.1.2 i) = dist z (p.1.1 i)}
  have hB : IsClosed B := by
    unfold B
    simp only [ofPred_forall]
    refine isClosed_iInter (fun i => isClosed_iInter (fun z => isClosed_eq ?_ ?_))
    · exact ((continuous_apply z).comp (continuous_subtypeVal.comp
        continuous_snd).fst).dist ((continuous_apply i).comp continuous_fst.snd)
    · exact continuous_const.dist ((continuous_apply i).comp continuous_fst.fst)
  have he : orbitAt (ι:=ι) o R = Prod.fst '' B := by
    ext p
    constructor
    · rintro ⟨g,hg,h⟩
      refine ⟨(p,⟨_,in_cage g o R hg⟩),?_,rfl⟩
      intro i z
      change dist (g z) (p.2 i) = dist z (p.1 i)
      rw [← h i,g.dist_eq]
    · rintro ⟨⟨p,q⟩,hp,rfl⟩
      obtain ⟨g,hg⟩ := q.2.1.equiv
      exact ⟨g,by rw [hg]; exact q.2.2,fun i => dist_eq_zero.mp
        (by rw [hg]; exact (hp i (p.1 i)).trans (dist_self _))⟩
  have : CompactSpace A := isCompact_iff_compactSpace.mp (cage_compact o R)
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hB

def Congruent (x y : ι → M) := ∃ g : M ≃ᵢ M, ∀ i, g (x i) = y i

omit [ProperSpace M] in
lemma congruent_iff (o : M) (x y : ι → M) :
    Congruent x y ↔ ∃ n : ℕ, (x,y) ∈ orbitAt o n := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (dist (g o) o)
    exact ⟨n,g,hn.le,hg⟩
  · rintro ⟨n,g,_,hg⟩
    exact ⟨g,hg⟩

def cluster (o : M) (i : ι) (x : ι → M) := {y : ι → M | y i = o ∧ Congruent x y}

lemma cluster_closed (o : M) (i : ι) (x : ι → M) : IsClosed (cluster o i x) := by
  have he : cluster o i x = {y : ι → M | y i = o} ∩
      (fun y => (x,y)) ⁻¹' orbitAt o (dist o (x i)) := by
    ext y
    constructor
    · rintro ⟨h,g,hg⟩
      exact ⟨h,g,by rw [← g.dist_eq o (x i),hg i,h],hg⟩
    · rintro ⟨h,g,_,hg⟩
      exact ⟨h,g,hg⟩
  rw [he]
  exact (isClosed_eq (continuous_apply i) continuous_const).inter
    ((orbitAt_closed o _).preimage (continuous_const.prodMk continuous_id))

variable [MeasurableSpace M] [BorelSpace M]

lemma congruent_meas [Countable ι] (o : M) :
    MeasurableSet {p : (ι → M) × (ι → M) | Congruent p.1 p.2} := by
  have he : {p : (ι → M) × (ι → M) | Congruent p.1 p.2} =
      ⋃ n : ℕ, orbitAt (ι:=ι) o n := by
    ext p
    exact (congruent_iff o p.1 p.2).trans mem_iUnion.symm
  rw [he]
  exact MeasurableSet.iUnion (fun n => (orbitAt_closed o _).measurableSet)

lemma cluster_hits [Countable ι] (o : M) (i : ι) (C : Set (ι → M)) (hc : IsCompact C) :
    MeasurableSet {x | ∃ y ∈ cluster o i x, y ∈ C} := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let T (n : ℕ) : Set ((ι → M) × C) :=
    {p | p.2.val i = o ∧ (p.1,p.2.val) ∈ orbitAt o n}
  have cl (n : ℕ) : IsClosed (T n) :=
    (isClosed_eq ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))
      continuous_const).inter ((orbitAt_closed o n).preimage
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  have he : {x | ∃ y ∈ cluster o i x, y ∈ C} = ⋃ n, Prod.fst '' T n := by
    ext x
    constructor
    · rintro ⟨y,⟨h,hg⟩,hy⟩
      obtain ⟨n,hn⟩ := (congruent_iff o x y).mp hg
      exact mem_iUnion.mpr ⟨n,(x,⟨y,hy⟩),⟨h,hn⟩,rfl⟩
    · intro hx
      obtain ⟨n,⟨x,y⟩,⟨h,hn⟩,rfl⟩ := mem_iUnion.mp hx
      exact ⟨y.val,⟨h,(congruent_iff o x y.val).mpr ⟨n,hn⟩⟩,y.property⟩
  rw [he]
  exact MeasurableSet.iUnion (fun n =>
    (isClosedMap_fst_of_compactSpace _ (cl n)).measurableSet)

end Homogeneous
