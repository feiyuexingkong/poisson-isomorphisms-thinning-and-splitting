module

public import RigidNets
public import CanonicalCluster

@[expose] public section

/-!
# Robust ordering of rigid finite tuples
-/

open Metric Set Function TopologicalSpace
noncomputable section
namespace Homogeneous

variable {M : Type*} [MetricSpace M] {ι : Type*}

open Filter Bornology
open scoped Topology

variable {n : ℕ} [ProperSpace M] [Nontrivial M]

omit [ProperSpace M] in
lemma shift_distance (geo : Geodesic M) (x y : M) {r : ℝ} (hr : 0 < r) :
    ∃ z : M, dist z x < r ∧ dist z y ≠ dist x y := by
  by_cases h : x = y
  · subst y
    obtain ⟨w,hw⟩ := exists_ne x
    have h' := dist_pos.mpr hw.symm
    obtain ⟨z,ez,_⟩ := geo x w (min (r/2) (dist x w)) (by positivity) (min_le_right _ _)
    exact ⟨z,by rw [dist_comm,ez]; exact (min_le_left _ _).trans_lt (by linarith),
      by rw [dist_comm,ez,dist_self]; exact (by positivity : 0 < min (r/2) (dist x w)).ne'⟩
  have h' := dist_pos.mpr h
  obtain ⟨z,ez,ey⟩ := geo x y (min (r/2) (dist x y)) (by positivity) (min_le_right _ _)
  have hp : 0 < min (r/2) (dist x y) := by positivity
  exact ⟨z,by rw [dist_comm,ez]; linarith [min_le_left (r/2) (dist x y)],by linarith⟩

def changed (π : Equiv.Perm (Fin n)) : Set ((Fin n → M) × (Fin n → M)) :=
  {p | ∃ i j, dist (p.1 i) (p.1 j) ≠ dist (p.2 (π i)) (p.2 (π j))}

omit [ProperSpace M] [Nontrivial M] in
lemma changed_open (π : Equiv.Perm (Fin n)) : IsOpen (changed (M:=M) π) := by
  unfold changed
  simp only [ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_ne_fun
    (((continuous_apply i).comp continuous_fst).dist ((continuous_apply j).comp continuous_fst))
    (((continuous_apply (π i)).comp continuous_snd).dist
      ((continuous_apply (π j)).comp continuous_snd))

omit [ProperSpace M] in
lemma changed_dense (geo : Geodesic M) (hn : 3 ≤ n)
    (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) :
    Dense {x : Fin n → M | (x,x) ∈ changed π} := by
  classical
  have : ∃ i, π i ≠ i := by
    by_contra! h
    exact hπ (Equiv.ext h)
  obtain ⟨i,hi⟩ := this
  have : ∃ j, j ≠ i ∧ π j ≠ i := by
    by_contra! h
    have sub : Finset.univ ⊆ ({i,π.symm i} : Finset (Fin n)) := by
      intro j _
      by_cases hj : j = i
      · simp [hj]
      simp [show j = π.symm i from (π.symm_apply_eq.mpr (h j hj).symm).symm]
    have hc := Finset.card_le_card sub
    rw [Finset.card_univ,Fintype.card_fin] at hc
    have hne : i ≠ π.symm i := fun e => hi ((congrArg π e).trans (π.apply_symm_apply i))
    rw [Finset.card_pair hne] at hc
    omega
  obtain ⟨j,hj,hj'⟩ := this
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x,hx⟩
  by_cases he : dist (x i) (x j) ≠ dist (x (π i)) (x (π j))
  · exact ⟨x,hx,i,j,he⟩
  have cont : Continuous fun z => update x i z :=
    (continuous_update (A:=fun _ : Fin n => M) i).comp ((continuous_const (y:=x)).prodMk continuous_id)
  have nb := (hU.preimage cont).mem_nhds (x:=x i)
    (by simp only [mem_preimage,update_eq_self,hx])
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp nb
  obtain ⟨z,hz,ne⟩ := shift_distance geo (x i) (x j) hr
  refine ⟨_,sub (mem_ball.mpr hz),i,j,?_⟩
  simp only [update_self,update_of_ne hj,update_of_ne hi,update_of_ne hj']
  exact ne.trans_eq (not_not.mp he)

structure OrderedDomain (M : Type*) [MetricSpace M] (n : ℕ) where
  A : Set (Fin n → M)
  opened : IsOpen A
  ne : A.Nonempty
  u : ℝ
  pos : 0 < u
  small : ∀ x ∈ A, ∀ i j, dist (x i) (x j) ≤ u
  perm : ∀ x ∈ A, ∀ π : Equiv.Perm (Fin n), (x ∘ π) ∈ A → π = 1
  fixed : ∀ x ∈ A, ∀ g : M ≃ᵢ M, (∀ i, g (x i) = x i) → ∀ z, g z = z
  action : ∀ x ∈ A, ∀ g : M ≃ᵢ M, (g ∘ x) ∈ A

omit [ProperSpace M] [Nontrivial M] in
lemma OrderedDomain.inj (U : OrderedDomain M n) {x : Fin n → M} (hx : x ∈ U.A) :
    Injective x := by
  intro i j h
  have e : x ∘ Equiv.swap i j = x := by
    ext k
    by_cases hi : k = i
    · simp [hi,h]
    by_cases hj : k = j
    · simp [hj,h]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have he := U.perm x hx _ (e.symm ▸ hx : x ∘ Equiv.swap i j ∈ U.A)
  have h' : Equiv.swap i j i = i := by rw [he]; rfl
  exact ((Equiv.swap_apply_left i j).symm.trans h').symm

/- A nonidentity permutation can be detected just by comparing
distances, uniformly for two points of a sufficiently small open set. -/
omit [ProperSpace M] in
theorem ordered_domain (geo : Geodesic M) (rig : RigidOpen M) :
    ∃ n : ℕ, 3 ≤ n ∧ Nonempty (OrderedDomain M n) := by
  classical
  obtain ⟨n,hn,U,op,ne,fix⟩ := rig
  let J := {π : Equiv.Perm (Fin n) // π ≠ 1}
  let H : Set ((Fin n → M) × (Fin n → M)) := ⋂ π : J, changed π.val
  have hH : IsOpen H := isOpen_iInter_of_finite (fun π => changed_open π.val)
  have den : Dense {x : Fin n → M | (x,x) ∈ H} := by
    have ht (π : J) : IsOpen {x : Fin n → M | (x,x) ∈ changed π.val} :=
      (changed_open π.val).preimage (continuous_id.prodMk continuous_id)
    unfold H
    simp only [mem_iInter,ofPred_forall]
    have h (T : Finset J) : Dense (⋂ π ∈ T, {x : Fin n → M | (x,x) ∈ changed π.val}) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert π T _ ih =>
        rw [Finset.set_biInter_insert]
        exact (changed_dense geo hn π.val π.property).inter_of_isOpen_left ih (ht π)
    simpa using h Finset.univ
  obtain ⟨c,hc,hc'⟩ := dense_iff_inter_open.mp den U op ne
  obtain ⟨B,hB,C,hC,s⟩ := mem_nhds_prod_iff.mp (hH.mem_nhds (show (c,c) ∈ H from hc'))
  let V := interior (B ∩ C) ∩ U ∩ ball c 1
  have vc : c ∈ V := ⟨⟨mem_interior_iff_mem_nhds.mpr (inter_mem hB hC),hc⟩,
    mem_ball_self zero_lt_one⟩
  obtain ⟨R,hR⟩ := Metric.isBounded_iff.mp (finite_range c).isBounded
  let A : Set (Fin n → M) := ⋃ g : M ≃ᵢ M, (fun x => g ∘ x) ⁻¹' V
  have hv : V ⊆ A := fun _ h => mem_iUnion.mpr ⟨IsometryEquiv.refl M,h⟩
  refine ⟨n,hn,⟨⟨A,?_,⟨c,hv vc⟩,|R|+2,by positivity,?_,?_,?_,?_⟩⟩⟩
  · have vo : IsOpen V := (isOpen_interior.inter op).inter isOpen_ball
    exact isOpen_iUnion fun g => vo.preimage
      (continuous_pi (fun i => g.continuous.comp (continuous_apply i)))
  · intro x hx i j
    obtain ⟨g,hg⟩ := mem_iUnion.mp hx
    change g ∘ x ∈ V at hg
    have h (k) : dist (g (x k)) (c k) < 1 :=
      (dist_le_pi_dist (g ∘ x) c k).trans_lt (mem_ball.mp hg.2)
    rw [← g.dist_eq]
    linarith [h i,h j,hR ⟨i,rfl⟩ ⟨j,rfl⟩,le_abs_self R,
      dist_triangle (g (x i)) (c i) (c j),dist_triangle_right (g (x i)) (g (x j)) (c j)]
  · intro x hx π hp
    obtain ⟨g,hg⟩ := mem_iUnion.mp hx
    obtain ⟨f,hf⟩ := mem_iUnion.mp hp
    change g ∘ x ∈ V at hg
    change f ∘ x ∘ π ∈ V at hf
    by_contra bad
    have hc : (f ∘ x ∘ π,g ∘ x) ∈ H :=
      s ⟨(interior_subset hf.1.1).1,(interior_subset hg.1.1).2⟩
    obtain ⟨i,j,hij⟩ := mem_iInter.mp hc (⟨π,bad⟩ : J)
    exact hij ((f.dist_eq _ _).trans (g.dist_eq _ _).symm)
  · intro x hx f hf z
    obtain ⟨g,hg⟩ := mem_iUnion.mp hx
    change g ∘ x ∈ V at hg
    have hh := fix (g ∘ x) hg.1.2 ((g.symm.trans f).trans g) (fun i => by
      simp only [comp_apply,IsometryEquiv.trans_apply,g.symm_apply_apply,hf]) (g z)
    simp only [IsometryEquiv.trans_apply,g.symm_apply_apply] at hh
    exact g.injective hh
  · intro x hx f
    obtain ⟨g,hg⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨f.symm.trans g,?_⟩
    simpa only [mem_preimage,comp_def,IsometryEquiv.trans_apply,f.symm_apply_apply] using hg

end Homogeneous
