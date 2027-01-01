module

public import PointQuantifiers

@[expose] public section

/-!
# Measurable enumeration by a locally finite order

The enumeration is only used to realize a countable product of
probability spaces. Local computations do not use the indices.
-/
open MeasureTheory MeasurableSpace Set Function Bornology Metric
noncomputable section
namespace UniversalPoisson.Config

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [StandardBorelSpace E]
    (o : E)

def predecessors (z : E) : Set E := {p | dist p o < dist z o ∨
  (dist p o = dist z o ∧ embeddingReal E p < embeddingReal E z)}

theorem pred_bounded (z : E) : IsBounded (predecessors o z) := by
  refine (isBounded_closedBall (x := o) (r := dist z o)).subset ?_
  intro p hp
  exact mem_closedBall.mpr (hp.elim (fun h => h.le) (fun h => h.1.le))

theorem pred_lt {p q z : E} (hp : p ∈ predecessors o q)
    (hq : q ∈ predecessors o z) : p ∈ predecessors o z := by
  rcases hp with h|⟨h,h'⟩ <;> rcases hq with k|⟨k,k'⟩
  · exact Or.inl (h.trans k)
  · exact Or.inl (h.trans_eq k)
  · exact Or.inl (h.trans_lt k)
  · exact Or.inr ⟨h.trans k,h'.trans k'⟩

theorem pred_total {p q : E} (ne : p ≠ q) :
    p ∈ predecessors o q ∨ q ∈ predecessors o p := by
  rcases lt_trichotomy (dist p o) (dist q o) with h|h|h
  · exact Or.inl (Or.inl h)
  · have nh := (measurableEmbedding_embeddingReal E).injective.ne ne
    exact (lt_or_gt_of_ne nh).elim (fun hl => Or.inl (Or.inr ⟨h,hl⟩))
      (fun hl => Or.inr (Or.inr ⟨h.symm,hl⟩))
  · exact Or.inr (Or.inl h)

def position (x : Config E) (z : E) := count (predecessors o z) x

theorem position_lt (x : Config E) {p q : E} (hx : p ∈ x.pts)
    (hp : p ∈ predecessors o q) : position o x p < position o x q := by
  refine Set.ncard_lt_ncard ⟨?_,?_⟩ (x.locallyFinite _ (pred_bounded o q))
  · exact fun _ h => ⟨h.1,pred_lt o h.2 hp⟩
  · intro h
    have hm : p ∈ predecessors o p := (h ⟨hx,hp⟩).2
    simp [predecessors] at hm

theorem position_inj (x : Config E) : InjOn (position o x) x.pts := by
  intro p hp q hq he
  by_contra hn
  exact (pred_total o hn).elim (fun h => (position_lt o x hp h).ne he)
    (fun h => (position_lt o x hq h).ne he.symm)

theorem before_position (x : Config E) (q : E) :
    position o x '' (x.pts ∩ predecessors o q) = Iio (position o x q) := by
  have f := x.locallyFinite _ (pred_bounded o q)
  refine eq_of_subset_of_ncard_le ?_ ?_ (finite_Iio _)
  · rintro _ ⟨p,⟨hx,hp⟩,rfl⟩
    exact position_lt o x hx hp
  · rw [(ncard_image_iff f).mpr ((position_inj o x).mono inter_subset_left),
      ← Finset.coe_Iio,ncard_coe_finset,Nat.card_Iio]
    exact le_rfl

theorem all_positions {x : Config E} (h : x.pts.Infinite) (n : ℕ) :
    ∃ z ∈ x.pts, position o x z = n := by
  have hi := Set.Infinite.image (position_inj o x) h
  obtain ⟨_,⟨q,_,rfl⟩,hn⟩ := hi.exists_gt n
  have h' : n ∈ Iio (position o x q) := hn
  rw [← before_position o x q] at h'
  obtain ⟨p,hp,he⟩ := h'
  exact ⟨p,hp.1,he⟩

variable [OpensMeasurableSpace E] [SecondCountableTopology E] [Nonempty E]

theorem position_meas : Measurable (uncurry (position o)) := by
  apply variable_count (A := fun p : Config E × E => predecessors o p.2)
    measurable_fst _ (fun _ => pred_bounded _ _)
  let d := fun z : (Config E × E) × E => dist z.2 o
  let e := fun z : (Config E × E) × E => dist z.1.2 o
  have md : Measurable d := measurable_snd.dist measurable_const
  have me : Measurable e := measurable_fst.snd.dist measurable_const
  exact (measurableSet_lt md me).union ((measurableSet_eq_fun md me).inter
    (measurableSet_lt ((measurable_embeddingReal E).comp measurable_snd)
      ((measurable_embeddingReal E).comp measurable_fst.snd)))

theorem has_numbering : ∃ e : Config E × ℕ → E, Measurable e ∧
    ∀ (x : Config E) n z, z ∈ x.pts → position o x z = n → e (x,n) = z := by
  let R := fun p : Config E × ℕ => fun z => z ∈ p.1.pts ∧ position o p.1 z = p.2
  have m : MeasurableSet {p : (Config E × ℕ) × E | R p.1 p.2} :=
    (mem_graph.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
      (measurableSet_eq_fun ((position_meas o).comp (measurable_fst.fst.prodMk measurable_snd))
        measurable_fst.snd)
  obtain ⟨e,me,h⟩ := pick_unique (R := R) m
    (fun p _ _ ha hb => position_inj o p.1 ha.1 hb.1 (ha.2.trans hb.2.symm))
  exact ⟨e,me,fun x n z hx he => h (x,n) z ⟨hx,he⟩⟩

def numbered (x : Config E) (i : ℕ) : E := (has_numbering o).choose (x,i)

theorem numbered_meas : Measurable (uncurry (numbered o)) :=
  (has_numbering o).choose_spec.1

theorem numbered_of_mem {x : Config E} {z : E} (hz : z ∈ x.pts) :
    numbered o x (position o x z) = z := (has_numbering o).choose_spec.2 x _ z hz rfl

theorem numbered_good {x : Config E} (hx : x.pts.Infinite) (i : ℕ) :
    numbered o x i ∈ x.pts ∧ position o x (numbered o x i) = i := by
  obtain ⟨z,hz,he⟩ := all_positions o hx i
  have he' : numbered o x i = z := (has_numbering o).choose_spec.2 x _ z hz he
  rw [he']
  exact ⟨hz,he⟩

theorem numbered_injective {x : Config E} (hx : x.pts.Infinite) : Injective (numbered o x) := by
  intro i j he
  exact (numbered_good o hx i).2.symm.trans
    ((congrArg (position o x) he).trans (numbered_good o hx j).2)

theorem infinite_meas : MeasurableSet {x : Config E | x.pts.Infinite} := by
  let o := Classical.ofNonempty (α := E)
  have eq : {x : Config E | x.pts.Infinite} =
      ⋂ n : ℕ, {x : Config E | ∃ p ∈ x.pts, position o x p = n} := by
    ext x
    rw [mem_ofPred_eq,mem_iInter]
    refine ⟨fun h => all_positions o h,?_⟩
    intro h hf
    apply (Set.infinite_univ (α := ℕ))
    exact (hf.image (position o x)).subset fun n _ => h n
  rw [eq]
  exact MeasurableSet.iInter fun n =>
    point_exists (P := fun p => position o p.1 p.2 = n) measurable_id
      ((position_meas o) (measurableSet_singleton _))

end UniversalPoisson.Config
