module

public import ClusterExample
public import ClusterLocality

@[expose] public section

/-! # A stable finite configuration producing a site -/
open Set Function Metric Filter
open scoped Topology
noncomputable section
namespace UniversalPoisson.Clusters
open Config Frames Sites

variable {d : ℕ} [NeZero d] {p : Tuple d}

theorem cluster_core (h : Good p) : skeleton (range p) = range p := by
  refine Set.Subset.antisymm (fun _ a => a.1) ?_
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,n⟩ : ∃ j, i ≠ j := by
    by_cases b : i = 0
    · exact ⟨idx (0 : Fin d),by rw [b]; exact (Fin.succ_ne_zero _).symm⟩
    · exact ⟨0,b⟩
  exact ⟨mem_range_self i,_,mem_range_self j,h.shape.inj.ne n,
    (h.shape.tiny i j).trans (by norm_num)⟩

theorem gap (h : Good p) (i : Vertex d) : 4 < dist (p i) (center p) := by
  linarith [dist_triangle (center p) (p i) (p 0),
    center_dist h,h.shape.tiny i 0,dist_comm (center p) (p i)]

theorem free_model (h : Good p) : (rule d).free (range p) (center p) := by
  constructor
  · rw [cluster_core h]
    exact ⟨p,⟨h,mem_range_self,fun _ hz _ _ => hz⟩,rfl⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    linarith [mem_ball.mp hi,gap h i]

abbrev Sample (d : ℕ) := Fin (arms d + 1 + 1) → Space d

def tuft (w : Sample d) : Tuple d := fun i => w i.succ

omit [NeZero d] in
theorem tuft_cont : Continuous (tuft (d := d)) :=
  continuous_pi fun i => continuous_apply i.succ

structure Pattern (o : Space d) (w : Sample d) : Prop where
  ok : Good (tuft w)
  loc : dist (center (tuft w)) o < 1/2
  mark : dist (w 0) (center (tuft w)) < 1/4

variable {w : Sample d} {o : Space d}

theorem Pattern.injective (h : Pattern o w) : Injective w := by
  have e (i : Vertex d) : w 0 ≠ w i.succ := by
    intro he
    have z := h.mark
    rw [he] at z
    have b : 4 < dist (w i.succ) (center (tuft w)) := gap h.ok i
    linarith
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun _ => rfl
  · exact fun he => (e _ he).elim
  · exact fun he => (e _ he.symm).elim
  · exact fun he => congrArg Fin.succ (h.ok.shape.inj he)

theorem Pattern.site (h : Pattern o w) :
    center (tuft w) ∈ ((realized d).active (draw w)).pts := by
  have a : (draw w).pts = insert (w 0) (range (tuft w)) := by
    ext z
    rw [mem_draw h.injective]
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j,rfl⟩
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
  rw [(realized d).in_active,a]
  exact ⟨w 0,(rule d).add (free_model h.ok) (mem_ball.mpr h.mark)⟩

theorem Pattern.open_set (o : Space d) : IsOpen {w : Sample d | Pattern o w} := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have h : Pattern o w := hw
  have m : ContinuousAt (center ∘ tuft) w :=
    (center_cont h.ok).comp tuft_cont.continuousAt
  have a : ∀ᶠ v in 𝓝 w, Good (tuft v) :=
    (good_open.preimage tuft_cont).mem_nhds h.ok
  have b : ∀ᶠ v in 𝓝 w, dist (center (tuft v)) o < 1/2 :=
    (m.dist continuousAt_const).eventually (gt_mem_nhds h.loc)
  have c : ∀ᶠ v in 𝓝 w, dist (v 0) (center (tuft v)) < 1/4 :=
    ((continuousAt_apply 0 w).dist m).eventually (gt_mem_nhds h.mark)
  filter_upwards [a,b,c] with v ha hb hc
  exact ⟨ha,hb,hc⟩

theorem pattern_at (o : Space d) : ∃ w, Pattern o w := by
  obtain ⟨p,hp⟩ := exists_good d
  let g := IsometryEquiv.addLeft (o - center p)
  let q := g ∘ p
  have e : center q = o := by
    rw [show q = g ∘ p from rfl,center_image]
    exact sub_add_cancel _ _
  let v : Sample d := Fin.cons o q
  have t : tuft v = q := funext fun i => Fin.cons_succ _ _ i
  have z : v 0 = o := Fin.cons_zero _ _
  refine ⟨v,?_,?_,?_⟩
  · rw [t]; exact hp.image g
  · rw [t,e,dist_self]; norm_num
  · rw [z,t,e,dist_self]; norm_num

theorem Pattern.bounded (h : Pattern o w) (i : Fin (arms d + 1 + 1)) : dist (w i) o < 7 := by
  have m : dist (w i) (center (tuft w)) < 6 := by
    cases i using Fin.cases with
    | zero => exact h.mark.trans (by norm_num)
    | succ j =>
      have a : Recognized (range (tuft w)) (tuft w) :=
        ⟨h.ok,mem_range_self,fun _ hz _ _ => hz⟩
      exact a.vertex j
  linarith [dist_triangle (w i) (center (tuft w)) o,h.loc]

end UniversalPoisson.Clusters
