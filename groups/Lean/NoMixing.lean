module

public import OutsideVoid
public import PoissonExistence
public import PieceRigidity

@[expose] public section

/-!
# A symmetry cannot split one coset between two destinations

Consider one source coset and a possible destination. Emptying the
preimage of the destination outside the source leaves the complete
input law in the source unchanged. Thus any piece of the source with
at most m points must keep all its points. The strict conditional
bound on the next stratum rules out a nontrivial subdivision.
-/

open MeasureTheory Set Filter Function TopologicalSpace IIDCloud
open FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups
namespace Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (B : Block G) {T : G → G} {x d : G} {X Y : Config G}

def label (T : G → G) (x : G) (z : B.H) := B.index (T (B.atPoint x z))

def outside (T : G → G) (x d : G) :=
  (T ⁻¹' range (B.atPoint d)) \ range (B.atPoint x)

omit [IsTopologicalGroup G] in
lemma label_iff (T : G → G) (x d : G) (z : B.H) :
    z ∈ Pieces.piece (B.label T x) (B.index d) ↔ T (B.atPoint x z) ∈ range (B.atPoint d) := by
  constructor
  · exact fun h => B.in_range (Eq.symm h)
  · rintro ⟨y,hy⟩
    exact (congrArg B.index hy.symm).trans (B.at_class d y)

lemma dest_card (inj : Injective T) (he : Y.pts = T '' X.pts)
    (ho : X ∈ Config.miss (B.outside T x d)) :
    (B.read d Y).card ≤ count (Pieces.piece (B.label T x) (B.index d)) (B.read x X) := by
  classical
  let P := Pieces.piece (B.label T x) (B.index d)
  let f : B.H ↪ G := ⟨B.atPoint d,B.at_inj d⟩
  let g : B.H ↪ G := ⟨T ∘ B.atPoint x,inj.comp (B.at_inj x)⟩
  have sub : (B.read d Y).pts.map f ⊆ ((B.read x X).pts.filter (· ∈ P)).map g := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    rw [B.mem_read,he] at hy
    obtain ⟨w,hw,eq⟩ := hy
    have r : T w ∈ range (B.atPoint d) := ⟨y,eq.symm⟩
    have h : w ∈ range (B.atPoint x) := by
      by_contra hn
      exact ho w hw ⟨r,hn⟩
    obtain ⟨t,rfl⟩ := h
    exact Finset.mem_map.mpr ⟨t,Finset.mem_filter.mpr
      ⟨(B.mem_read x X _).mpr hw,(B.label_iff _ _ _ _).mpr r⟩,eq⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_map,Finset.card_map] at le
  exact le

variable [MeasurableSpace G] [BorelSpace G]
  {F : Cloud B.H → Cloud B.H} {m : ℕ}

lemma piece_pointwise (hf : Thinning (lefts B.H) F)
    (sm : ∀ c, c.card ≤ m → F c = c)
    (inj : Injective T) (he : Y.pts = T '' X.pts)
    (symm : (B.run F Y).pts = T '' (B.run F X).pts)
    (ho : X ∈ Config.miss (B.outside T x d)) :
    Pieces.intact (Pieces.piece (B.label T x) (B.index d)) m F (B.read x X) := by
  classical
  intro h
  have e := sm _ ((B.dest_card inj he ho).trans h)
  let P := Pieces.piece (B.label T x) (B.index d)
  have eq : ((F (B.read x X)).pts.filter (· ∈ P)) = (B.read x X).pts.filter (· ∈ P) := by
    apply Finset.Subset.antisymm (Finset.filter_subset_filter _ (hf.sub _))
    intro z hz
    obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨?_,hp⟩
    obtain ⟨y,hy⟩ := (B.label_iff T x d z).mp hp
    have t : y ∈ (B.read d Y).pts := by
      rw [B.mem_read,he]
      exact ⟨_,(B.mem_read _ _ _).mp hx,hy.symm⟩
    have u : y ∈ (B.read d (B.run F Y)).pts := by rw [B.run_read hf,e]; exact t
    rw [B.mem_read,symm,hy] at u
    obtain ⟨w,hw,eq⟩ := u
    rw [← B.run_read hf,B.mem_read,← inj eq]
    exact hw
  exact congrArg Finset.card eq

variable [T2Space G] [SecondCountableTopology G] [WeaklyLocallyCompactSpace G]
  [SigmaCompactSpace G]

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  [WeaklyLocallyCompactSpace G] in
lemma countable_index : Countable (G ⧸ B.H) := by
  choose n p hp cov using (fun j => B.cover_rep (isCompact_compactCovering G j))
  let f : (Σ j, Fin (n j)) → G ⧸ B.H := fun t => p t.1 t.2
  have sur : Surjective f := by
    intro k
    obtain ⟨j,hj⟩ := exists_mem_compactCovering (B.rep k)
    obtain ⟨i,z,eq⟩ := cov j _ hj
    exact ⟨⟨j,i⟩,(B.index_at _ _).symm.trans
      ((congrArg B.index eq).trans (B.index_rep k))⟩
  exact sur.countable

omit [SecondCountableTopology G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] in
lemma label_meas (mt : Measurable T) (x : G) (k : G ⧸ B.H) :
    MeasurableSet (Pieces.piece (B.label T x) k) := by
  have e : Pieces.piece (B.label T x) k =
      B.atPoint x ⁻¹' T ⁻¹' range (B.atPoint (B.rep k)) := by
    ext z
    have h := B.label_iff T x (B.rep k) z
    rw [B.index_rep] at h
    exact h
  rw [e]
  exact ((B.compact_range _).measurableSet.preimage mt).preimage (B.embedding _).measurable

variable {η : Measure G} [η.IsHaarMeasure] {μ : Measure (Config G)} {a : ℝ}

/-- A point transformation sends almost every input to a locally finite
configuration and carries the selected points to the selected points. -/
def Symmetry (T : G → G) (A : Config G → Config G) (μ : Measure (Config G)) :=
  ∀ᵐ X ∂μ, ∃ Y : Config G, Y.pts = T '' X.pts ∧ (A Y).pts = T '' (A X).pts

lemma piece_intact (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hμ : Config.Poisson η a μ)
    (hf : Thinning (lefts B.H) F) (sm : ∀ c, c.card ≤ m → F c = c)
    (inj : Injective T) (mp : MeasurePreserving T η η) (symm : Symmetry T (B.run F) μ)
    (x : G) (k : G ⧸ B.H) :
    ∀ᵐ c ∂process (B.normalized η) (a * η.real B.H),
      Pieces.intact (Pieces.piece (B.label T x) k) m F c := by
  let d := B.rep k
  have k_eq : B.index d = k := B.index_rep k
  let W := B.outside T x d
  have mv := (B.compact_range d).measurableSet
  have mw : MeasurableSet W := (mv.preimage mp.measurable).diff (B.compact_range x).measurableSet
  have fw : η W ≠ ∞ := by
    have le : η W ≤ η (T ⁻¹' range (B.atPoint d)) := measure_mono sdiff_subset
    rw [← Measure.map_apply mp.measurable mv,mp.map_eq] at le
    exact (le.trans_lt (B.compact_range d).measure_lt_top).ne
  have dw : Disjoint (range (B.atPoint x)) W :=
    Set.disjoint_left.mpr fun _ hx hz => hz.2 hx
  apply B.outside_transfer η hnd ha hμ x mw fw dw
    (Pieces.intact_meas (B.label_meas mp.measurable _ _) m hf.meas)
  filter_upwards [symm] with X hX
  obtain ⟨Y,he,hy⟩ := hX
  intro ho
  have p := B.piece_pointwise hf sm inj he hy (show X ∈ Config.miss (B.outside T x d) from ho)
  rwa [k_eq] at p

theorem maps_one_coset (hnd : ¬ DiscreteTopology G) (ha : 0 < a) (hμ : Config.Poisson η a μ)
    {u v : ℝ} {P : Cloud B.H → Cloud B.H}
    (s : BlockSplit (B.normalized η) (lefts B.H) u v m F P) (hm : 2 ≤ m)
    (inj : Injective T) (mp : MeasurePreserving T η η) (symm : Symmetry T (B.run F) μ)
    (x : G) : ∃ k : G ⧸ B.H, ∀ᵐ z ∂B.normalized η, B.index (T (B.atPoint x z)) = k := by
  have := B.standard
  have := B.countable_index
  have := B.probability η
  have := B.diffuse η hnd
  obtain ⟨q,_,hq,he⟩ := s.strict
  exact Pieces.constant_of_intact hm hq he s.left.sub (mul_pos ha (B.volume_pos η))
    (B.label_meas mp.measurable x) (B.piece_intact hnd ha hμ s.left s.small inj mp symm x)

end Block
end PoissonGroups
