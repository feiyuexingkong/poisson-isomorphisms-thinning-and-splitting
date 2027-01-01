module

public import VoronoiPartition

@[expose] public section

/-!
# An observation in the site's own frame, including reflections

The ordering of all the sites is used to index the family only.
The view at a particular center uses no index.
-/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Voronoi
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}

open Frames

abbrev Descriptor (d : ℕ) := Process d × Space d × Frame d

def region (a : Descriptor d) : Set (Space d) := cell a.1 a.2.1

theorem region_meas : MeasurableSet {p : Descriptor d × Space d | p.2 ∈ region p.1} :=
  graph.preimage ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd)

def view (a : Descriptor d) (x : Process d) : Process d :=
  carry (coords a.2.1 a.2.2) (cut (region a) x)

theorem view_meas : Measurable (uncurry (view (d := d))) := by
  refine carry_meas (g := fun p : Descriptor d × Process d => coords p.1.2.1 p.1.2.2)
    (x := fun p => cut (region p.1) p.2) ?_ ?_
  · exact coords_meas measurable_fst.fst.snd.fst measurable_fst.fst.snd.snd measurable_snd
  · exact variable_cut (A := fun p : Descriptor d × Process d => region p.1)
      measurable_snd (region_meas.preimage (measurable_fst.fst.prodMk measurable_snd))

def observation (d : ℕ) : Tree.Observations (Space d) (Descriptor d) (Process d) region where
  view := view
  measurable := view_meas
  sees t _ _ := (show LeftInverse (carry (coords t.2.1 t.2.2).symm)
    (carry (coords t.2.1 t.2.2)) from carry_symm _).injective.eq_iff

theorem cell_image (g : Space d ≃ᵢ Space d) (x : Process d) (c : Space d) :
    g ⁻¹' cell (carry g x) (g c) = cell x c := by
  ext z
  rw [mem_preimage,mem_cell,mem_cell]
  constructor
  · intro h u hu n
    simpa only [g.isometry.dist_eq] using h (g u) ((carry_mem g x u).mpr hu) (g.injective.ne n)
  · rintro h _ ⟨u,hu,rfl⟩ n
    rw [g.isometry.dist_eq,g.isometry.dist_eq]
    exact h u hu (ne_of_apply_ne _ n)

theorem view_image (g : Space d ≃ᵢ Space d) (x y : Process d) (c : Space d)
    {v w : Frame d} (h : w.val = linear g ∘ v.val) :
    view (carry g x,g c,w) (carry g y) = view (x,c,v) y := by
  change carry _ (cut (cell (carry g x) (g c)) (carry g y)) =
    carry _ (cut (cell x c) y)
  rw [carry_cut,cell_image]
  apply Config.ext
  change coords (g c) w '' (g '' _) = coords c v '' _
  rw [image_image]
  exact congrArg (fun f => f '' (cut (cell x c) y).pts) (funext (coords_cov g h c))

variable [NeZero d]

def atSite (w : Data (Space d)) (i : ℕ) : Descriptor d :=
  (w.1,numbered 0 w.1 i,attached (w.2.1,numbered 0 w.1 i))

theorem atSite_meas : Measurable (atSite (d := d)) := by
  refine Measurable.of_eval fun i => ?_
  have m : Measurable (fun w : Data (Space d) => numbered 0 w.1 i) :=
    (numbered_meas 0).comp (measurable_fst.prodMk measurable_const)
  exact measurable_fst.prodMk (m.prodMk (attached_meas.comp (measurable_snd.fst.prodMk m)))

theorem public_partition (P : Poisson volume r μ) (hr : 0 < r)
    {b : ℝ≥0} {ν : Measure (Process d)} (Q : Poisson volume b ν) :
    ∀ᵐ w ∂μ.map (realized d).describe, Tree.Partition ν region (atSite w) := by
  have m : MeasurableSet {w : Data (Space d) | w.1.pts.Infinite} :=
    infinite_meas.preimage measurable_fst
  have a := (ae_map_iff (realized d).describe_meas.aemeasurable m).mpr (plentiful P hr)
  filter_upwards [a] with w h
  have t := partition Q h
  exact ⟨t.sets,t.disjoint,t.covers⟩

/-- A single Borel product map for every positive input rate. -/
theorem product {P : ℝ≥0 → Measure (Process d)}
    (hp : ∀ r, 0 < r → Poisson volume r (P r)) {b : ℝ≥0} (hb : 0 < b) :
    ∃ Ψ : Process d → Process d × Process d, Measurable Ψ ∧
      ∀ r, 0 < r → IsoAt (P r) ((P r).prod (P b)) Ψ := by
  have : Nonempty (Process d) := ⟨ofCloud ∅⟩
  have : StandardBorelSpace (Data (Space d)) :=
    StandardBorelSpace.prod (α := Process d) (β := Process d × Process d)
  exact common_product hp (euclideanSlots d) (fun r hr => plentiful (hp r hr) hr)
    (observation d) hb atSite_meas (fun r hr => public_partition (hp r hr) hr (hp b hb))

end UniversalPoisson.Voronoi
