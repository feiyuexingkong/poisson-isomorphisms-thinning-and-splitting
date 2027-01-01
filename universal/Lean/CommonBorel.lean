module

public import RealHierarchy

@[expose] public section

/-!
# Common Borel isomorphism on Euclidean Poisson configurations

No assumptions on slots, cells, an auxiliary process, or the geometry
of any random hierarchy remain. This is the measure-space statement.
Spatial equivariance and a coding window are separate assertions.
-/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}

open scoped Classical

theorem full_regular [NeZero d] (P : Poisson volume r μ) (hr : 0 < r) :
    ∃ D : Set (State d), MeasurableSet D ∧ (∀ w ∈ D, Regular w) ∧ ∀ᵐ w ∂law μ, w ∈ D := by
  obtain ⟨B,sub,m,n⟩ := exists_measurable_superset_of_null (ae_iff.mp (regular P hr))
  exact ⟨Bᶜ,m.compl,fun w h => by_contra (fun a => h (sub a)),ae_iff.mpr (by simpa)⟩

theorem random_real [NeZero d] (P : Poisson volume r μ) (hr : 0 < r) :
    ∃ t : State d → Idx → Node d, Measurable t ∧
      ∀ᵐ w ∂law μ, ∃ g : Regular w,
        t w ∘ Subtype.val (p := fun p => p ∈ nodes w) = label g := by
  obtain ⟨D,m,h,a⟩ := full_regular P hr
  have := P.prob
  have : IsProbabilityMeasure (μ.map (realized d).describe) :=
    ⟨by rw [Measure.map_apply (realized d).describe_meas MeasurableSet.univ,preimage_univ,
      measure_univ]⟩
  obtain ⟨w₀,u⟩ := a.exists
  let b := (label (h w₀ u) (above (h w₀ u) 0 0)).val
  let e (w : State d) (i : Idx) := if w ∈ D ∧ i ∈ nodes w then (w,i) else b
  have good (w : State d) (i : Idx) : Regular (e w i).1 ∧ (e w i).2 ∈ nodes (e w i).1 := by
    dsimp [e]
    split
    · next l => exact ⟨h w l.1,l.2⟩
    · exact (label (h w₀ u) (above (h w₀ u) 0 0)).property
  let t (w : State d) (i : Idx) : Node d := ⟨e w i,good w i⟩
  refine ⟨t,Measurable.of_eval fun i => ?_,?_⟩
  · have n : Measurable (fun w => e w i) :=
      Measurable.ite (m.inter (nodes_meas i)) (measurable_id.prodMk measurable_const)
        measurable_const
    exact n.subtype_mk
  filter_upwards [a] with w hw
  have eq : (fun i : nodes w => t w i.val) = label (h w hw) := by
    funext i
    exact Subtype.ext (ite_eq_left ⟨hw,i.property⟩)
  exact ⟨h w hw,eq⟩

theorem random_layout [NeZero d] (P : Poisson volume r μ) (hr : 0 < r) :
    ∃ t : State d → Idx → Node d, Measurable t ∧
      ∀ᵐ w ∂law μ, (cells d).Hierarchy (t w ∘ Subtype.val (p := fun p => p ∈ nodes w))
        (fun i => i.val.2) := by
  obtain ⟨t,m,h⟩ := random_real P hr
  refine ⟨t,m,?_⟩
  filter_upwards [h] with w hw
  obtain ⟨g,e⟩ := hw
  rw [e]
  exact hierarchy g

/-- A fixed target, all positive sources, and one jointly Borel inverse. -/
theorem common_borel [NeZero d] {P : ℝ≥0 → Measure (Process d)}
    (hp : Laws P) {b : ℝ≥0} (hb : 0 < b) :
    ∃ (F : Process d → Process d) (G : Ioi (0 : ℝ≥0) × Process d → Process d),
      Measurable F ∧ Measurable G ∧ ∀ r : Ioi (0 : ℝ≥0),
      IsoAt (P r) (P b) F ∧ (∀ᵐ x ∂P r, G (r,F x) = x) ∧
        (∀ᵐ y ∂P b, F (G (r,y)) = y) := by
  have : Nonempty (Process d) := ⟨ofCloud ∅⟩
  have : StandardBorelSpace (Data (Space d)) :=
    StandardBorelSpace.prod (α := Process d) (β := Process d × Process d)
  obtain ⟨t,m,h⟩ := random_layout (hp b hb) hb
  exact probability_construction (P := P) hp (euclideanSlots d)
    (fun r hr => plentiful (hp r hr) hr) (Voronoi.observation d) (cells d) hb
    Voronoi.atSite_meas (fun r hr => Voronoi.public_partition (hp r hr) hr (hp b hb))
    (S := nodes) nodes_meas m (h.mono fun _ l => ⟨_,l⟩)

end UniversalPoisson.Levels
