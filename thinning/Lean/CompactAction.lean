module

public import PairRule

@[expose] public section

/-!
# The two-point obstruction for continuous compact actions

For each member of a countable basis, compare whether an orbit and
its reverse hit this open set. The first strict distinction orients
every pair which cannot be interchanged.
-/
open MeasureTheory Set TopologicalSpace
noncomputable section
namespace EquivariantThinning
namespace CompactAction

variable (H : Type*) [Group H] [TopologicalSpace H] [CompactSpace H]
variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable [MulAction H S] [ContinuousSMul H S]

def actions (S : Type*) [MeasurableSpace S] [MulAction H S] : Set (S ≃ᵐ S) :=
  {g | ∃ h : H, ∀ x, g x = h • x}

def swapSet (S : Type*) [MulAction H S] :=
  {p : S × S | ∃ h : H, h • p.1 = p.2 ∧ h • p.2 = p.1}

def hits (U : Set (S × S)) : Set (S × S) :=
  {p | ∃ h : H, (h • p.1,h • p.2) ∈ U}

def firstSide (U : Set (S × S)) :=
  hits H U \ Prod.swap ⁻¹' hits H U

omit [CompactSpace H] [CompactSpace S] [MeasurableSpace S] [BorelSpace S] in
lemma hits_open {U : Set (S × S)} (m : IsOpen U) : IsOpen (hits H U) := by
  have e : hits H U = ⋃ h : H, (fun p : S × S => (h • p.1,h • p.2)) ⁻¹' U := by
    ext
    simp [hits]
  rw [e]
  exact isOpen_iUnion fun h =>
    m.preimage ((continuous_const.smul continuous_fst).prodMk
      (continuous_const.smul continuous_snd))

omit [CompactSpace H] [TopologicalSpace H] [ContinuousSMul H S] [CompactSpace S]
  [MetricSpace S] [BorelSpace S] [MeasurableSpace S] in
lemma hits_stable (U : Set (S × S)) (h : H) (x y : S) :
    (h • x,h • y) ∈ hits H U ↔ (x,y) ∈ hits H U := by
  constructor
  · rintro ⟨g,a⟩
    exact ⟨g*h,by simpa only [mul_smul] using a⟩
  · rintro ⟨g,a⟩
    exact ⟨g*h⁻¹,by simpa only [mul_smul,inv_smul_smul] using a⟩

omit [CompactSpace H] in
lemma side_admissible {U : Set (S × S)} (m : IsOpen U) :
    Admissible (actions H S) (firstSide H U) := by
  have a := (hits_open H m).measurableSet
  refine ⟨a.diff (a.preimage measurable_swap),?_,fun _ _ h j => h.2 j.1⟩
  rintro g ⟨h,e⟩ x y
  rw [e,e]
  exact and_congr (hits_stable H U h x y) (not_congr (hits_stable H U h y x))

omit [CompactSpace H] [CompactSpace S] in
lemma no_swap {D : Set (S × S)} (h : Admissible (actions H S) D) :
    covered D ⊆ (swapSet H S)ᶜ := by
  rintro ⟨x,y⟩ a ⟨g,e,f⟩
  let w : S ≃ᵐ S :=
    { toFun := fun x => g • x
      invFun := fun x => g⁻¹ • x
      left_inv := inv_smul_smul g
      right_inv := smul_inv_smul g
      measurable_toFun := (continuous_const.smul continuous_id).measurable
      measurable_invFun := (continuous_const.smul continuous_id).measurable }
  have act : w ∈ actions H S := ⟨g,fun _ => rfl⟩
  have b := h.2.1 w act x y
  change (g • x,g • y) ∈ D ↔ _ at b
  rw [e,f] at b
  rcases a with a|a
  · exact h.2.2 x y a (b.mpr a)
  · exact h.2.2 x y (b.mp a) a

theorem orientation (S : Type*) [MetricSpace S] [CompactSpace S] [MeasurableSpace S]
    [BorelSpace S] [MulAction H S] [ContinuousSMul H S] :
    ∃ D, Admissible (actions H S) D ∧ covered D = (swapSet H S)ᶜ := by
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_seq_basis (S × S)
  let D := fun n => firstSide H (b n)
  have a (n) : Admissible (actions H S) (D n) :=
    side_admissible H (hb.isOpen (mem_range_self n))
  have ad : Admissible (actions H S) (firstDefined D) :=
    ⟨first_meas (fun n => (a n).1),first_stable (fun n => (a n).2.1),
      first_oneWay (fun n => (a n).2.2)⟩
  refine ⟨_,ad,Set.Subset.antisymm (no_swap H ad) ?_⟩
  rintro ⟨x,y⟩ nswap
  let orbit := fun h : H => (h • y,h • x)
  have co : Continuous orbit :=
    (continuous_id.smul continuous_const).prodMk (continuous_id.smul continuous_const)
  have op : IsOpen (range orbit)ᶜ := (isCompact_range co).isClosed.isOpen_compl
  have out : (x,y) ∈ (range orbit)ᶜ := by
    rintro ⟨g,e⟩
    exact nswap ⟨g,congrArg Prod.snd e,congrArg Prod.fst e⟩
  obtain ⟨_,⟨n,rfl⟩,inside,sub⟩ := hb.exists_subset_of_mem_open out op
  apply first_covers D n
  left
  refine ⟨⟨1,by simpa only [one_smul] using inside⟩,?_⟩
  rintro ⟨g,hg⟩
  exact sub hg ⟨g,rfl⟩

theorem swap_measurable (S : Type*) [MetricSpace S] [CompactSpace S] [MeasurableSpace S]
    [BorelSpace S] [MulAction H S] [ContinuousSMul H S] :
    MeasurableSet (swapSet H S) := by
  obtain ⟨D,h,e⟩ := orientation H S
  rw [← compl_compl (swapSet H S),← e]
  exact (covered_meas h.1).compl

theorem tau_eq (ν : Measure S) [IsProbabilityMeasure ν] :
    tau ν (actions H S) = (ν.prod ν).real (swapSet H S) := by
  obtain ⟨D,h,e⟩ := orientation H S
  have z : Maximal ν (actions H S) D := by
    refine ⟨h,fun C hc => ?_⟩
    rw [e]
    exact measureReal_mono (no_swap H hc)
  rw [tau_maximal z,e,compl_compl]

end CompactAction
end EquivariantThinning
