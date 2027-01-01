module

public import ExactWindow

@[expose] public section

/-!
# A diffuse code for a compact action with a finite frame

Record which basic open sets meet the orbit of an ordered sample. An
ordered sample already determining a group element needs only one
additional point for this statistic to be diffuse in every coordinate.
-/

open MeasureTheory Set Function Filter TopologicalSpace IIDCloud EquivariantThinning.Cube
noncomputable section
namespace PoissonGroups
namespace Frame

variable {K S : Type*} [Group K] [TopologicalSpace K] [MulAction K S]
  [TopologicalSpace S] [ContinuousSMul K S] {n : ℕ}

def orbit (K : Type*) [Group K] [MulAction K S] (x : Tuple S n) :=
  range (fun k : K => fun i => k • x i)

def meets (K : Type*) [Group K] [MulAction K S] (U : Set (Tuple S n)) :=
  {x : Tuple S n | ∃ k : K, (fun i => k • x i) ∈ U}

lemma meets_open (K : Type*) [Group K] [TopologicalSpace K] [MulAction K S] [ContinuousSMul K S]
    {U : Set (Tuple S n)} (ho : IsOpen U) : IsOpen (meets K U) := by
  have e : meets K U = ⋃ k : K, (fun x : Tuple S n => fun i => k • x i) ⁻¹' U := by
    ext x
    simp [meets]
  rw [e]
  exact isOpen_iUnion fun k => ho.preimage
    (continuous_pi fun i => continuous_const.smul (continuous_apply i))

variable [SecondCountableTopology S]

abbrev Opens (S : Type*) [TopologicalSpace S] [SecondCountableTopology S] (n : ℕ) :=
  ↥(countableBasis (Tuple S n))

def entries (K : Type*) [Group K] [MulAction K S] (x : Tuple S n) (i : Opens S n) : ℝ :=
  hit (meets K i.val) x

def code (K : Type*) [Group K] [MulAction K S] (x : Tuple S n) :=
  embeddingReal (Opens S n → ℝ) (entries K x)

variable (K) [MeasurableSpace S] [BorelSpace S]

lemma measurable_code : Measurable (code K (S := S) (n := n)) := by
  apply (measurable_embeddingReal _).comp
  exact Measurable.of_eval fun i =>
    hit_meas (meets_open K ((isBasis_countableBasis _).isOpen i.property)).measurableSet

lemma invariant_code : Invariant (actions K S) (code K (n := n)) := by
  rintro _ ⟨g,rfl⟩ x
  unfold code
  apply congrArg
  funext i
  let y (j : Fin n) := g • x j
  have e : y ∈ meets K i.val ↔ x ∈ meets K i.val := by
    constructor
    · rintro ⟨k,h⟩
      exact ⟨k*g,by simpa only [mul_smul,y] using h⟩
    · rintro ⟨k,h⟩
      exact ⟨k*g⁻¹,by simpa only [y,mul_smul,inv_smul_smul] using h⟩
  change hit (meets K i.val) y = hit (meets K i.val) x
  by_cases h : x ∈ meets K i.val
  · simp [hit,h,e.mpr h]
  simp [hit,h,mt e.mp h]

variable [CompactSpace K] [T2Space S]

omit [MeasurableSpace S] [BorelSpace S] in
lemma separate {x y : Tuple S n} (e : code K x = code K y) :
    y ∈ orbit K x := by
  have co : IsCompact (orbit K x) := isCompact_range
    (continuous_pi fun i => continuous_id.smul continuous_const)
  by_contra hn
  obtain ⟨U,hu,hy,sub⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open
    (show y ∈ (orbit K x)ᶜ from hn) co.isClosed.isOpen_compl
  have no : x ∉ meets K U := by
    rintro ⟨k,hk⟩
    exact sub hk ⟨k,rfl⟩
  have yes : y ∈ meets K U := ⟨1,by simpa only [one_smul] using hy⟩
  have h := congrFun ((measurableEmbedding_embeddingReal _).injective e) (⟨U,hu⟩ : Opens S n)
  change hit (meets K U) x = hit (meets K U) y at h
  simp [hit,no,yes] at h

def Determines (K : Type*) [Group K] [MulAction K S] (x : Tuple S n) (i : Fin n) : Prop :=
  ∀ k : K, (∀ j, j ≠ i → k • x j = x j) → ∀ z : S, k • z = z

omit [BorelSpace S] in
theorem diffuse_code (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (frame : ∀ i, ∀ᵐ x ∂iid ν n, Determines K x i) :
    DiffuseCode (fun _ : Fin n => ν) (code K) := by
  intro i
  filter_upwards [frame i] with x hx
  intro t
  by_cases he : ∃ z : Tuple S n, code K (firstFresh i (x,z)) = t
  · obtain ⟨z,rfl⟩ := he
    filter_upwards [avoid_value ν i (z i)] with y hy
    intro eq
    obtain ⟨k,hk⟩ := separate K eq
    have fix : ∀ j, j ≠ i → k • x j = x j := fun j hj => by
      simpa only [fresh_neq hj] using congrFun hk j
    have p := congrFun hk i
    exact hy (by simpa only [fresh_eq,hx k fix] using p)
  exact ae_of_all _ fun y h => he ⟨y,h⟩

end Frame
end PoissonGroups
