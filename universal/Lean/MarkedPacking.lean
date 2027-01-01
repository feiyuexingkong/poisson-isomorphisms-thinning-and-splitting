module

public import PackingWeights

@[expose] public section

/-! # No retained site inside a finite packing of test balls -/
open Set Function Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
namespace UniversalPoisson.Clusters
open Config Sites Codes Tree.Forest

variable {d : ℕ} [NeZero d] {r : ℝ≥0} {μ : Measure (Process d)}

def noLive (p : ℕ → Space d) (n : ℕ) (q : ℝ) :
    Set (Data (Space d) × (ℕ → ℝ)) :=
  {w | ∀ j : Fin n, ∀ i : ℕ, dist (numbered 0 w.1.1 i) (p j) < 1/2 → q ≤ w.2 i}

omit [NeZero d] in
theorem noLive_meas (p : ℕ → Space d) (n : ℕ) (q : ℝ) : MeasurableSet (noLive p n q) := by
  unfold noLive
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have m : Measurable (fun w : Data (Space d) × (ℕ → ℝ) => numbered 0 w.1.1 i) :=
    (numbered_meas 0).comp (measurable_fst.fst.prodMk measurable_const)
  exact (measurableSet_lt (m.dist measurable_const) measurable_const).imp
    (measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd))

theorem hit_number (o : Space d) (x : Process d) (h : x ∈ hit o) :
    ∃ i, dist (numbered 0 ((realized d).active x) i) o < 1/2 := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨position 0 ((realized d).active x) c,by rwa [numbered_of_mem 0 hc]⟩

theorem point_unique {x : Process d} (g : x ∈ (realized d).plentiful)
    {i j : ℕ} {o : Space d}
    (bi : dist (numbered 0 ((realized d).active x) i) o < 1/2)
    (bj : dist (numbered 0 ((realized d).active x) j) o < 1/2) : i = j := by
  apply numbered_injective 0 g
  by_contra ne
  have hi := ((realized d).holder_occupied (numbered_good 0 g i).1).1
  have hj := ((realized d).holder_occupied (numbered_good 0 g j).1).1
  have a := (rule d).far _ _ hi _ hj ne
  let v := numbered 0 ((realized d).active x)
  change 6 ≤ dist (v i) (v j) at a
  change dist (v i) o < 1/2 at bi
  change dist (v j) o < 1/2 at bj
  linarith [dist_triangle (v i) o (v j),dist_comm o (v j)]

theorem seed_test {x : Process d} (g : x ∈ (realized d).plentiful)
    {p : ℕ → Space d} (sep : ∀ i j, i < j → 100 ≤ dist (p i) (p j)) (n : ℕ) (q : ℝ) :
    seeds ℕ (Prod.mk ((realized d).describe x) ⁻¹' noLive p n q) =
      stack (unitLaw (Ici q)) p n x := by
  let v := numbered 0 ((realized d).active x)
  let s := (Finset.range n).filter (fun j => x ∈ hit (p j))
  let I (j : ℕ) := if h : x ∈ hit (p j) then (hit_number _ _ h).choose else 0
  have b (j) (hj : x ∈ hit (p j)) : dist (v (I j)) (p j) < 1/2 := by
    rw [show I j = (hit_number _ _ hj).choose by simp [I,hj]]
    exact (hit_number _ _ hj).choose_spec
  have inj : InjOn I (s : Set ℕ) := by
    intro i hi j hj eq
    have a := b i (Finset.mem_filter.mp hi).2
    have c := b j (Finset.mem_filter.mp hj).2
    rw [eq] at a
    have t : dist (p i) (p j) < 1 := by
      linarith [dist_triangle (p i) (v (I j)) (p j),dist_comm (p i) (v (I j))]
    rcases lt_trichotomy i j with h|h|h
    · linarith [sep _ _ h]
    · exact h
    · linarith [sep _ _ h,dist_comm (p i) (p j)]
  have e : Prod.mk ((realized d).describe x) ⁻¹' noLive p n q =
      Set.pi (s.image I : Set ℕ) (fun _ => Ici q) := by
    ext u
    constructor
    · intro a i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j1,j2⟩ := Finset.mem_filter.mp hj
      exact a ⟨j,Finset.mem_range.mp j1⟩ _ (b _ j2)
    · intro a j i bi
      have h : x ∈ hit (p j) := ⟨v i,(numbered_good 0 g i).1,bi⟩
      have eq := point_unique g (b _ h) (i := I j) (j := i) bi
      exact a i (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr j.isLt,h⟩,eq⟩)
  rw [e,seeds,Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ici),Finset.prod_image inj]
  exact Finset.prod_filter _ (fun _ => unitLaw (Ici q))

end UniversalPoisson.Clusters
