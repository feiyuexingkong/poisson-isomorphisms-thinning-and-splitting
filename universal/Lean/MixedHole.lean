module

public import HoleCoordinate

@[expose] public section

/-! # Negative correlation between a central retained site and a hole -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Levels
open Config Sites Clusters

variable {d : ℕ} {r : ℝ≥0} {μ : Measure (Process d)}


open Codes Tree.Forest

variable {w v : State d} {g : Space d ≃ᵢ Space d} {o z : Space d}
    {i j i' j' k : ℕ} {R B : ℝ}

/-- Potentially modified sites relevant to the unit ball. -/
def awake (d : ℕ) (s : ℝ) : Set (State d) := (hole 0 (5/2) s)ᶜ

theorem awake_meas (d : ℕ) (s : ℝ) : MeasurableSet (awake d s) := (hole_meas _ _ _).compl

theorem awake_iff {s : ℝ} : w ∈ awake d s ↔
    ∃ i, dist (pt w i) 0 < 5/2 ∧ w.2 i < s := by
  simp [awake,hole,pt]

theorem local_mixed {q s : ℝ} (hs : s ≤ 1) (h : s ≤ q)
    (u : Regular w) (o : Space d) (R : ℝ) :
    seeds ℕ (Prod.mk w.1 ⁻¹' (awake d s ∩ hole o R q)) ≤
    ENNReal.ofReal s * seeds ℕ (Prod.mk w.1 ⁻¹' hole o R q) := by
  let D := (u.limited (isBounded_ball (x := o) (r := R))).toFinset
  have eq : Prod.mk w.1 ⁻¹' hole o R q = Set.pi (D : Set ℕ) (fun _ => Ici q) := by
    ext v
    have b (i : ℕ) : i ∈ D ↔ dist (pt w i) o < R := by simp [D]
    exact ⟨fun a i hi => a i ((b i).mp hi),fun a i hi => a i ((b i).mpr hi)⟩
  rw [preimage_inter,eq]
  by_cases g : ∃ i, dist (pt w i) 0 < 5/2
  · obtain ⟨i,l⟩ := g
    refine le_trans (measure_mono ?_) (coordinate_hole hs h i D)
    rintro v ⟨m,a⟩
    obtain ⟨j,hj,c⟩ := awake_iff.mp m
    change dist (pt w j) 0 < 5/2 at hj
    have z : i = j := by
      by_contra ne
      linarith [u.far i j ne,dist_triangle (pt w i) 0 (pt w j),dist_comm 0 (pt w j)]
    exact ⟨z.symm ▸ (show v j < s from c),a⟩
  have n : Prod.mk w.1 ⁻¹' awake d s = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨i,l,_⟩ := awake_iff.mp hv
    exact g ⟨i,l⟩
  rw [n,empty_inter,measure_empty]
  exact bot_le

variable [NeZero d]

theorem mixed_hole (P : Poisson volume r μ) (hr : 0 < r)
    {q s : ℝ} (hs : s ≤ 1) (h : s ≤ q) (o : Space d) (R : ℝ) :
    law μ (awake d s ∩ hole o R q) ≤ ENNReal.ofReal s * law μ (hole o R q) := by
  have m := hole_meas o R q
  rw [law,Measure.prod_apply ((awake_meas d s).inter m),Measure.prod_apply m,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left m)]
  apply lintegral_mono_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (regular P hr)] with a ha
  obtain ⟨u,hg⟩ := ha.exists
  exact local_mixed hs h hg o R

end UniversalPoisson.Levels
