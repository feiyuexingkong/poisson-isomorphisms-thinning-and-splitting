module

public import SeedReport

@[expose] public section

/-!
# Replacement on one count stratum

A single omitted coordinate suffices both for retaining a frame and
for preserving the entire output cloud. The initial m entries and the next shifted list
work for the initial and terminal assignments, respectively.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {G : Set (S ≃ᵐ S)}
  {n m : ℕ} [StandardBorelSpace S] [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma map_select {Y J : Type*} [MeasurableSpace Y] [Fintype J]
    (D : Decision ν G n J) (V : J → Tuple S n → Y) (d : Tuple S n → Y)
    (mv : ∀ j, Measurable (V j)) (md : Measurable d) :
    (iid ν n).map (D.select V d) =
      Measure.sum fun j => (Fintype.card (Perm n) : ℝ≥0∞) •
        ((iid ν n).restrict (D.D j 1)).map (V j) := by
  ext A ma
  have h := D.select_law V d (fun j => (mv j) ma)
  rw [Measure.map_apply (D.select_meas V d mv md) ma,Measure.sum_apply _ ma,
    ← ofReal_measureReal (measure_ne_top _ _),h,ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => mul_nonneg (by positivity) measureReal_nonneg),tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_apply,smul_eq_mul,Measure.map_apply (mv j) ma,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,ofReal_measureReal (measure_ne_top _ _)]

structure Stage (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (G : Set (S ≃ᵐ S)) (m : ℕ) (f : LabelRule S n)
    (R : Tuple S n → Report S m) : Prop where
  meas : Measurable R
  labels : ∀ π x, R (perm π x) = R x
  equiv : ∀ g ∈ G, ∀ x, R (g ∘ x) = carry g (R x)
  actual : ∀ x, (R x).1.1 = f x
  size : ∀ x, (R x).1.2.1 = n
  fresh : Refresh ν ((iid ν n).map R)
  frame : ∀ P : Tuple S m → Prop, (∀ᵐ t ∂iid ν m, P t) → m < n →
    ∀ᵐ x ∂iid ν n, ∃ t, (R x).1.2.2 = Sum.inr t ∧ P t

lemma stage_keep (hn : n ≤ m) :
    Stage ν G m (sample (n := n)) (fun x => ((sample x,n,Sum.inl ()),0,∅)) where
  meas := (measurable_sample.prodMk measurable_const).prodMk measurable_const
  labels π x := by rw [sample_perm]
  equiv g _ x := by simp [carry,move_sample]
  actual _ := rfl
  size _ := rfl
  fresh := by
    apply Refresh.idle (measurable_sample.prodMk measurable_const)
    filter_upwards [ae_injective ν n] with x hx
    simp [active,card_sample hx]
  frame _ _ lt := (hn.not_gt lt).elim

lemma stage_erase (hn : n ≤ m) :
    Stage ν G m (fun _ : Tuple S n => ∅) (fun x => ((∅,n,Sum.inl ()),0,sample x)) where
  meas := measurable_const.prodMk (measurable_const.prodMk measurable_sample)
  labels π x := by rw [sample_perm]
  equiv g _ x := by simp [carry,move_sample]
  actual _ := rfl
  size _ := rfl
  fresh := by
    let v : Sight S m := (∅,n,Sum.inl ())
    by_cases h : n = 0
    · subst n
      simp only [sample_empty]
      apply Refresh.idle measurable_const
      exact Eventually.of_forall fun _ => Nat.lt_irrefl 0
    have hp : 0 < n := Nat.pos_of_ne_zero h
    let r : Cloud S → Report S m := fun X => (v,0,X)
    have mr : Measurable r := measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have e : rebuild ν ∘ Prod.mk v = r ∘ draw ν n := by
      funext u
      simp [rebuild,r,v,hp,hn]
    change Refresh ν ((iid ν n).map (r ∘ sample))
    unfold Refresh
    rw [Measure.map_map measurable_fst (mr.comp measurable_sample)]
    change (iid ν n).map (r ∘ sample) =
      (((iid ν n).map (fun _ => v)).prod unitLaw).map (rebuild ν)
    rw [Measure.map_const,measure_univ,one_smul,Measure.dirac_prod,
      Measure.map_map (rebuild_meas ν) measurable_prodMk_left,e,
      ← Measure.map_map mr (draw_mp ν n).measurable,(draw_mp ν n).map_eq,
      Measure.map_map mr measurable_sample]
  frame _ _ lt := (hn.not_gt lt).elim

/-- A frame projection and a single coordinate absent from the frame
and every proper decision on this side. -/
structure Guide (L : Side n) (m : ℕ) where
  e : Port m n
  i : Fin n
  away : ∀ j, e j ≠ i
  proper : ∀ k, (L.size k).val < n → ∀ j, L.port k j ≠ i

def firstGuide (hn : m < n) : Guide (initial n) m where
  e := ⟨Fin.castLE hn.le,Fin.castLE_injective _⟩
  i := ⟨n-1,by omega⟩
  away j h := by
    have : j.val = n-1 := congrArg Fin.val h
    omega
  proper k lt j h := by
    have : j.val = n-1 := congrArg Fin.val h
    omega

def lastGuide (hn : m < n) : Guide (terminal n) m where
  e := ⟨fun j => ⟨j.val+1,by omega⟩,fun _ _ h =>
    Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
  i := ⟨0,by omega⟩
  away j h := by
    have : j.val + 1 = 0 := congrArg Fin.val h
    omega
  proper k lt j h := by
    have : k.val + j.val = 0 := congrArg Fin.val h
    change n-k.val < n at lt
    omega

end Binary
end PoissonGroups
