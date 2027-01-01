module

public import SeedNest

@[expose] public section

/-!
# Ranks of positions in a finite parent cell

Ranks are computed from all visible points of the target color. They
do not require any choice of representatives of the base cells.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S T : Type*}

def rank (C : Finset I) (Y : I → Cloud S) (u : I → S → ℝ) (t : ℝ) : ℕ :=
  ∑ i ∈ C, count (u i ⁻¹' Iio t) (Y i)

lemma rank_lt (C : Finset I) (Y : I → Cloud S) (u : I → S → ℝ)
    {i : I} (hi : i ∈ C) {x : S} (hx : x ∈ (Y i).pts)
    {t : ℝ} (lt : u i x < t) : rank C Y u (u i x) < rank C Y u t := by
  classical
  let F (k : I) (s : ℝ) := (Y k).pts.filter (fun z => z ∈ u k ⁻¹' Iio s)
  have sub (k) : F k (u i x) ⊆ F k t := by
    intro y hy
    obtain ⟨hy,h⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy,lt_trans h lt⟩
  apply Finset.sum_lt_sum (fun k _ => Finset.card_le_card (sub k))
  refine ⟨i,hi,Finset.card_lt_card ⟨sub i,?_⟩⟩
  intro rev
  have h : x ∈ F i t := Finset.mem_filter.mpr ⟨hx,lt⟩
  exact lt_irrefl (u i x) (Finset.mem_filter.mp (rev h)).2

lemma rank_unique (C : Finset I) (Y : I → Cloud S) {u : I → S → ℝ}
    (hu : Injective (uncurry u)) {i j : I} (hi : i ∈ C) (hj : j ∈ C)
    {x y : S} (hx : x ∈ (Y i).pts) (hy : y ∈ (Y j).pts)
    (e : rank C Y u (u i x) = rank C Y u (u j y)) : i = j ∧ x = y := by
  rcases lt_trichotomy (u i x) (u j y) with h|h|h
  · exact ((rank_lt C Y u hi hx h).ne e).elim
  · have p : (i,x) = (j,y) := hu h
    exact Prod.ext_iff.mp p
  exact ((rank_lt C Y u hj hy h).ne e.symm).elim

variable [MeasurableSpace S]

lemma count_move (g : S ≃ᵐ S) (X : Cloud S) (A : Set S) :
    count A (X.move g) = count (g ⁻¹' A) X := by
  classical
  simp only [count,Cloud.move,Finset.filter_map,Finset.card_map]
  rfl

lemma rank_transport {C D : Finset I} {Y Z : I → Cloud S} {u v : I → S → ℝ}
    (e : I ≃ I) (g : I → S ≃ᵐ S) (hc : ∀ k, e k ∈ D ↔ k ∈ C)
    (hy : ∀ k ∈ C, Z (e k) = (Y k).move (g k))
    (hv : ∀ k ∈ C, ∀ x, v (e k) (g k x) = u k x) (t : ℝ) :
    rank D Z v t = rank C Y u t := by
  have eq : D = C.map e.toEmbedding := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp [hc]
  rw [rank,rank,eq,Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  change count (v (e k) ⁻¹' Iio t) (Z (e k)) = _
  rw [hy k hk,count_move]
  apply congrArg (count · (Y k))
  ext x
  simp [hv k hk]

variable [MeasurableSpace T] [StandardBorelSpace S]

lemma count_param {X : T → Cloud S} {u : T → S → ℝ} {t : T → ℝ}
    (mx : Measurable X) (mu : Measurable (uncurry u)) (mt : Measurable t) :
    Measurable (fun z => count (u z ⁻¹' Iio (t z)) (X z)) := by
  classical
  apply measurable_by_fiber (measurable_card.comp mx)
  intro n
  let Y : {z | (X z).card = n} → Class S n := fun z => ⟨X z,z.property⟩
  have my : Measurable Y := (mx.comp measurable_subtypeVal).subtype_mk
  have e (z : {z | (X z).card = n}) :
      count (u z ⁻¹' Iio (t z)) (X z) =
        ∑ i, if u z (enum (Y z) i) < t z then (1 : ℕ) else 0 := by
    have h := count_sample (u z ⁻¹' Iio (t z)) (enum_inj (Y z))
    rw [enum_sample,Finset.card_filter] at h
    simpa only [mem_preimage,mem_Iio] using h
  simp only [comp_def,e]
  apply Finset.measurable_sum
  intro i _
  have h : Measurable (fun z => enum (Y z) i) :=
    (measurable_pi_apply i).comp (measurable_enum.comp my)
  exact Measurable.ite (measurableSet_lt (mu.comp (measurable_subtypeVal.prodMk h))
    (mt.comp measurable_subtypeVal)) measurable_const measurable_const

lemma rank_meas (C : Finset I) {Y : T → I → Cloud S} {u : T → I → S → ℝ} {t : T → ℝ}
    (my : Measurable Y) (mu : ∀ i, Measurable (fun p : T × S => u p.1 i p.2))
    (mt : Measurable t) : Measurable (fun z => rank C (Y z) (u z) (t z)) :=
  Finset.measurable_sum _ fun i _ =>
    count_param ((measurable_pi_apply i).comp my) (mu i) mt

end Binary
end PoissonGroups
