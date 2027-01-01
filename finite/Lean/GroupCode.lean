module

public import FiniteDecisions
public import IIDCloud
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

/-!
# Invariant codes for ordering samples on a group

Encode the matrix of pairwise left differences. For two different
labelings of at least three points, compare an edge containing a chosen
vertex in exactly one labeling. This proves almost sure separation.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open scoped ENNReal
noncomputable section
namespace PoissonGroups

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Tuple (S : Type*) (n : ℕ) := Fin n → S

variable {S : Type*} [MeasurableSpace S] {n : ℕ}

structure OrderCode (ν : Measure S) (G : Set (S ≃ᵐ S)) (n : ℕ) where
  value : Tuple S n → ℝ
  meas : Measurable value
  stable : Invariant G value
  diffuse : DiffuseCode (fun _ : Fin n => ν) value
  distinct : ∀ᵐ x ∂iid ν n, Injective (fun π : Perm n => value (perm π x))

lemma avoid_value (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (i : Fin n) (s : S) : ∀ᵐ x ∂iid ν n, x i ≠ s := by
  have h : ∀ᵐ a ∂ν, a ≠ s := by simp [ae_iff]
  exact (measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving.ae h

lemma third {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  have hcard : ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have h := Finset.card_insert_le i ({j} : Finset (Fin n))
    simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at *
    omega
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨k,by simp_all⟩

section Group
variable [Group S] [MeasurableMul₂ S] [MeasurableInv S] [StandardBorelSpace S]

def lefts (S : Type*) [Group S] [MeasurableSpace S] [MeasurableMul S] :
    Set (S ≃ᵐ S) := Set.range MeasurableEquiv.mulLeft

def relative (x : Tuple S n) (i j : Fin n) := (x i)⁻¹ * x j

def gcode (x : Tuple S n) := embeddingReal (Fin n → Fin n → S) (relative x)

lemma gcode_meas : Measurable (gcode (n := n) (S := S)) := by
  apply (measurable_embeddingReal _).comp
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply i).inv.mul (measurable_pi_apply j)

omit [MeasurableInv S] in
lemma gcode_stable : Invariant (lefts S) (gcode (n := n)) := by
  rintro _ ⟨g,rfl⟩ x
  unfold gcode
  apply congrArg
  funext i j
  change (g * x i)⁻¹ * (g * x j) = (x i)⁻¹ * x j
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]

variable (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]

omit [MeasurableMul₂ S] [MeasurableInv S] in
lemma gcode_diffuse (hn : 3 ≤ n) :
    DiffuseCode (fun _ : Fin n => ν) gcode := by
  intro i
  filter_upwards with x
  intro t
  obtain ⟨j,hj,_⟩ := third hn i i
  by_cases ht : ∃ w : Tuple S n, gcode w = t
  · obtain ⟨w,rfl⟩ := ht
    filter_upwards [avoid_value ν i (x j * relative w j i)] with y hy
    intro he
    have eq := (measurableEmbedding_embeddingReal _).injective he
    have h1 := congrFun (congrFun eq j) i
    change relative (firstFresh i (x,y)) j i = relative w j i at h1
    unfold relative at h1
    rw [fresh_eq, fresh_neq hj] at h1
    exact hy ((inv_mul_eq_iff_eq_mul).mp h1)
  exact ae_of_all _ fun y he => ht ⟨_,he⟩

lemma gcode_ne (hn : 3 ≤ n) {π σ : Perm n} (hne : π ≠ σ) :
    ∀ᵐ x ∂iid ν n, gcode (perm π x) ≠ gcode (perm σ x) := by
  obtain ⟨i,hi⟩ : ∃ i, π i ≠ σ i := by
    by_contra! eq
    exact hne (Equiv.ext eq)
  obtain ⟨j,hj,hj'⟩ := third hn i (σ.symm (π i))
  have e1 : π j ≠ π i := fun eq => hj (π.injective eq)
  have e2 : σ j ≠ π i := fun eq => hj' (σ.eq_symm_apply.mpr eq)
  have mp := mp_firstFresh (fun _ : Fin n => ν) (π i)
  have me : MeasurableSet {x : Tuple S n | gcode (perm π x) ≠ gcode (perm σ x)} :=
    (measurableSet_eq_fun (gcode_meas.comp (mp_perm ν π).measurable)
      (gcode_meas.comp (mp_perm ν σ).measurable)).compl
  unfold iid
  rw [← mp.map_eq]
  apply (ae_map_iff mp.measurable.aemeasurable me).mpr
  apply (Measure.ae_prod_iff_ae_ae (me.preimage mp.measurable)).mpr
  filter_upwards with x
  filter_upwards [avoid_value ν (π i) (x (π j) * ((x (σ j))⁻¹ * x (σ i)))] with y hy
  intro he
  have eq := (measurableEmbedding_embeddingReal _).injective he
  have h1 := congrFun (congrFun eq j) i
  change relative (perm π (firstFresh (π i) (x,y))) j i =
    relative (perm σ (firstFresh (π i) (x,y))) j i at h1
  simp only [relative,perm,comp_apply,fresh_eq,fresh_neq e1,fresh_neq e2,fresh_neq hi.symm] at h1
  exact hy ((inv_mul_eq_iff_eq_mul).mp h1)

def groupCode (hn : 3 ≤ n) : OrderCode ν (lefts S) n where
  value := gcode
  meas := gcode_meas
  stable := gcode_stable
  diffuse := gcode_diffuse ν hn
  distinct := by
    have h : ∀ᵐ x ∂iid ν n, ∀ π σ : Perm n, gcode (perm π x) = gcode (perm σ x) → π = σ := by
      apply ae_all_iff.mpr
      intro π
      apply ae_all_iff.mpr
      intro σ
      by_cases he : π = σ
      · exact ae_of_all _ fun _ _ => he
      filter_upwards [gcode_ne ν hn he] with _ hx using fun h => (hx h).elim
    filter_upwards [h] with _ hx using fun _ _ => hx _ _

end Group
end PoissonGroups
