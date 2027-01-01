module

public import PairRule

@[expose] public section

/-!
# An invariant fundamental domain for the permutation action

If two permutations differ at index i, choose a second index j so the
entry at (j,i) of the second array avoids the fresh point of the first
array. The exceptional equality is then null by one-coordinate resampling.
Taking the strict minimum of the finitely many real codes gives the domain.
-/
open MeasureTheory Set Filter IIDCloud
noncomputable section
namespace EquivariantThinning
namespace Ordering
open Cube

abbrev P (n : ℕ) := Equiv.Perm (Fin n)

variable {S : Type*} [MeasurableSpace S] {n : ℕ}
variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)}
variable {r : S × S → ℝ}

structure Domain (ν : Measure S) (G : Set (S ≃ᵐ S)) (F : Set (Fin n → S)) : Prop where
  meas : MeasurableSet F
  stable : Cube.Stable G F
  simple : ∀ x ∈ F, Function.Injective x
  unique : ∀ x, ∀ π ρ : P n, perm π x ∈ F → perm ρ x ∈ F → π = ρ
  full : ∀ᵐ x ∂iid ν n, ∃ π, perm π x ∈ F

omit [MeasurableSpace S] in
@[simp] lemma perm_one (x : Fin n → S) : perm 1 x = x := rfl

omit [MeasurableSpace S] in
lemma perm_perm (π ρ : P n) (x : Fin n → S) :
    perm ρ (perm π x) = perm (π * ρ) x := rfl

lemma meas_perm (π : P n) : Measurable (perm π (S := S)) :=
  Measurable.of_eval fun i => measurable_pi_apply (π i)

lemma perm_move (π : P n) (g : S ≃ᵐ S) (x : Fin n → S) :
    perm π (move g x) = move g (perm π x) := rfl

lemma edge_ne (mr : Measurable r) (dr : Boxes.Diffuse ν r)
    {i j k l : Fin n} (hj : j ≠ i) (hk : k ≠ i) (hl : l ≠ i) :
    ∀ᵐ x ∂iid ν n, r (x j,x i) ≠ r (x k,x l) := by
  let M := fun _ : Fin n => ν
  let A := {x : Fin n → S | r (x j,x i) ≠ r (x k,x l)}
  have ma : MeasurableSet A := (measurableSet_eq_fun
    (mr.comp ((measurable_pi_apply j).prodMk (measurable_pi_apply i)))
    (mr.comp ((measurable_pi_apply k).prodMk (measurable_pi_apply l)))).compl
  have mp := mp_firstFresh M i
  change ∀ᵐ x ∂Measure.pi M, x ∈ A
  rw [← mp.map_eq]
  apply (ae_map_iff mp.measurable.aemeasurable ma).mpr
  apply (Measure.ae_prod_iff_ae_ae (ma.preimage mp.measurable)).mpr
  filter_upwards [(measurePreserving_eval M j).quasiMeasurePreserving.ae dr] with x hx
  filter_upwards [(measurePreserving_eval M i).quasiMeasurePreserving.ae
    (hx (r (x k,x l)))] with y hy
  simp only [A,mem_ofPred_eq,fresh_eq,fresh_neq hj,fresh_neq hk,fresh_neq hl]
  exact hy

lemma other_index (hn : 3 ≤ n) (i k : Fin n) : ∃ j, j ≠ i ∧ j ≠ k := by
  have h : ({i,k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    have h1 := Finset.card_insert_le i ({k} : Finset (Fin n))
    rw [Finset.card_singleton] at h1
    omega
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨j,by simpa using hj⟩

lemma code_ne (hn : 3 ≤ n) (mr : Measurable r) (dr : Boxes.Diffuse ν r)
    {π ρ : P n} (ne : π ≠ ρ) :
    ∀ᵐ x ∂iid ν n, pairCode (Fin n) r (perm π x) ≠ pairCode (Fin n) r (perm ρ x) := by
  obtain ⟨i,hi⟩ : ∃ i, π i ≠ ρ i := by
    by_contra! e
    exact ne (Equiv.Perm.ext e)
  obtain ⟨j,hj,hk⟩ := other_index hn i (ρ.symm (π i))
  have hρ : ρ j ≠ π i := fun e => hk (ρ.eq_symm_apply.mpr e)
  filter_upwards [edge_ne mr dr (π.injective.ne hj) hρ hi.symm] with x hx
  intro e
  have eq : entries r (perm π x) = entries r (perm ρ x) :=
    (measurableEmbedding_embeddingReal _).injective e
  exact hx (congrFun eq (j,i))

lemma code_injective (hn : 3 ≤ n) (mr : Measurable r) (dr : Boxes.Diffuse ν r) :
    ∀ᵐ x ∂iid ν n, Function.Injective (fun π => pairCode (Fin n) r (perm π x)) := by
  have all : ∀ᵐ x ∂iid ν n, ∀ π ρ : P n, π ≠ ρ →
      pairCode (Fin n) r (perm π x) ≠ pairCode (Fin n) r (perm ρ x) := by
    apply ae_all_iff.mpr
    intro π
    apply ae_all_iff.mpr
    intro ρ
    by_cases h : π = ρ
    · exact ae_of_all _ fun _ e => (e h).elim
    filter_upwards [code_ne hn mr dr h] with x hx
    exact fun _ => hx
  filter_upwards [all] with _ h
  exact fun i j he => by
    by_contra e
    exact h i j e he

def chamber (n : ℕ) (r : S × S → ℝ) : Set (Fin n → S) :=
  {x | Function.Injective x ∧ ∀ π : P n, π ≠ 1 →
    pairCode (Fin n) r x < pairCode (Fin n) r (perm π x)}

lemma chamber_meas [MeasurableEq S] (mr : Measurable r) :
    MeasurableSet (chamber n r) := by
  have eq : chamber n r = {x | Function.Injective x} ∩
      ⋂ π : P n, ⋂ _ : π ≠ 1,
        {x | pairCode (Fin n) r x < pairCode (Fin n) r (perm π x)} := by
    ext x
    simp [chamber]
  rw [eq]
  exact measurable_injective.inter (MeasurableSet.iInter fun π =>
    MeasurableSet.iInter fun _ => measurableSet_lt (pairCode_meas mr)
      ((pairCode_meas mr).comp (meas_perm π)))

lemma chamber_stable (ir : ∀ g ∈ G, ∀ x y, r (g x,g y) = r (x,y)) :
    Cube.Stable G (chamber n r) := by
  intro g hg x
  have hi : Function.Injective (move g x) ↔ Function.Injective x :=
    ⟨fun h => Function.Injective.of_comp (show Function.Injective (g ∘ x) from h),
      fun h => g.injective.comp h⟩
  simp only [chamber,mem_ofPred_eq,perm_move,pairCode_invariant ir g hg,hi]

omit [MeasurableSpace S] in
lemma chamber_min {x : Fin n → S} {π : P n} (h : perm π x ∈ chamber n r)
    {ρ : P n} (he : π ≠ ρ) :
    pairCode (Fin n) r (perm π x) < pairCode (Fin n) r (perm ρ x) := by
  have ne : π⁻¹ * ρ ≠ 1 := fun e => he (by
    calc
      π = π * (π⁻¹ * ρ) := by rw [e,mul_one]
      _ = ρ := mul_inv_cancel_left π ρ)
  simpa only [perm_perm,mul_inv_cancel_left] using h.2 _ ne

theorem domain_of_pair [MeasurableEq S] [NullSingletonClass ν] (hn : 3 ≤ n)
    (hd : PairStatistic ν G) : ∃ F : Set (Fin n → S), Domain ν G F := by
  obtain ⟨r,mr,dr,_,ir⟩ := hd
  refine ⟨chamber n r,chamber_meas mr,chamber_stable ir,fun _ hx => hx.1,?_,?_⟩
  · intro x π ρ a b
    by_contra he
    exact (chamber_min a he).not_ge (chamber_min b (Ne.symm he)).le
  filter_upwards [ae_injective ν n,code_injective hn mr dr] with x hx h
  obtain ⟨π,k⟩ := Finite.exists_min (fun π => pairCode (Fin n) r (perm π x))
  refine ⟨π,hx.comp π.injective,fun ρ hρ => ?_⟩
  rw [perm_perm]
  apply lt_of_le_of_ne (k (π * ρ))
  intro he
  have eq : π = π * ρ := h he
  exact hρ (mul_left_cancel (eq.symm.trans (mul_one π).symm))

end Ordering
end EquivariantThinning
