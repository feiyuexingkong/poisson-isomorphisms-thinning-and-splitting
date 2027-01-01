module

public import GroupCode

@[expose] public section

/-!
# Order codes from one conditionally diffuse statistic

Encode the values on all ordered m-subtuples of distinct indices.
A moved vertex occurs in exactly one of two selected subtuples
after two different permutations. Replacing it by a fresh independent
coordinate gives a diffuse first value and leaves the second fixed.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Subtuples

variable {S : Type*} [MeasurableSpace S] {m n : ℕ}

/-- An injection through a given index avoiding another. -/
lemma through (hm : 0 < m) (hn : m < n) {x y : Fin n} (h : x ≠ y) :
    ∃ e : Fin m ↪ Fin n, ∃ p, e p = x ∧ ∀ i, e i ≠ y := by
  cases n with
  | zero => omega
  | succ n =>
    let p : Fin m := ⟨0,hm⟩
    let f : Fin m → Fin (n+1) := y.succAbove ∘ Fin.castLE (Nat.le_of_lt_succ hn)
    have hf : Injective f := (Fin.succAbove_right_injective (p := y)).comp (Fin.castLE_injective _)
    have hy (i) : f i ≠ y := Fin.succAbove_ne y _
    let σ := Equiv.swap (f p) x
    have he : σ y = y := Equiv.swap_apply_of_ne_of_ne (hy p).symm h.symm
    refine ⟨⟨σ ∘ f,σ.injective.comp hf⟩,p,Equiv.swap_apply_left _ _,?_⟩
    exact fun i eq => hy i (σ.injective (eq.trans he.symm))

omit [MeasurableSpace S] in
lemma fresh_proj (e : Fin m ↪ Fin n) (p : Fin m) (x y : Tuple S n) :
    firstFresh p (x ∘ e,y ∘ e) = firstFresh (e p) (x,y) ∘ e := by
  funext i
  by_cases hi : i = p
  · subst i
    simp [fresh_eq]
  simp only [fresh_neq hi,comp_apply,fresh_neq (e.injective.ne hi)]

variable {ν : Measure S} [IsProbabilityMeasure ν] {G : Set (S ≃ᵐ S)}
  {z : Tuple S m → ℝ}

def array (z : Tuple S m → ℝ) (x : Tuple S n) (e : Fin m ↪ Fin n) := z (x ∘ e)
def code (z : Tuple S m → ℝ) (x : Tuple S n) :=
  embeddingReal ((Fin m ↪ Fin n) → ℝ) (array z x)

lemma code_meas (mz : Measurable z) : Measurable (code (n := n) z) := by
  apply (measurable_embeddingReal _).comp
  exact Measurable.of_eval fun e : Fin m ↪ Fin n =>
    mz.comp (Measurable.of_eval fun i => measurable_pi_apply (e i))

lemma code_stable (sz : Invariant G z) : Invariant G (code (n := n) z) := by
  intro g hg x
  unfold code
  apply congrArg
  funext e
  exact sz g hg (x ∘ e)

lemma proj_diffuse (hd : DiffuseCode (fun _ : Fin m => ν) z)
    (e : Fin m ↪ Fin n) (p : Fin m) :
    ∀ᵐ x ∂iid ν n, ∀ t : ℝ, ∀ᵐ y ∂iid ν n, z (firstFresh (e p) (x,y) ∘ e) ≠ t := by
  have mp := mp_proj ν e.injective
  filter_upwards [mp.quasiMeasurePreserving.ae (hd p)] with x hx
  intro t
  filter_upwards [mp.quasiMeasurePreserving.ae (hx t)] with y hy
  rw [← fresh_proj]
  exact hy

lemma code_diffuse (hm : 0 < m) (hn : m < n)
    (hd : DiffuseCode (fun _ : Fin m => ν) z) :
    DiffuseCode (fun _ : Fin n => ν) (code z) := by
  intro i
  obtain ⟨j,hj⟩ : ∃ j : Fin n, i ≠ j := by
    let p : Fin n := ⟨0,by omega⟩
    let q : Fin n := ⟨1,by omega⟩
    by_cases h : i = p
    · refine ⟨q,?_⟩
      rw [h]
      exact fun he => Nat.zero_ne_one (congrArg Fin.val he)
    exact ⟨p,h⟩
  obtain ⟨e,p,rfl,_⟩ := through hm hn hj
  filter_upwards [proj_diffuse hd e p] with x hx
  intro t
  by_cases ht : ∃ w : Tuple S n, code z w = t
  · obtain ⟨w,rfl⟩ := ht
    filter_upwards [hx (array z w e)] with y hy
    exact fun he => hy (congrFun ((measurableEmbedding_embeddingReal _).injective he) e)
  exact ae_of_all _ fun y he => ht ⟨_,he⟩

lemma code_ne (hm : 0 < m) (hn : m < n) (mz : Measurable z)
    (hd : DiffuseCode (fun _ : Fin m => ν) z) {π σ : Perm n} (hne : π ≠ σ) :
    ∀ᵐ x ∂iid ν n, code z (perm π x) ≠ code z (perm σ x) := by
  obtain ⟨i,hi⟩ : ∃ i, π i ≠ σ i := by
    by_contra! he
    exact hne (Equiv.ext he)
  have he : i ≠ σ.symm (π i) := fun h => hi ((σ.eq_symm_apply.mp h).symm)
  obtain ⟨e,p,rfl,avoid⟩ := through hm hn he
  let E : Fin m ↪ Fin n := e.trans π.toEmbedding
  have avoid' (u : Fin m) : σ (e u) ≠ E p := fun h => avoid u (σ.eq_symm_apply.mpr h)
  have mp := mp_firstFresh (fun _ : Fin n => ν) (E p)
  have me : MeasurableSet {x : Tuple S n | code z (perm π x) ≠ code z (perm σ x)} :=
    (measurableSet_eq_fun ((code_meas mz).comp (mp_perm ν π).measurable)
      ((code_meas mz).comp (mp_perm ν σ).measurable)).compl
  unfold iid
  rw [← mp.map_eq]
  apply (ae_map_iff mp.measurable.aemeasurable me).mpr
  apply (Measure.ae_prod_iff_ae_ae (me.preimage mp.measurable)).mpr
  filter_upwards [proj_diffuse hd E p] with x hx
  filter_upwards [hx (z (x ∘ σ ∘ e))] with y hy
  intro eq
  have heq := congrFun ((measurableEmbedding_embeddingReal _).injective eq) e
  change z (firstFresh (E p) (x,y) ∘ E) =
    z (firstFresh (E p) (x,y) ∘ σ ∘ e) at heq
  have heq' : firstFresh (E p) (x,y) ∘ σ ∘ e = x ∘ σ ∘ e :=
    funext fun u => fresh_neq (avoid' u) x y
  exact hy (heq.trans (congrArg z heq'))

def extend (hm : 0 < m) (hn : m < n) (mz : Measurable z) (sz : Invariant G z)
    (hd : DiffuseCode (fun _ : Fin m => ν) z) : OrderCode ν G n where
  value := code z
  meas := code_meas mz
  stable := code_stable sz
  diffuse := code_diffuse hm hn hd
  distinct := by
    have h : ∀ᵐ x ∂iid ν n, ∀ π σ : Perm n,
        code z (perm π x) = code z (perm σ x) → π = σ := by
      apply ae_all_iff.mpr
      intro π
      apply ae_all_iff.mpr
      intro σ
      by_cases he : π = σ
      · exact ae_of_all _ fun _ _ => he
      filter_upwards [code_ne hm hn mz hd he] with _ hx using fun h => (hx h).elim
    filter_upwards [h] with _ hx using fun _ _ => hx _ _

end Subtuples
end PoissonGroups
