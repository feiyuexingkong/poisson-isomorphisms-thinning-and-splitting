module

public import LabelTuples

@[expose] public section

/-!
# Separating the order inside each block of equal labels
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

variable {n : ℕ}

def index (x : S) := (Fintype.equivFin I (F.label x)).val

lemma index_eq {x y : S} : F.index x = F.index y ↔ F.label x = F.label y :=
  ⟨fun a => (Fintype.equivFin I).injective (Fin.ext a),
    fun a => congrArg (fun i => (Fintype.equivFin I i).val) a⟩

lemma index_meas : Measurable F.index := by
  intro B _
  have e : F.index ⁻¹' B = ⋃ i : I, ⋃ _ : (Fintype.equivFin I i).val ∈ B,
      {x | F.label x = i} := by
    ext x
    simp [index]
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => F.fibre i

def localAngle (p : S × S) :=
  if F.label p.1 = F.label p.2 then F.angle p else 0

def sortEntry (p : S × S) := embeddingReal (ℕ × ℝ) (F.index p.1,F.localAngle p)

lemma sort_meas : Measurable F.sortEntry := by
  have m : MeasurableSet {p : S × S | F.label p.1 = F.label p.2} := by
    simp only [← F.index_eq]
    exact measurableSet_eq_fun (F.index_meas.comp measurable_fst) (F.index_meas.comp measurable_snd)
  exact (measurable_embeddingReal _).comp ((F.index_meas.comp measurable_fst).prodMk
    (Measurable.ite m F.measurable measurable_const))

lemma sort_inv (g) (hg : g ∈ F.G) (x y) :
    F.sortEntry (g x,g y) = F.sortEntry (x,y) := by
  simp [sortEntry,index,localAngle,F.stable g hg,F.invariant g hg]

lemma labels_of_code {x y : Fin n → S}
    (a : pairCode (Fin n) F.sortEntry x = pairCode (Fin n) F.sortEntry y) :
    ∀ i, F.label (x i) = F.label (y i) := by
  have t : entries F.sortEntry x = entries F.sortEntry y :=
    (measurableEmbedding_embeddingReal _).injective a
  intro i
  exact F.index_eq.mp (congrArg Prod.fst
    ((measurableEmbedding_embeddingReal (ℕ × ℝ)).injective (congrFun t (i,i))))

lemma angle_of_code {x y : Fin n → S}
    (a : pairCode (Fin n) F.sortEntry x = pairCode (Fin n) F.sortEntry y)
    {i j : Fin n} (b : F.label (x j) = F.label (x i)) :
    F.angle (x j,x i) = F.angle (y j,y i) := by
  have t : entries F.sortEntry x = entries F.sortEntry y :=
    (measurableEmbedding_embeddingReal _).injective a
  have u : F.localAngle (x j,x i) = F.localAngle (y j,y i) :=
    congrArg Prod.snd ((measurableEmbedding_embeddingReal (ℕ × ℝ)).injective (congrFun t (j,i)))
  have c := F.labels_of_code a
  simpa [localAngle,b,← c] using u

lemma equal_label_diffuse (x : S) (t : ℝ) :
    ∀ᵐ y ∂F.law, F.label x = F.label y → F.angle (x,y) ≠ t := by
  refine Label.mix_ae (fun i => ?_) _
  by_cases e : F.label x = i
  · filter_upwards [F.diffuse x i (by rw [e]; exact F.irrefl _) t] with y hy
    exact fun _ => hy
  · filter_upwards [F.support i] with y hy
    exact fun k => (e (k.trans hy)).elim

lemma angle_ae {i j : Fin n} (h : j ≠ i) {f : (Fin n → S) → ℝ} (m : Measurable f)
    (o : Omits i f) :
    ∀ᵐ x ∂iid F.law n, F.label (x j) = F.label (x i) → F.angle (x j,x i) ≠ f x := by
  let M := fun _ : Fin n => F.law
  let A := {x : Fin n → S | F.label (x j) = F.label (x i) → F.angle (x j,x i) ≠ f x}
  have ma : MeasurableSet A := by
    have a := measurableSet_eq_fun (F.index_meas.comp (measurable_pi_apply (X := fun _ => S) j))
      (F.index_meas.comp (measurable_pi_apply i))
    have b := measurableSet_eq_fun
      (F.measurable.comp ((measurable_pi_apply j).prodMk (measurable_pi_apply i))) m
    have u : A = ({x : Fin n → S | F.index (x j) = F.index (x i)} ∩
        {x | F.angle (x j,x i) = f x})ᶜ := by
      ext x
      simp [A,F.index_eq,imp_iff_not_or,ne_eq]
    rw [u]
    exact (a.inter b).compl
  have p := mp_firstFresh M i
  change ∀ᵐ x ∂Measure.pi M, x ∈ A
  rw [← p.map_eq]
  refine (ae_map_iff p.measurable.aemeasurable ma).mpr
    ((Measure.ae_prod_iff_ae_ae (ma.preimage p.measurable)).mpr (Eventually.of_forall fun x => ?_))
  filter_upwards [(measurePreserving_eval M i).quasiMeasurePreserving.ae
    (F.equal_label_diffuse (x j) (f x))] with y hy
  have k : f (firstFresh i (x,y)) = f x := o _ _ (fun _ q => fresh_neq q x y)
  simpa only [A,mem_ofPred_eq,fresh_neq h,fresh_eq,k] using hy

end Family
end Tori
end EquivariantThinning
