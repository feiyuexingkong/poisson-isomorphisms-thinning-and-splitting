module

public import PureMass
public import ProductCut
public import ChannelSplit

@[expose] public section

/-!
# The law on configurations conditional on an entire component-count vector
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

abbrev Vec (p : ℕ) := L p → ℕ

def shape (C : Cloud (X p)) := counts ((D.model p).parts C)

def conditionalLaw (z : Vec p) := ((D.model p).conditional z).map (D.model p).merge

instance law_z (z : Vec p) : IsProbabilityMeasure (D.conditionalLaw z) :=
  (Measure.isProbabilityMeasure_map_iff (D.model p).merge_meas.aemeasurable).mpr inferInstance

lemma shape_meas (p : ℕ) [Fact p.Prime] : Measurable (D.shape (p := p)) :=
  counts_meas.comp (D.model p).parts_meas

lemma length_shape (C : Cloud (X p)) : CircleRows.length (D.shape C) = C.card :=
  (D.model p).card_parts C

lemma core_shape (C : Cloud (X p)) : (D.core C).card = D.shape C none := rfl

lemma within (i : L p) (m : ℕ) :
    ∀ᵐ C ∂(D.model p).positions i m, (D.model p).parts C i = C := by
  let F := D.model p
  apply (ae_map_iff measurable_sample.aemeasurable
    (measurableSet_eq_fun ((measurable_pi_apply i).comp F.parts_meas) measurable_id)).mpr
  have r : ∀ᵐ x ∂iid (F.comp i) m, ∀ j, F.label (x j) = i :=
    ae_all_iff.mpr fun j => (measurePreserving_eval (fun _ : Fin m => F.comp i) j).quasiMeasurePreserving.ae
      (F.support i)
  filter_upwards [ae_injective (F.comp i) m,r] with x hx p
  change F.parts (sample x) i = sample x
  ext y
  rw [F.mem_parts,mem_sample hx]
  exact and_iff_left_of_imp fun ⟨j,e⟩ => e ▸ p j

lemma good_parts (z : Vec p) :
    ∀ᵐ Y ∂(D.model p).conditional z, (D.model p).parts ((D.model p).merge Y) = Y := by
  let F := D.model p
  have a : ∀ᵐ Y ∂F.conditional z, ∀ i, F.parts (Y i) i = Y i :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun j => F.positions j (z j)) i).quasiMeasurePreserving.ae
      (D.within i _)
  filter_upwards [a] with Y h
  funext i
  ext x
  rw [F.mem_parts,F.mem_merge]
  constructor
  · rintro ⟨u,b⟩
    rwa [b] at u
  · intro t
    have b := (F.mem_parts _ i x).mp (show x ∈ (F.parts (Y i) i).pts from (h i).symm ▸ t)
    exact ⟨by rw [b.2]; exact t,b.2⟩

lemma conditional_shape (z : Vec p) : ∀ᵐ C ∂D.conditionalLaw z, D.shape C = z := by
  let F := D.model p
  apply (ae_map_iff F.merge_meas.aemeasurable
    (measurableSet_eq_fun (D.shape_meas p) measurable_const)).mpr
  filter_upwards [D.good_parts z,F.conditional_counts z] with x e t
  rw [shape,e,t]

lemma conditional_real (z : Vec p) {B : Set (Cloud (X p))} (m : MeasurableSet B) :
    (D.conditionalLaw z).real B = ((D.model p).conditional z).real ((D.model p).merge ⁻¹' B) := by
  rw [conditionalLaw,measureReal_def,Measure.map_apply (D.model p).merge_meas m,measureReal_def]

lemma sum_rows {a : ℝ} (h : 0 ≤ a) {B : Set (Cloud (X p))} (m : MeasurableSet B) :
    HasSum (fun z => (D.model p).rowProb a z * (D.conditionalLaw z).real B)
      ((D.input p a).real B) := by
  simp only [D.conditional_real _ m]
  exact (D.model p).process_rows h m

end Density
end EquivariantThinning.Tori.Late.Cycle
