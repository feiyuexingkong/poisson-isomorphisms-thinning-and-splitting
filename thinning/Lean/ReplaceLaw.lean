module

public import ReplaceCore

@[expose] public section

/-!
# A kernel calculation on the central component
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

open Rounding
variable {z y : Vec p} {T : Cloud (X p) → Cloud (X p)}

lemma replace_law (m : Measurable T) (q : ∀ i, i ≠ none → z i = y i)
    (t : MeasurePreserving T ((D.model p).positions none (z none))
      ((D.model p).positions none (y none))) :
    MeasurePreserving (D.replace T) (D.conditionalLaw z) (D.conditionalLaw y) := by
  let F := D.model p
  let f (i : L p) : Cloud (X p) → Cloud (X p) := if i = none then T else id
  have v (i : L p) : MeasurePreserving (f i) (F.positions i (z i)) (F.positions i (y i)) := by
    by_cases e : i = none
    · subst i
      simpa only [f,ite_true] using t
    rw [q i e,show f i = id from ite_eq_right e]
    exact MeasurePreserving.id _
  have eq : changed none T = (fun a i => f i (a i)) := by
    funext a i
    by_cases e : i = none <;> simp [changed,f,e]
  have h : MeasurePreserving (changed none T) (F.conditional z) (F.conditional y) := by
    rw [eq]
    exact measurePreserving_pi _ _ (f := f) v
  have u : Measurable (D.replace T) := F.merge_meas.comp ((change_meas none m).comp F.parts_meas)
  have e : (D.replace T) ∘ F.merge =ᵐ[F.conditional z] F.merge ∘ changed none T := by
    filter_upwards [D.good_parts z] with Y hY
    simp only [Function.comp_apply,replace,F,hY]
  refine ⟨u,?_⟩
  rw [conditionalLaw,conditionalLaw,Measure.map_map u F.merge_meas,Measure.map_congr e,
    ← Measure.map_map F.merge_meas h.measurable,h.map_eq]

lemma outside_law (z : Vec p) (e : z none = 0) :
    MeasurePreserving D.outside (D.conditionalLaw (duplicate z none)) (D.conditionalLaw z) := by
  apply D.replace_law measurable_const (fun i h => by simp [duplicate,h])
  rw [duplicate,ite_eq_left rfl,e]
  refine ⟨measurable_const,?_⟩
  rw [Measure.map_const]
  simp only [measure_univ,one_smul]
  have t : sample (n := 0) (S := X p) = fun _ => ∅ := funext sample_empty
  rw [positions,t,Measure.map_const]
  simp

lemma central_invariance (z : Vec p) (v : V p) :
    MeasurePreserving (D.replace (Cloud.move (translate v))) (D.conditionalLaw z) (D.conditionalLaw z) := by
  let F := D.model p
  have h := F.preserves (translate v) (show translate v ∈ F.G from ⟨v,rfl⟩) none
  have q : MeasurePreserving (fun x => translate v ∘ x)
      (iid (F.comp none) (z none)) (iid (F.comp none) (z none)) :=
    measurePreserving_pi _ _ (f := fun _ => ⇑(translate v)) (fun _ => h)
  have m := move_measurable (translate v)
  apply D.replace_law m (fun _ _ => rfl)
  refine ⟨m,?_⟩
  have e : Cloud.move (translate v) ∘ sample (n := z none) =
      sample ∘ (fun x => translate v ∘ x) := funext fun _ => (move_sample _ _).symm
  rw [positions,Measure.map_map m measurable_sample,e,
    ← Measure.map_map measurable_sample q.measurable,q.map_eq]

end Density
end EquivariantThinning.Tori.Late.Cycle
