module

public import OneCenter

@[expose] public section

/-!
# A marked deletion from any nonempty torus component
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

structure Guide (p : ℕ) [Fact p.Prime] (k : ℕ) where
  remove : Cloud (X p) → Cloud (X p)
  one : Cloud (X p) → Cloud (X p)
  coin : Cloud (X p) → ℝ
  remove_ok : Thinning (D.group p) remove
  one_ok : Thinning (D.group p) one
  coin_meas : Measurable coin
  coin_inv : ∀ g ∈ D.group p, ∀ C, coin (C.move g) = coin C
  only : ∀ C, one C ⊆ D.core C
  single : ∀ z : Vec p, z none = k+1 → ∀ᵐ C ∂D.conditionalLaw z, (one C).card = 1
  joint : ∀ z : Vec p, z none = k → 1 ≤ CircleRows.length z →
    ∀ t ∈ Icc (0:ℝ) 1, ∀ B, MeasurableSet B →
      (D.conditionalLaw (duplicate z none)).real ({C | coin C < t} ∩ remove ⁻¹' B) =
        t * (D.conditionalLaw z).real B

def guide_zero (p : ℕ) [Fact p.Prime] : D.Guide p 0 where
  remove := D.outside
  one := D.core
  coin := turn ∘ D.relative
  remove_ok := D.outside_valid p
  one_ok := D.core_valid p
  coin_meas := turn_measurable.comp (D.relative_meas p)
  coin_inv := fun _ h C => congrArg turn (D.relative_inv h C)
  only := fun _ => Finset.Subset.refl _
  single z h := by
    filter_upwards [D.conditional_shape z] with C e
    rw [D.core_shape,e,h]
  joint := fun z h q _ t _ => D.one_core_law z h q t.1 t.2

lemma thinning_chain {f g : Cloud S → Cloud S} {G : Set (S ≃ᵐ S)}
    (h : Thinning G f) (u : Thinning G g) : Thinning G (f ∘ g) :=
  ⟨h.meas.comp u.meas,fun _ => Finset.Subset.trans (h.sub _) (u.sub _),
    fun k e C => by simp only [Function.comp_apply,u.equiv _ e,h.equiv _ e]⟩

lemma core_law (z : Vec p) :
    MeasurePreserving D.core (D.conditionalLaw z) ((D.model p).positions none (z none)) := by
  let F := D.model p
  have h : MeasurePreserving (Function.eval none) (F.conditional z) (F.positions none (z none)) :=
    measurePreserving_eval _ _
  have e : D.core ∘ F.merge =ᵐ[F.conditional z] Function.eval none := by
    filter_upwards [D.good_parts z] with Y hY
    exact congrFun hY none
  refine ⟨D.core_meas p,?_⟩
  rw [conditionalLaw,Measure.map_map (D.core_meas p) F.merge_meas,Measure.map_congr e,h.map_eq]

abbrev Series (p : ℕ) [Fact p.Prime] (k : ℕ) :=
  Ordered ((D.model p).comp none) (D.group p) (k+1)

lemma deletion_joint {k : ℕ} (o : D.Series p k) (z : Vec p) (r : z none = k)
    (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) (B : Set (Cloud (X p))) (m : MeasurableSet B) :
    (D.conditionalLaw (duplicate z none)).real
      ({C | o.U (D.core C) < t} ∩ D.replace (o.keep (Nat.lt_succ_self k)) ⁻¹' B) =
      t * (D.conditionalLaw z).real B := by
  let F := D.model p
  let T := o.keep (Nat.lt_succ_self k)
  have u := o.valid (Nat.lt_succ_self k)
  have e : (F.positions none (z none+1)).map (fun x => (T x,o.U x)) =
      (F.positions none (z none)).prod unitLaw := by
    rw [r]
    exact o.keep_product _
  have b := F.cut_real z none u.meas o.mu (measurableSet_Iio (a := t)) (m.preimage F.merge_meas) e
  rw [uniform_sublevel h.1 h.2] at b
  have a := (measurableSet_lt (o.mu.comp (D.core_meas p)) (measurable_const (a := t))).inter
    (m.preimage (D.replace_valid u).meas)
  simp only [Function.comp_apply] at a
  unfold F at b
  rw [D.conditional_real _ a,D.conditional_real _ m,← b]
  apply measureReal_congr
  filter_upwards [D.good_parts (duplicate z none)] with Y hY
  simp only [mem_preimage,mem_inter_iff,mem_ofPred_eq,Function.comp_apply,Function.eval,mem_Iio,
    core,replace,hY]

end Density
end EquivariantThinning.Tori.Late.Cycle
