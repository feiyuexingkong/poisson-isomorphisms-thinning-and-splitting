module

public import AddChannels

@[expose] public section

/-!
# A single deterministic map for the high, mixed, central, ordinary and rare events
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

variable {a b x y : ℝ} {η : Bool}

lemma no_center {A : Set (Cloud (X p))} (u : A ⊆ D.fiber active) :
    Disjoint A (D.ordinary p ∪ D.E p) := by
  refine disjoint_left.mpr fun C h t => ?_
  have e := ((D.fiber_active C).mp (u h)).2
  have r : C ∈ D.pure p := t.elim And.left fun g => D.E_pure g
  exact e.ne' r.2

lemma raw_rule (p : ℕ) [Fact p.Prime] (h : 0 ≤ a) (b : ℝ) (η t : Bool)
    (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    ∃ T, Thinning (D.group p) T ∧ ∀ B, MeasurableSet B → ∅ ∉ B →
      (D.input p a).real (T ⁻¹' B) =
        ((D.input p a).real (D.highSet p a b η ∩ D.remove ⁻¹' B) +
          ((D.input p a).real (D.mixedChoice p a b η x ∩ D.outside ⁻¹' B) +
            (D.input p a).real (D.centerChoice p a b η x y ∩ D.pickCenter ⁻¹' B))) +
        ((if t then (D.input p a).real (D.ordinary p ∩ D.pureChoice p ⁻¹' B) else 0) +
         (if η then (D.input p a).real (D.E p ∩ B) else 0)) := by
  have q := D.high_ok p a b η
  have m := D.mixedChoice_ok p a b η x
  have s := D.centerChoice_ok p a b η x y
  have g := D.ordinary_ok p
  have w := D.rare_ok p
  have u := D.restricted q (D.remove_ok p) a
  have v := D.restricted m (D.outside_valid p) a
  have z := D.restricted s (D.center_ok p) a
  have r := (D.restricted g (D.pureChoice_ok p) a).enable t
  have l := (D.restricted w Thinning.identity a).enable η
  have c := v.add z h m (disjoint_left.mpr fun _ i j => j.2 i.1)
  have e := u.add c h q (disjoint_left.mpr fun _ i j => j.elim
    (fun d => d.2 i) (fun d => d.2 (D.high_mid hx i)))
  have f := r.add l h g (disjoint_left.mpr fun _ i j => i.2 j)
  have k := e.add f h (q.union (m.union s)) (D.no_center
    (fun _ b => b.elim And.left (fun c => c.elim (fun d => d.1.1) (fun d => d.1.1))))
  obtain ⟨T,H,_,K⟩ := k
  exact ⟨T,H,K⟩

end Density
end EquivariantThinning.Tori.Late.Cycle
