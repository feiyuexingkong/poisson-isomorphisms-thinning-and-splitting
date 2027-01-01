module

public import PalmAnchorRadius

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm

namespace Config
open Line Completion

variable {μ ν : Measure (State ℝ)} {S : Set (State ℝ)} {f : State ℝ → State ℝ}

lemma regular_nonempty {p : State ℝ} (hp : p ∈ regular S f) :
    (observe p).pts.Nonempty :=
  ⟨point id p 0,(mem_observe hp.1.2.1).mpr ⟨0,rfl⟩⟩

namespace Lift

lemma anchor_determines (a : On plain plain μ ν f S) (L : Lift S f)
    {p : State ℝ} (hp : p ∈ regular S f) (n : ℕ) (y : Config)
    (h : same (first (covers L.rad n) (observe p)) (observe p) y) :
    same n (anchored L.code (observe p)) (anchored L.code y) := by
  have hc : observe p ∈ succeeds (covers L.rad n) :=
    covers_exists L.rad n (regular_nonempty hp)
  refine (first_pass hc).determine ?_ h
  intro z _ k u
  rw [← observe_move hp.1.2]
  exact L.determines k _ ((regular_stable a).1 _ hp z) u

lemma commute_on (a : On plain plain μ ν f S) (L : Lift S f)
    {p : State ℝ} (hp : p ∈ regular S f) : Commutes view view L.code (observe p) := by
  refine ⟨lift_moves a L hp,lift_flips a L hp,fun s => ?_⟩
  change L.code (move s (mirror (observe p))) = move s (mirror (L.code (observe p)))
  rw [← lift_flips a L hp,← observe_mirror hp.1.2]
  exact lift_moves a L ((regular_stable a).2 _ hp) s

def symRadius (L : Lift S f) (n : ℕ) (x : Config) :=
  max (first (covers L.rad n) x) (first (covers L.rad n) (mirror x))

lemma symRadius_meas (L : Lift S f) (n : ℕ) : Measurable (L.symRadius n) :=
  let m := first_meas (covers_meas L.rad_meas n)
  m.max (m.comp mirror_meas)

/-- Modify the code only outside its certified samples. Each exceptional
input is now processed from nearest input points in both orientations. -/
def symmetrize (a : On plain plain μ ν f S) (L : Lift S f) : Lift S f where
  code := symmetric L.code
  rad := L.symRadius
  meas := symmetric_meas L.meas
  rad_meas := L.symRadius_meas
  correct p hp :=
    (symmetric_correct (regular_nonempty hp) (commute_on a L hp)).trans (L.correct p hp)
  determines n p hp y h := by
    have e := anchor_determines a L hp n y
      (down _ _ _ h _ (le_max_left _ _))
    have u : same (first (covers L.rad n) (mirror (observe p))) (mirror (observe p)) (mirror y) :=
      down _ _ _ h.mirror _ (le_max_right _ _)
    rw [← observe_mirror hp.1.2] at u
    have e' := (anchor_determines a L ((regular_stable a).2 _ hp) n (mirror y) u).mirror
    change same n (mirror (anchored L.code (observe (reflect id id p))))
      (mirror (anchored L.code (mirror y))) at e'
    rw [observe_mirror hp.1.2] at e'
    exact fun t ht => or_congr (e t ht) (e' t ht)

end Lift

/-- All completions are admissible for locality. The isometry identities
hold everywhere, including empty and finite configurations. -/
theorem realize_exact {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (d : Bridge plain plain (renewal F id) (renewal G id))
    (hp : ∀ᵐ x ∂F, 0 < x) (hq : ∀ᵐ y ∂G, 0 < y) :
    ∃ i : Iso view view (stationaryRenewal F) (stationaryRenewal G), i.Exact := by
  obtain ⟨L⟩ := lift_exists d.direct
  obtain ⟨K⟩ := lift_exists d.inverse
  let L' := L.symmetrize d.direct
  let K' := K.symmetrize d.inverse
  have hm := renewal_valid (len := id) measurable_id hp
  have hn := renewal_valid (len := id) measurable_id hq
  exact ⟨⟨L'.code,K'.code,lift_mp d.direct hm hn L',lift_mp d.inverse hn hm K',
    lift_inv d.direct d.inverse hm hn L' K' d.left_inv,
    lift_inv d.inverse d.direct hn hm K' L' d.right_inv,
    lift_local d.direct hm hn L',lift_local d.inverse hn hm K',
    lift_commutes d.direct hm hn L',lift_commutes d.inverse hn hm K'⟩,
    symmetric_commutes L.code,symmetric_commutes K.code⟩

end Config
end RenewalSymmetry.Palm
