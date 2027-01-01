module

public import PalmLift

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm

namespace Config

open Line

variable {μ ν : Measure (State ℝ)} {S T : Set (State ℝ)} {f g : State ℝ → State ℝ}

def stationaryRenewal (F : Measure ℝ) : Measure Config := (renewal F id).map observe

lemma lift_mp (a : On plain plain μ ν f S)
    (hm : ∀ᵐ p ∂μ, Valid id p) (hn : ∀ᵐ p ∂ν, Valid id p) (L : Lift S f) :
    MeasurePreserving L.code (μ.map observe) (ν.map observe) := by
  refine ⟨L.meas,?_⟩
  rw [Measure.map_map L.meas observe_meas,← a.mp.map_eq,Measure.map_map observe_meas a.mp.measurable]
  exact Measure.map_congr ((regular_full a hm hn).mono L.correct)

lemma lift_inv (a : On plain plain μ ν f S) (b : On plain plain ν μ g T)
    (hm : ∀ᵐ p ∂μ, Valid id p) (hn : ∀ᵐ p ∂ν, Valid id p)
    (L : Lift S f) (K : Lift T g) (hi : ∀ᵐ p ∂μ, g (f p) = p) :
    ∀ᵐ x ∂μ.map observe, K.code (L.code x) = x := by
  refine (ae_map_iff observe_meas.aemeasurable
    (measurableSet_eq_fun (K.meas.comp L.meas) measurable_id)).mpr ?_
  filter_upwards [regular_full a hm hn, a.mp.quasiMeasurePreserving.ae (regular_full b hn hm),hi]
    with p hp hq he
  rw [Function.comp_apply,id_eq,L.correct _ hp,K.correct _ hq,he]

def domain (S : Set (State ℝ)) (f : State ℝ → State ℝ) : Set Config := observe '' regular S f

lemma domain_meas (a : On plain plain μ ν f S) : MeasurableSet (domain S f) :=
  (regular_meas a).image_of_measurable_injOn observe_meas (observe_inj.mono fun _ hx => hx.1.2)

lemma domain_full (a : On plain plain μ ν f S)
    (hm : ∀ᵐ p ∂μ, Valid id p) (hn : ∀ᵐ p ∂ν, Valid id p) :
    ∀ᵐ x ∂μ.map observe, x ∈ domain S f :=
  (ae_map_iff observe_meas.aemeasurable (domain_meas a)).mpr
    ((regular_full a hm hn).mono fun p hp => ⟨p,hp,rfl⟩)

lemma lift_local (a : On plain plain μ ν f S)
    (hm : ∀ᵐ p ∂μ, Valid id p) (hn : ∀ᵐ p ∂ν, Valid id p) (L : Lift S f) :
    Local view view (μ.map observe) L.code := by
  classical
  let r (n : ℕ) (x : Config) := if x ∈ domain S f then (L.rad n x : ℕ∞) else ⊤
  refine ⟨r,fun n => Measurable.ite (domain_meas a)
    ((measurable_of_countable (fun k : ℕ => (k:ℕ∞))).comp (L.rad_meas n)) measurable_const,?_,?_⟩
  · intro n
    filter_upwards [domain_full a hm hn] with x hx
    simp [r,hx]
  intro n x y h
  by_cases hx : x ∈ domain S f
  · simp only [r,hx,↓reduceIte,View.sees_coe] at h
    obtain ⟨p,hp,rfl⟩ := hx
    exact L.determines n _ hp _ h
  · simp only [r,hx,↓reduceIte,View.sees_top] at h
    subst y
    exact fun _ _ => Iff.rfl

lemma lift_moves (a : On plain plain μ ν f S) (L : Lift S f)
    {p : State ℝ} (hp : p ∈ regular S f) (s : ℝ) :
    L.code (move s (observe p)) = move s (L.code (observe p)) := by
  rw [← observe_move hp.1.2, L.correct (translate id s p) ((regular_stable a).1 _ hp s),L.correct _ hp,
    ← observe_move hp.2]
  exact congrArg observe (a.moves _ hp.1.1 s)

lemma lift_flips (a : On plain plain μ ν f S) (L : Lift S f)
    {p : State ℝ} (hp : p ∈ regular S f) :
    L.code (mirror (observe p)) = mirror (L.code (observe p)) := by
  rw [← observe_mirror hp.1.2, L.correct (reflect id id p) ((regular_stable a).2 _ hp),L.correct _ hp,
    ← observe_mirror hp.2]
  exact congrArg observe (a.flips _ hp.1.1)

lemma lift_commutes (a : On plain plain μ ν f S)
    (hm : ∀ᵐ p ∂μ, Valid id p) (hn : ∀ᵐ p ∂ν, Valid id p) (L : Lift S f) :
    ∀ᵐ x ∂μ.map observe, Commutes view view L.code x := by
  filter_upwards [domain_full a hm hn] with x hx
  obtain ⟨p,hp,rfl⟩ := hx
  refine ⟨lift_moves a L hp,lift_flips a L hp,fun s => ?_⟩
  change L.code (move s (mirror (observe p))) = move s (mirror (L.code (observe p)))
  rw [← lift_flips a L hp,← observe_mirror hp.1.2]
  exact lift_moves a L ((regular_stable a).2 _ hp) s

theorem lift_iso (d : Bridge plain plain μ ν)
    (hm : ∀ᵐ p ∂μ, Valid id p) (hn : ∀ᵐ p ∂ν, Valid id p)
    (L : Lift d.source d.forward) (K : Lift d.target d.backward) :
    Nonempty (Iso view view (μ.map observe) (ν.map observe)) :=
  ⟨⟨L.code,K.code,lift_mp d.direct hm hn L,lift_mp d.inverse hn hm K,
    lift_inv d.direct d.inverse hm hn L K d.left_inv,
    lift_inv d.inverse d.direct hn hm K L d.right_inv,
    lift_local d.direct hm hn L,lift_local d.inverse hn hm K,
    lift_commutes d.direct hm hn L,lift_commutes d.inverse hn hm K⟩⟩

/-- Upgrade a sequence bridge to an isomorphism of locally finite point
sets with Borel locality radii and arbitrary exterior completions. -/
theorem realize {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (d : Bridge plain plain (renewal F id) (renewal G id))
    (hp : ∀ᵐ x ∂F, 0 < x) (hq : ∀ᵐ y ∂G, 0 < y) :
    Nonempty (Iso view view (stationaryRenewal F) (stationaryRenewal G)) := by
  obtain ⟨L⟩ := lift_exists d.direct
  obtain ⟨K⟩ := lift_exists d.inverse
  exact lift_iso d (renewal_valid measurable_id hp) (renewal_valid measurable_id hq) L K

end Config
end RenewalSymmetry.Palm
