module

public import ClusterBorel

@[expose] public section

/-! # Selecting the frame from the public data at a recognized center -/
open MeasureTheory Set Function Metric
open scoped ENNReal NNReal
noncomputable section
namespace UniversalPoisson.Clusters
open Config Frames Sites Codes

variable {d : ℕ} [NeZero d]

def atCenter (a : Label (Space d)) (p : Tuple d) : Prop :=
  Recognized a.1.pts p ∧ center p = a.2

theorem at_meas : MeasurableSet {w : Label (Space d) × Tuple d | atCenter w.1 w.2} :=
  (recognized_meas.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
    (measurableSet_eq_fun (center_meas.comp measurable_snd) measurable_fst.snd)

theorem at_unique (a : Label (Space d)) (p q : Tuple d) (hp : atCenter a p)
    (hq : atCenter a q) : p = q := by
  by_contra hn
  have h := hp.1.far hq.1 hn
  rw [hp.2,hq.2,dist_self] at h
  norm_num at h

def listed : Label (Space d) → Tuple d :=
  (pick_unique (R := atCenter) at_meas at_unique).choose

theorem listed_meas : Measurable (listed (d := d)) :=
  (pick_unique (R := atCenter) at_meas at_unique).choose_spec.1

theorem listed_eq {a : Label (Space d)} {p : Tuple d} (ha : atCenter a p) : listed a = p :=
  (pick_unique (R := atCenter) at_meas at_unique).choose_spec.2 a p ha

def unitFrame (d : ℕ) : Frame d :=
  ⟨EuclideanSpace.basisFun (Fin d) ℝ,(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent⟩

open scoped Classical

def attached (a : Label (Space d)) : Frame d :=
  if h : Good (listed a) then ⟨edges (listed a),h.ind⟩ else unitFrame d

theorem attached_meas : Measurable (attached (d := d)) := by
  let u (a : Label (Space d)) := if Good (listed a) then edges (listed a) else (unitFrame d).val
  have m : Measurable u := Measurable.ite
    (good_open.measurableSet.preimage listed_meas)
    (edges_cont.measurable.comp listed_meas) measurable_const
  have e : u = fun a => (attached a).val := by
    funext a
    by_cases h : Good (listed a) <;> simp [attached,u,h]
  rw [e] at m
  exact m.subtype_mk

theorem attached_eq {x : Process d} {p : Tuple d} (a : Recognized x.pts p) :
    (attached (x,center p)).val = edges p := by
  have h : atCenter (x,center p) p := ⟨a,rfl⟩
  simp only [attached,listed_eq h,dite_eq_left a.good]

def codec (d : ℕ) [NeZero d] :
    Code (Label (Space d)) (Space d) (fun a => normalized volume (inner a.2)) :=
  localCode measurable_snd attached_meas

theorem cells (d : ℕ) : Cells volume (fun a : Label (Space d) => inner a.2) :=
  Candidates.Realized.inner_cells
    (fun c => (measure_ball_pos volume c (by norm_num : (0:ℝ) < 1/4)).ne')
    (fun _ => measure_ball_lt_top.ne)

def euclideanSlots (d : ℕ) [NeZero d] :
    Slots (volume : Measure (Space d)) ℕ (Data (Space d)) (Label (Space d)) :=
  (realized d).slots 0 (cells d) (codec d)

theorem slots_iso {r : ℝ≥0} {μ : Measure (Process d)} (h : Poisson volume r μ)
    (g : ∀ᵐ x ∂μ, x ∈ (realized d).plentiful) :
    IsoAt μ ((μ.map (realized d).describe).prod (Tree.Forest.seeds ℕ)) (euclideanSlots d).display :=
  (realized d).site_isomorphism 0 h g (cells d) (codec d)

end UniversalPoisson.Clusters
