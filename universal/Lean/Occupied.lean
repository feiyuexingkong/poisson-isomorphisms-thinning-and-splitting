module

public import Numbering
public import PointSlots

@[expose] public section

/-!
# Measurable extraction of the occupied sites

The list of candidate centers is determined by the configuration of
points with a close neighbor. Only the enumeration, which is used for
a probability calculation, involves an externally chosen origin.
-/
open MeasureTheory MeasurableSpace Set Function Bornology Metric
noncomputable section
namespace UniversalPoisson.Sites
open Config

variable {E : Type*} [MetricSpace E]

def core (x : Config E) : Config E :=
  ⟨skeleton x.pts,fun A ba =>
    (x.locallyFinite A ba).subset (fun _ h => ⟨h.1.1,h.2⟩)⟩

def lone (z : E) : Config E :=
  ⟨{z},fun _ _ => (Set.finite_singleton z).subset inter_subset_left⟩

variable [MeasurableSpace E] [StandardBorelSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E]

theorem core_meas : Measurable (core (E := E)) := by
  let A (x : Config E) := {p | ∃ q ∈ x.pts, p ≠ q ∧ dist p q < 1}
  have ma : MeasurableSet {z : Config E × E | z.2 ∈ A z.1} :=
    point_exists (P := fun p : (Config E × E) × E =>
      p.1.2 ≠ p.2 ∧ dist p.1.2 p.2 < 1) measurable_fst
      ((measurableSet_eq_fun measurable_fst.snd measurable_snd).compl.inter
        (measurableSet_lt (measurable_fst.snd.dist measurable_snd) measurable_const))
  exact variable_cut (A := A) measurable_id ma

omit [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] in
theorem lone_meas : Measurable (lone (E := E)) := by
  apply measurable_generateFrom (s := generators E)
  rintro _ ⟨B,hb,_,rfl⟩
  have he : lone ⁻¹' miss B = Bᶜ := by
    ext z
    simp [in_miss,lone,eq_empty_iff_forall_notMem]
  rw [he]
  exact hb.compl

theorem guards_meas : Measurable (fun x : Config E × E => cut (guard x.2) x.1) :=
  variable_cut (A := fun z : Config E × E => guard z.2) measurable_fst
    (measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const)

namespace Candidates

structure Realized (C : Candidates E) where
  all : Config E → Config E
  meas : Measurable all
  pts : ∀ x, (all x).pts = C.centers x.pts

variable {C : Candidates E} (a : C.Realized)

namespace Realized

def available (x : Config E) : Config E := a.all (core x)

theorem available_meas : Measurable a.available := a.meas.comp core_meas

omit [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] in
theorem available_pts (x : Config E) : (a.available x).pts = C.centers (skeleton x.pts) :=
  a.pts _

def site (x : Config E) (c z : E) := c ∈ (a.available x).pts ∧
  z ∈ inner c ∧ cut (guard c) x = lone z

omit [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] in
theorem site_iff (x : Config E) (c z : E) : a.site x c z ↔ C.occupied x.pts c z := by
  rw [site,a.available_pts]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => congrArg Config.pts h,fun h => Config.ext h⟩

variable [Nonempty E]

theorem site_meas : MeasurableSet {p : (Config E × E) × E | a.site p.1.1 p.1.2 p.2} :=
  (mem_graph.preimage ((a.available_meas.comp measurable_fst.fst).prodMk measurable_fst.snd)).inter
    ((measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const).inter
      (measurableSet_eq_fun (guards_meas.comp measurable_fst) (lone_meas.comp measurable_snd)))

omit [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E] in
theorem site_unique (p : Config E × E) (z w : E) (hz : a.site p.1 p.2 z)
    (hw : a.site p.1 p.2 w) : z = w :=
  C.unique ((a.site_iff _ _ _).mp hz) ((a.site_iff _ _ _).mp hw)

def active (x : Config E) := cut {c | ∃ z, a.site x c z} (a.available x)

theorem active_meas : Measurable a.active :=
  variable_cut (A := fun x => {c | ∃ z, a.site x c z}) a.available_meas
    (unique_graph (R := fun (p : Config E × E) z => a.site p.1 p.2 z) a.site_meas a.site_unique)

omit [StandardBorelSpace E] [SecondCountableTopology E] [OpensMeasurableSpace E] [Nonempty E] in
theorem in_active {x : Config E} {c : E} :
    c ∈ (a.active x).pts ↔ ∃ z, C.occupied x.pts c z := by
  refine ⟨fun h => h.2.imp (fun z => (a.site_iff _ c z).mp),?_⟩
  rintro ⟨z,hz⟩
  have h := (a.site_iff x c z).mpr hz
  exact ⟨h.1,z,h⟩

def holder : Config E × E → E :=
  (pick_unique (R := fun (p : Config E × E) z => a.site p.1 p.2 z) a.site_meas a.site_unique).choose

theorem holder_meas : Measurable a.holder :=
  (pick_unique (R := fun (p : Config E × E) z => a.site p.1 p.2 z) a.site_meas a.site_unique).choose_spec.1

theorem holder_eq {x : Config E} {c z : E} (h : C.occupied x.pts c z) :
    a.holder (x,c) = z :=
  (pick_unique (R := fun (p : Config E × E) z => a.site p.1 p.2 z) a.site_meas a.site_unique).choose_spec.2
    (x,c) z ((a.site_iff _ _ _).mpr h)

theorem holder_occupied {x : Config E} {c : E} (hc : c ∈ (a.active x).pts) :
    C.occupied x.pts c (a.holder (x,c)) := by
  obtain ⟨z,hz⟩ := a.in_active.mp hc
  rwa [a.holder_eq hz]

end Realized
end Candidates
end UniversalPoisson.Sites
