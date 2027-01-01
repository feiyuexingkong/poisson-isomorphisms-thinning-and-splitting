module

public import CutLaw

@[expose] public section

/-!
# Equivariant ordered deletion on the original product space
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

namespace Source

variable {F} {m : ℕ} (R : F.Source m)

abbrev Index (I : Type*) (m : ℕ) :=
  P (m+1) × (Fin (m+1) → I) × P (m+1)

def event (r : Index I m) :=
  perm r.2.2 ⁻¹' R.region r.2.1 r.1 1

def selected (r : Index I m) (x : Fin (m+1) → S) :=
  (kept r.1 (perm r.2.2 x),R.residual r.2.1 r.1 (perm r.2.2 x))

def dummy (F : Family I S) (m : ℕ) : (Fin m → S) × ℝ :=
  (fun _ => (Eventually.of_forall (f := ae F.law) (fun _ => trivial)).exists.choose,0)

def decision := patch R.event R.selected (dummy F m)

def Y (x : Fin (m+1) → S) := (R.decision x).1

def V (x : Fin (m+1) → S) := (R.decision x).2

lemma event_meas [MeasurableEq S] (r : Index I m) : MeasurableSet (R.event r) :=
  (R.region_meas _ _ _).preimage (meas_perm _)

lemma selected_meas (r : Index I m) : Measurable (R.selected r) :=
  ((kept_meas _).comp (meas_perm _)).prodMk ((R.residual_meas _ _).comp (meas_perm _))

lemma event_unique [MeasurableEq S] : UniqueCell R.event := by
  rintro x ⟨σ,l,π⟩ ⟨ρ,q,κ⟩ p r
  have a : π = κ := (R.arcs.domain _).unique x _ _ p.2.2 r.2.2
  subst κ
  have u : F.labels (perm π x) = l := p.2.1
  have v : F.labels (perm π x) = q := r.2.1
  have z := u.symm.trans v
  clear v
  subst q
  have e : σ = ρ := R.region_unique (x := perm π x) (l := l) p r
  rw [e]

variable [MeasurableEq S]

lemma decision_meas : Measurable R.decision :=
  patch_meas R.event_unique R.event_meas R.selected_meas _

lemma Y_meas : Measurable R.Y := measurable_fst.comp R.decision_meas
lemma V_meas : Measurable R.V := measurable_snd.comp R.decision_meas

lemma on_event {x} {r : Index I m} (p : x ∈ R.event r) :
    R.decision x = R.selected r x := patch_on R.event_unique _ _ p

omit [MeasurableEq S] in
lemma off_event {x} (p : ¬ ∃ r, x ∈ R.event r) : R.V x = 0 := by
  rw [V,decision,patch_off _ _ p]
  rfl

lemma unit (x) : R.V x ∈ Icc (0:ℝ) 1 := by
  by_cases p : ∃ r, x ∈ R.event r
  · obtain ⟨r,p⟩ := p
    rw [V,R.on_event p]
    have q := R.residual_unit (x := perm r.2.2 x) (l := r.2.1) (σ := r.1) p
    exact ⟨q.1.le,q.2⟩
  · rw [R.off_event p]
    exact ⟨le_rfl,zero_le_one⟩

end Source

end Family
end Tori
end EquivariantThinning
