module

public import ConfigStandard

@[expose] public section

/-!
# Stable sites for extracting independent marks

Only points with a close neighbour enter the frame-selection rule.
A point inserted in the inner ball of an empty guard region has no
such neighbour. This permits exact one-site resampling, including the
other candidates' occupancy tests.
-/
open Set Function Metric Bornology MeasureTheory
noncomputable section
namespace UniversalPoisson.Sites

variable {E : Type*} [MetricSpace E]

def skeleton (x : Set E) : Set E :=
  {p | p ∈ x ∧ ∃ q ∈ x, p ≠ q ∧ dist p q < 1}

def guard (c : E) := ball c 3
def inner (c : E) := ball c (1/4)

theorem small {z c : E} (hz : z ∈ inner c) : z ∈ guard c :=
  mem_ball.mpr ((mem_ball.mp hz).trans (by norm_num : (1:ℝ)/4 < 3))

theorem isolated {x : Set E} {c z : E} (h : x ∩ guard c = ∅)
    (hz : z ∈ inner c) {a : E} (ha : a ∈ x) : 1 < dist a z := by
  have hn : ¬ dist a c < 3 := fun ht =>
    (show a ∉ x ∩ guard c by rw [h]; simp) ⟨ha,mem_ball.mpr ht⟩
  linarith [dist_triangle a z c,mem_ball.mp hz]

theorem skeleton_insert {x : Set E} {c z : E} (h : x ∩ guard c = ∅)
    (hz : z ∈ inner c) : skeleton (insert z x) = skeleton x := by
  ext p
  constructor
  · rintro ⟨hp,q,hq,hpq,hd⟩
    rcases hp with rfl | hp
    · rcases hq with rfl | hq
      · exact (hpq rfl).elim
      · rw [dist_comm] at hd
        exact ((isolated h hz hq).not_ge hd.le).elim
    · rcases hq with rfl | hq
      · exact ((isolated h hz hp).not_ge hd.le).elim
      · exact ⟨hp,q,hq,hpq,hd⟩
  · rintro ⟨hp,q,hq,hpq,hd⟩
    exact ⟨Or.inr hp,q,Or.inr hq,hpq,hd⟩

/-- A rule based on the skeleton, with separated candidate centers. -/
structure Candidates (E : Type*) [MetricSpace E] where
  centers : Set E → Set E
  far : ∀ D, ∀ c ∈ centers D, ∀ b ∈ centers D, c ≠ b → 6 ≤ dist c b

namespace Candidates

variable (C : Candidates E) {x : Set E} {c z : E}

def occupied (x : Set E) (c z : E) : Prop :=
  c ∈ C.centers (skeleton x) ∧ z ∈ inner c ∧ x ∩ guard c = {z}

def free (x : Set E) (c : E) : Prop :=
  c ∈ C.centers (skeleton x) ∧ x ∩ guard c = ∅

theorem occupant_mem (h : C.occupied x c z) : z ∈ x :=
  (show z ∈ x ∩ guard c by rw [h.2.2]; simp).1

theorem unique (h : C.occupied x c z) {w} (hw : C.occupied x c w) : z = w :=
  singleton_eq_singleton_iff.mp (h.2.2.symm.trans hw.2.2)

theorem vacant_after_removal (h : C.occupied x c z) : C.free (x \ {z}) c := by
  have he : (x \ {z}) ∩ guard c = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro a ⟨⟨ha,hn⟩,hg⟩
    exact hn (h.2.2 ▸ (show a ∈ x ∩ guard c from ⟨ha,hg⟩))
  have hs := skeleton_insert he h.2.1
  rw [insert_sdiff_singleton,insert_eq_of_mem (C.occupant_mem h)] at hs
  exact ⟨hs ▸ h.1,he⟩

theorem add (h : C.free x c) (hz : z ∈ inner c) :
    C.occupied (insert z x) c z := by
  refine ⟨by rw [skeleton_insert h.2 hz]; exact h.1,hz,?_⟩
  rw [insert_inter_of_mem (small hz),h.2]
  simp

theorem other (h : C.free x c) (hz : z ∈ inner c) {b w : E} (hne : b ≠ c) :
    C.occupied (insert z x) b w ↔ C.occupied x b w := by
  unfold occupied
  rw [skeleton_insert h.2 hz]
  by_cases hb : b ∈ C.centers (skeleton x)
  · have hn : z ∉ guard b := by
      intro hzb
      have hp := C.far _ _ h.1 _ hb (Ne.symm hne)
      have hd := dist_triangle c z b
      rw [dist_comm c z] at hd
      linarith [mem_ball.mp (small hz),mem_ball.mp hzb]
    rw [insert_inter_of_notMem hn]
  · simp [hb]

theorem replace (h : C.occupied x c z) {v : E} (hv : v ∈ inner c) :
    C.occupied (insert v (x \ {z})) c v ∧
    skeleton (insert v (x \ {z})) = skeleton x ∧
    ∀ b ≠ c, ∀ w, C.occupied (insert v (x \ {z})) b w ↔ C.occupied x b w := by
  have hf := C.vacant_after_removal h
  have eq : insert z (x \ {z}) = x := by
    rw [insert_sdiff_singleton,insert_eq_of_mem (C.occupant_mem h)]
  have hs := skeleton_insert hf.2 h.2.1
  rw [eq] at hs
  refine ⟨C.add hf hv,(skeleton_insert hf.2 hv).trans hs.symm,?_⟩
  intro b hb w
  have ho := C.other hf h.2.1 (w := w) hb
  rw [eq] at ho
  exact (C.other hf hv hb).trans ho.symm

end Candidates
end UniversalPoisson.Sites
