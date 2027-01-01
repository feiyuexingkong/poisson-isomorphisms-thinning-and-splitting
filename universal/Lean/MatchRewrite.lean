module

public import WindowMatch

@[expose] public section

/-! # Matching the rewritten point process -/
open Set Function Metric MeasureTheory Filter Bornology
open scoped NNReal ENNReal Topology
noncomputable section
namespace UniversalPoisson.Local
open Config Sites Clusters Levels Frames Codes UniversalPoisson.Tree UniversalPoisson.Tree.Forest

variable {d : ℕ} [NeZero d] {r b : ℝ≥0} {μ ν : Measure (Process d)}

variable {x y a a' : Process d} {R : ℝ} {g : Space d ≃ᵢ Space d}

theorem Rewrite.interior (p : Rewrite x a) {c z : Space d} (hc : c ∈ (centers x).pts)
    (hz : z ∈ inner c) : z ∈ a.pts ↔ z = putAt x c (mark a c) := by
  rw [p.replacement hc]
  have h := (realized d).holder_occupied (x := a) (c := c) (by rw [← p.equal] at hc; exact hc)
  exact ⟨fun e => by
    have m : z ∈ a.pts ∩ guard c := ⟨e,small hz⟩
    rw [h.2.2] at m
    exact m, fun e => e.symm ▸ (rule d).occupant_mem h⟩

theorem Rewrite.exterior (p : Rewrite x a) {z : Space d}
    (h : ¬∃ c ∈ (centers x).pts, z ∈ inner c) : z ∈ a.pts ↔ z ∈ x.pts := by
  exact (eq_on (show cut (exposed (centers x)) a = cut (exposed (centers x)) x by
    have t := p.outside
    change cut (exposed (centers a)) a = _ at t
    rw [p.equal] at t
    exact t) h)

theorem Rewrite.matched (p : Rewrite x a) (q : Rewrite y a')
    (h : Match g (R + 50) x y)
    (m : ∀ c ∈ (centers x).pts, dist c 0 ≤ R + 1 → mark a' (g c) = mark a c) :
    Match g R a a' := by
  have s : Match g (R+1) (centers x) (centers y) := h.sites (by linarith)
  intro z hz
  have l (c : Space d) (e : z ∈ inner c) : dist c 0 ≤ R+1 := by
    have k := mem_ball.mp e
    linarith [dist_triangle c z 0, dist_comm z c]
  have j (c : Space d) : g z ∈ inner (g c) ↔ z ∈ inner c := by
    simp only [Sites.inner,mem_ball,g.isometry.dist_eq]
  by_cases f : ∃ c ∈ (centers x).pts, z ∈ inner c
  · obtain ⟨c,hc,e⟩ := f
    have t := l c e
    have k := (s c t).mp hc
    have u : putAt y (g c) (mark a c) = g (putAt x c (mark a c)) :=
      sample_cov measurable_snd attached_meas g (s := (core x,c))
        (t := (core y,g c)) rfl (h.frame hc (by linarith)).1 _
    rw [p.interior hc e,q.interior k ((j c).mpr e),m c hc t,u,g.injective.eq_iff]
  have f' : ¬∃ c ∈ (centers y).pts, g z ∈ inner c := by
    rintro ⟨c,hc,e⟩
    obtain ⟨w,rfl⟩ := g.surjective c
    have t := (j w).mp e
    exact f ⟨w,(s w (l w t)).mpr hc,t⟩
  rw [p.exterior f,q.exterior f']
  exact h z (by linarith)

end UniversalPoisson.Local
