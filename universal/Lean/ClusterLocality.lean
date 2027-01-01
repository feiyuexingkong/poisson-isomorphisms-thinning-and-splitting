module

public import AttachedFrame

@[expose] public section

/-!
# Deterministic certificates for recognition, frames and occupants

The statements are valid on arbitrary locally finite completions,
without an almost-everywhere hypothesis.
-/
open Set Function Metric
noncomputable section
namespace UniversalPoisson.Clusters
open Config Frames Sites

variable {d : ℕ} [NeZero d] {c o z : Space d} {x y : Process d}

omit [NeZero d] in
theorem nearby_core (e : cut (ball c 47) x = cut (ball c 47) y)
    (hz : dist z c < 46) : z ∈ (core x).pts → z ∈ (core y).pts := by
  rintro ⟨a,w,b,n,t⟩
  have h : dist w c < 47 := by linarith [dist_triangle w z c,dist_comm z w]
  exact ⟨(eq_on e (mem_ball.mpr (hz.trans (by norm_num)))).mp a,
    w,(eq_on e (mem_ball.mpr h)).mp b,n,t⟩

theorem local_tuple {p : Tuple d} (a : Recognized (core x).pts p)
    (e : cut (ball (center p) 47) x = cut (ball (center p) 47) y) :
    Recognized (core y).pts p :=
  a.locality fun _ hz => ⟨nearby_core e hz,nearby_core e.symm hz⟩

theorem local_site (h : (rule d).occupied x.pts c z)
    (e : cut (ball c 47) x = cut (ball c 47) y) : (rule d).occupied y.pts c z := by
  obtain ⟨⟨p,a,rfl⟩,hi,hg⟩ := h
  refine ⟨⟨p,local_tuple a e,rfl⟩,hi,?_⟩
  have eg : cut (guard (center p)) y = cut (guard (center p)) x :=
    eq_cut fun _ hu => eq_on e.symm (ball_subset_ball (by norm_num : (3:ℝ) ≤ 47) hu)
  exact (congrArg Config.pts eg).trans hg

theorem local_frame (h : c ∈ ((realized d).active x).pts)
    (e : cut (ball c 47) x = cut (ball c 47) y) :
    attached (core x,c) = attached (core y,c) ∧
      (realized d).holder (x,c) = (realized d).holder (y,c) := by
  obtain ⟨w,hw⟩ := (realized d).in_active.mp h
  have hy := local_site hw e
  refine ⟨?_,((realized d).holder_eq hw).trans ((realized d).holder_eq hy).symm⟩
  obtain ⟨p,a,rfl⟩ := hw.1
  apply Subtype.ext
  exact (attached_eq (x := core x) a).trans (attached_eq (local_tuple a e)).symm

theorem local_active {R : ℝ}
    (e : cut (ball o (R+47)) x = cut (ball o (R+47)) y) :
    cut (ball o R) ((realized d).active x) = cut (ball o R) ((realized d).active y) := by
  apply eq_cut
  intro c hc
  have a : cut (ball c 47) x = cut (ball c 47) y := by
    apply eq_cut
    intro z hz
    exact eq_on e (mem_ball.mpr (by linarith [dist_triangle z c o,mem_ball.mp hc,mem_ball.mp hz]))
  rw [(realized d).in_active,(realized d).in_active]
  exact ⟨fun ⟨z,h⟩ => ⟨z,local_site h a⟩,fun ⟨z,h⟩ => ⟨z,local_site h a.symm⟩⟩

end UniversalPoisson.Clusters
