module

public import NearEuclidean

@[expose] public section

/-!
# Local and global determination of isometries by finite nets
-/

open Metric Set Function
noncomputable section
namespace Homogeneous

variable {M V : Type*} [MetricSpace M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} (models : ∀ o : M, Nonempty (ModelAt V o r)) (hr : 0 < r)

include models hr in
/-- Small displacements on a ball, uniformly over a collection closed
under squaring, imply pointwise identity on a slightly smaller ball. -/
lemma still {G : Set (M ≃ᵢ M)} (sq : ∀ g ∈ G, g.trans g ∈ G)
    {a : M} (h : ∀ g ∈ G, ∀ x, dist x a ≤ 3*r/4 → dist (g x) x ≤ r/1000) :
    ∀ g ∈ G, ∀ x, dist x a ≤ 5*r/8 → g x = x := by
  intro g hg x hx
  by_contra ne
  have hd : 0 < dist (g x) x := dist_pos.mpr ne
  have gen : ∀ n : ℕ, ∃ f ∈ G, ∃ y,
      dist y a ≤ 3*r/4 ∧ dist y a ≤ 5*r/8 + 80 * dist (f y) y ∧
      (3/2:ℝ)^n * dist (g x) x ≤ dist (f y) y := by
    intro n
    induction n with
    | zero => exact ⟨g,hg,x,by linarith,by linarith, by simp⟩
    | succ n ih =>
      obtain ⟨f,hf,y,hy,hy',hfy⟩ := ih
      have le := h f hf y hy
      have dp : 0 < dist (f y) y := lt_of_lt_of_le (by positivity) hfy
      obtain ⟨P⟩ := models y
      rw [pow_succ]
      rcases P.amplify f dp rfl (by linarith) with b | ⟨z,hz,b⟩
      · exact ⟨f.trans f,sq f hf,y,hy,by rw [IsometryEquiv.trans_apply]; linarith,
          by rw [IsometryEquiv.trans_apply]; linarith⟩
      · exact ⟨f,hf,z,by linarith [dist_triangle z y a],
          by linarith [dist_triangle z y a], by linarith⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r/1000 / dist (g x) x)
    (by norm_num : (1:ℝ) < 3/2)
  obtain ⟨f,hf,y,hy,_,le⟩ := gen n
  exact (not_le.mpr ((div_lt_iff₀ hd).mp hn)) (le.trans (h f hf y hy))

include models hr in
lemma still_everywhere (geo : Geodesic M)
    {G : Set (M ≃ᵢ M)} (sq : ∀ g ∈ G, g.trans g ∈ G)
    {a : M} (h : ∀ g ∈ G, ∀ x, dist x a ≤ 3*r/4 → dist (g x) x ≤ r/1000) :
    ∀ g ∈ G, ∀ x, g x = x := by
  let fixed : M → Prop := fun b => ∀ g ∈ G, ∀ x, dist x b ≤ r/2 → g x = x
  have ini : fixed a := fun g hg x hx => still models hr sq h g hg x (by linarith)
  have near : ∀ b, fixed b → ∀ c, dist b c ≤ r/8 → fixed c := by
    intro b hb c hc g hg x hx
    obtain ⟨P⟩ := models b
    apply still models hr sq (a:=b) (fun f hf => P.midpoint f hr (hb f hf)) g hg x
    linarith [dist_triangle_right x b c]
  have spread : ∀ (n : ℕ) (b : M), dist a b ≤ n*(r/8) → fixed b := by
    intro n
    induction n with
    | zero =>
      intro b hb
      simp only [Nat.cast_zero,zero_mul] at hb
      have := dist_eq_zero.mp (le_antisymm hb dist_nonneg)
      exact this ▸ ini
    | succ n ih =>
      intro b hb
      rw [Nat.cast_succ] at hb
      by_cases hb' : dist a b ≤ n*(r/8)
      · exact ih b hb'
      obtain ⟨c,hc,hc'⟩ := geo a b _ (by positivity) (le_of_not_ge hb')
      exact near c (ih c hc.le) b (by linarith)
  intro g hg x
  obtain ⟨n,hn⟩ := exists_nat_gt (dist a x / (r/8))
  exact spread n x ((div_lt_iff₀ (by positivity : 0 < r/8)).mp hn).le g hg x
    (by rw [dist_self]; positivity)

/-- An open family on which the pointwise stabilizer is trivial. -/
def RigidOpen (M : Type*) [MetricSpace M] : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ ∃ U : Set (Fin n → M), IsOpen U ∧ U.Nonempty ∧
    ∀ x ∈ U, ∀ g : M ≃ᵢ M, (∀ i, g (x i) = x i) → ∀ z, g z = z

include models hr in
theorem rigidOpen [ProperSpace M] (a : M) (geo : Geodesic M) : RigidOpen M := by
  classical
  obtain ⟨T,_,fin,cov⟩ := (isCompact_closedBall a (3*r/4)).finite_cover_balls
    (show 0 < r/4000 by positivity)
  let := fin.fintype
  let n := Fintype.card T + 3
  let e : T → Fin n :=
    fun t => Fin.castLE (show Fintype.card T ≤ n by unfold n; omega) (Fintype.equivFin T t)
  have he : Injective e := (Fin.castLE_injective _).comp (Fintype.equivFin T).injective
  let U : Set (Fin n → M) := ⋂ t : T, (fun x => x (e t)) ⁻¹' ball t.val (r/4000)
  refine ⟨n,by unfold n; omega,U,
    isOpen_iInter_of_finite (fun t => isOpen_ball.preimage (continuous_apply (e t))),?_,?_⟩
  · refine ⟨extend e Subtype.val (fun _ => a),mem_iInter.mpr (fun t => ?_)⟩
    simp only [mem_preimage,he.extend_apply]
    exact mem_ball_self (by positivity)
  intro x hx g hg
  let G : Set (M ≃ᵢ M) := {f | ∀ i, f (x i) = x i}
  have sq : ∀ f ∈ G, f.trans f ∈ G := by
    intro f hf i
    rw [IsometryEquiv.trans_apply,hf i,hf i]
  refine still_everywhere models hr geo sq (a:=a) ?_ g hg
  intro f hf z hz
  obtain ⟨t,ht,d⟩ := mem_iUnion₂.mp (cov (mem_closedBall.mpr hz))
  let i := e ⟨t,ht⟩
  have d' : dist (x i) t < r/4000 := mem_ball.mp (mem_iInter.mp hx ⟨t,ht⟩)
  have dz : dist z t < r/4000 := mem_ball.mp d
  have df := f.dist_eq z (x i)
  rw [hf i] at df
  linarith [dist_triangle_right (f z) z (x i), dist_triangle_right z (x i) t]

end Homogeneous
