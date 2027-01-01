module

public import Decoder

@[expose] public section

/-!
# Divergence of ancestral volumes

Each host is one of a locally finite set, hosts do not survive
indefinitely, and the host's unit ball is in its region. Along a
nested chain one can find disjoint fresh balls after any stage.
The subsequence used to read the clock is chosen measurably.
-/
open MeasureTheory Set Filter Function Bornology Metric
open scoped ENNReal NNReal Topology
noncomputable section
namespace UniversalPoisson.Tree

variable {E : Type*} [MetricSpace E] {x : Config E} {host : ℕ → E}

theorem escape (inh : ∀ n, host n ∈ x.pts)
    (dies : ∀ z ∈ x.pts, ∀ᶠ n in atTop, host n ≠ z)
    {A : Set E} (ba : IsBounded A) :
    ∀ᶠ n in atTop, Disjoint A (ball (host n) 1) := by
  have f := x.locallyFinite (thickening 1 A) ba.thickening
  have h : ∀ᶠ n in atTop, ∀ z ∈ x.pts ∩ thickening 1 A, host n ≠ z :=
    f.eventually_all.mpr fun z hz => dies z hz.1
  filter_upwards [h] with n hn
  apply disjoint_left.mpr
  intro z hz hb
  have hd : dist (host n) z < 1 := by rw [dist_comm]; exact mem_ball.mp hb
  exact hn (host n) ⟨inh n,mem_thickening_iff.mpr ⟨z,hz,hd⟩⟩ rfl

variable [MeasurableSpace E] [OpensMeasurableSpace E] {η : Measure E}
    {A : ℕ → Set E} {v : ℝ}

theorem growth (fin : ∀ C : Set E, IsBounded C → η C ≠ ∞)
    (inh : ∀ n, host n ∈ x.pts) (dies : ∀ z ∈ x.pts, ∀ᶠ n in atTop, host n ≠ z)
    (ba : ∀ n, IsBounded (A n)) (nest : Monotone A)
    (inside : ∀ n, ball (host n) 1 ⊆ A n)
    (hv : 0 < v) (lower : ∀ n, v ≤ η.real (ball (host n) 1)) :
    Tendsto (fun n => η.real (A n)) atTop atTop := by
  have steps (m : ℕ) : ∃ k, (m : ℝ) * v ≤ η.real (A k) := by
    induction m with
    | zero => exact ⟨0,by simp⟩
    | succ m ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl,hd⟩ := ((eventually_ge_atTop k).and (escape inh dies (ba k))).exists
      refine ⟨l,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      refine (add_le_add hk (lower l)).trans ?_
      rw [← measureReal_union hd measurableSet_ball (fin _ (ba k))
        (fin _ isBounded_ball)]
      exact measureReal_mono (union_subset (nest hl) (inside l)) (fin _ (ba l))
  apply Filter.tendsto_atTop.mpr
  intro b
  obtain ⟨m,hm⟩ := exists_nat_ge (b/v)
  obtain ⟨k,hk⟩ := steps m
  filter_upwards [eventually_ge_atTop k] with l hl
  exact ((div_le_iff₀ hv).mp hm).trans
    (hk.trans (measureReal_mono (nest hl) (fin _ (ba l))))

def firstLarge (a : ℕ → ℝ) (h : Tendsto a atTop atTop) (k : ℕ) : ℕ :=
  Nat.find ((Filter.tendsto_atTop.mp h ((2:ℝ)^k)).exists)

theorem firstLarge_spec {a : ℕ → ℝ} (h : Tendsto a atTop atTop) (k : ℕ) :
    (2:ℝ)^k ≤ a (firstLarge a h k) :=
  Nat.find_spec ((Filter.tendsto_atTop.mp h ((2:ℝ)^k)).exists)

theorem firstLarge_meas {T : Type*} [MeasurableSpace T] {a : T → ℕ → ℝ}
    (ma : Measurable a) (h : ∀ t, Tendsto (a t) atTop atTop) (k : ℕ) :
    Measurable (fun t => firstLarge (a t) (h t) k) :=
  measurable_find (p := fun t n => (2:ℝ)^k ≤ a t n)
    (fun t => (Filter.tendsto_atTop.mp (h t) _).exists)
    (fun n => measurableSet_le measurable_const ((measurable_pi_apply n).comp ma))

omit [OpensMeasurableSpace E] in
theorem recover_along_chain {ρ : Measure (Config (E × ℝ))}
    (P : Poisson (Rain.base η) 1 ρ) {B : Set E}
    (ma : ∀ n, MeasurableSet (A n)) (ba : ∀ n, IsBounded (A n))
    (h : Tendsto (fun n => η.real (A n)) atTop atTop)
    (mb : MeasurableSet B) (sub : ∀ n, B ⊆ A n) {r : ℝ} (hr : 0 < r) :
    let seq := A ∘ firstLarge (fun n => η.real (A n)) h
    ∀ᵐ x ∂ρ, Rain.decode r (fun k => η.real (seq k)) (Rain.record seq B x) =
      Rain.arrivals B r x :=
  Rain.record_recovers P (fun _ => ma _) (fun _ => ba _) (firstLarge_spec h)
    mb (fun _ => sub _) hr

end UniversalPoisson.Tree
