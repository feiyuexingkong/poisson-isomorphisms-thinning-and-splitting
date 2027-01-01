module

public import BranchHull
public import StableThinning

@[expose] public section

/-!
# Finite choice turns eventual agreement on separating tests into eventual equality
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical ENNReal Topology symmDiff
noncomputable section
namespace EquivariantThinning.Retention

open MeasurableSpace

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  {G : Set (S ≃ᵐ S)} {T : ℕ → Cloud S → Cloud S} {C : Cloud S} {n : ℕ}

def query (f : Cloud S → Cloud S) (j : ℕ) :=
  f ⁻¹' natGeneratingSequence (Cloud S) j

lemma separated {X Y : Cloud S} (h : ∀ j,
    X ∈ natGeneratingSequence (Cloud S) j ↔ Y ∈ natGeneratingSequence (Cloud S) j) :
    X = Y := by
  apply injective_mapNatBool
  ext j
  simp only [mapNatBool,h]

lemma finite_decisions (t : ∀ n, Thinning G (T n))
    (h : ∀ j, ∀ᶠ n in atTop, C ∈ query (T n) j ↔ C ∈ query (T (n+1)) j) :
    ∀ᶠ n in atTop, settle T C = T n C := by
  let K := (fun s : Finset S => (⟨s⟩ : Cloud S)) '' (C.pts.powerset : Set (Finset S))
  have fin : K.Finite := (Finset.finite_toSet _).image _
  have e (n) : T n C ∈ K :=
    ⟨(T n C).pts,Finset.mem_powerset.mpr ((t n).sub C),rfl⟩
  have q : ∀ᶠ n in atTop, ∀ X ∈ K, ∀ Y ∈ K, T n C = X → T (n+1) C = Y → X = Y := by
    refine (eventually_all_finite fin).mpr fun X _ => (eventually_all_finite fin).mpr fun Y _ => ?_
    by_cases d : X = Y
    · exact Eventually.of_forall fun _ _ _ => d
    have r : ∃ j, ¬ (X ∈ natGeneratingSequence (Cloud S) j ↔
        Y ∈ natGeneratingSequence (Cloud S) j) :=
      not_forall.mp (fun v => d (separated v))
    obtain ⟨j,jh⟩ := r
    filter_upwards [h j] with n hn hx hy
    simp only [query,mem_preimage,hx,hy] at hn
    exact (jh hn).elim
  exact fixed_of_adjacent (q.mono fun n p => p _ (e n) _ (e (n+1)) rfl rfl)

def radius (n : ℕ) := (1/2:ℝ)^n

lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
lemma radius_zero : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable {μ : Measure (Cloud S)}

lemma stable_ae (t : ∀ n, Thinning G (T n))
    (h : ∀ n j, j ≤ n → μ (query (T n) j ∆ query (T (n+1)) j) ≤
      ENNReal.ofReal (2 * radius (n+1))) :
    ∀ᵐ C ∂μ, ∀ᶠ n in atTop, settle T C = T n C := by
  have p : ∀ᵐ C ∂μ, ∀ j, ∀ᶠ n in atTop, C ∈ query (T n) j ↔ C ∈ query (T (n+1)) j := by
    refine ae_all_iff.mpr fun j => ?_
    let B := fun n => query (T (n+j)) j ∆ query (T (n+j+1)) j
    have a : Summable radius := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have v : Summable (fun n => 2 * radius (n+j+1)) := by
      simp only [Nat.add_assoc]
      exact ((summable_nat_add_iff (j+1)).mpr a).mul_left _
    have b : ∑' n, μ (B n) ≠ ∞ :=
      ((tsum_le_tsum (fun n => h _ _ (Nat.le_add_left j n))).trans_lt
        v.tsum_ofReal_lt_top).ne
    filter_upwards [ae_eventually_notMem b] with C p
    obtain ⟨N,q⟩ := eventually_atTop.mp p
    filter_upwards [eventually_ge_atTop (N+j)] with n hn
    have z := q (n-j) (by omega)
    simp only [B,Nat.sub_add_cancel (by omega : j ≤ n),Set.mem_symmDiff] at z
    exact ⟨fun e => Classical.byContradiction fun y => z (Or.inl ⟨e,y⟩),
      fun e => Classical.byContradiction fun y => z (Or.inr ⟨e,y⟩)⟩
  exact p.mono fun _ q => finite_decisions t q

end EquivariantThinning.Retention
