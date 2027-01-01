module

public import PalmCloud
public import PalmCompletion

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm

/-- Every simple locally finite subset, including empty sets and finite
completions. No labeling or distinguished endpoint occurs in this type. -/
@[ext] structure Config where
  pts : Set ℝ
  finite : ∀ n : ℕ, (pts ∩ Icc (-(n : ℝ)) n).Finite

namespace Config
open Packet

instance : Nonempty Config := ⟨⟨∅,fun n => by simp⟩⟩
instance : Nonempty (Cloud ℝ) := ⟨∅⟩

def ringNo (t : ℝ) := ⌈|t|⌉₊

lemma ringNo_meas : Measurable ringNo := continuous_abs.measurable.nat_ceil

lemma ringNo_le (t : ℝ) (n : ℕ) : ringNo t ≤ n ↔ t ∈ Icc (-(n:ℝ)) n :=
  Nat.ceil_le.trans abs_le

def shell (k : ℕ) (x : Config) : Cloud ℝ :=
  ⟨(x.finite k).toFinset.filter (fun t => ringNo t = k)⟩

lemma mem_shell {t : ℝ} {k : ℕ} {x : Config} :
    t ∈ (shell k x).pts ↔ t ∈ x.pts ∧ ringNo t = k := by
  simp only [shell,Finset.mem_filter,Set.Finite.mem_toFinset,mem_inter_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(ringNo_le t k).mp h.2.le⟩,h.2⟩⟩

instance : MeasurableSpace Config :=
  MeasurableSpace.comap (fun x : Config => fun k => shell k x) inferInstance

lemma meas_iff {X : Type*} [MeasurableSpace X] {f : X → Config} :
    Measurable f ↔ ∀ k, Measurable (fun x => shell k (f x)) := by
  rw [measurable_comap_iff]
  exact ⟨fun h k => (measurable_pi_apply k).comp h,fun h => Measurable.of_eval h⟩

lemma shell_meas (k : ℕ) : Measurable (shell k) := meas_iff.mp measurable_id k

/-- Retain only those entries of each finite packet that belong to its own
annulus. This works for all vectors of packets, with no consistency test. -/
def assemble (u : ℕ → Cloud ℝ) : Config where
  pts := {t | t ∈ (u (ringNo t)).pts}
  finite n := by
    apply (Set.Finite.biUnion (finite_Iic n) (fun k _ => (u k).pts.finite_toSet)).subset
    intro t ht
    exact mem_iUnion₂.mpr ⟨ringNo t,(ringNo_le _ _).mpr ht.2,ht.1⟩

lemma shell_assemble (u : ℕ → Cloud ℝ) (k : ℕ) :
    (shell k (assemble u)).pts = (u k).pts.filter (fun t => ringNo t = k) := by
  ext t
  rw [mem_shell,Finset.mem_filter]
  change (t ∈ (u (ringNo t)).pts ∧ _) ↔ _
  by_cases h : ringNo t = k <;> simp [h]

lemma assemble_meas : Measurable assemble := by
  classical
  apply meas_iff.mpr
  intro k
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  rintro ⟨B,mB⟩
  change Measurable (fun u => count B (shell k (assemble u)))
  have e : (fun u => count B (shell k (assemble u))) =
      fun u : ℕ → Cloud ℝ => count ({t | ringNo t = k} ∩ B) (u k) := by
    funext u
    simp only [count,shell_assemble,Finset.filter_filter,mem_inter_iff,mem_ofPred_eq]
  rw [e]
  exact (measurable_count ((measurableSet_eq_fun ringNo_meas measurable_const).inter mB)).comp
    (measurable_pi_apply k)

lemma recover (x : Config) : assemble (fun k => shell k x) = x := by
  apply Config.ext
  ext t
  change t ∈ (shell (ringNo t) x).pts ↔ _
  simp [mem_shell]

instance : StandardBorelSpace Config :=
  RenewalSymmetry.Segment.retract_standard (Measurable.of_eval shell_meas) assemble_meas recover

def move (s : ℝ) (x : Config) : Config where
  pts := {t | t + s ∈ x.pts}
  finite n := by
    apply ((x.finite ⌈n + |s|⌉₊).image (fun u => u - s)).subset
    rintro t ⟨ht,hl,hr⟩
    refine ⟨t + s, ⟨ht, ?_, ?_⟩,add_sub_cancel_right _ _⟩
    · linarith [Nat.le_ceil ((n : ℝ) + |s|),neg_le_abs s]
    · linarith [Nat.le_ceil ((n : ℝ) + |s|),le_abs_self s]

def mirror (x : Config) : Config where
  pts := {t | -t ∈ x.pts}
  finite n := by
    apply ((x.finite n).image Neg.neg).subset
    rintro t ⟨ht,hl,hr⟩
    exact ⟨-t, ⟨ht,by linarith,by linarith⟩,neg_neg t⟩

def same (n : ℕ) (x y : Config) : Prop :=
  ∀ t ∈ Icc (-(n : ℝ)) n, t ∈ x.pts ↔ t ∈ y.pts

def view : View Config := ⟨same,move,mirror⟩

lemma same_shell (n : ℕ) (x y : Config) :
    same n x y ↔ ∀ k ≤ n, shell k x = shell k y := by
  constructor
  · intro h k hk
    apply Cloud.ext
    ext t
    rw [mem_shell,mem_shell]
    by_cases e : ringNo t = k
    · exact and_congr_left fun _ => h t ((ringNo_le _ _).mp (e.le.trans hk))
    · simp [e]
  · intro h t ht
    have eq := congrArg (fun a : Cloud ℝ => t ∈ a.pts) (h _ ((ringNo_le _ _).mpr ht))
    simpa only [mem_shell,and_true] using (iff_of_eq eq)

def observeWindow (n : ℕ) (x : Config) : ℕ → Cloud ℝ :=
  fun k => if k ≤ n then shell k x else ∅

lemma observeWindow_meas (n : ℕ) : Measurable (observeWindow n) := by
  apply Measurable.of_eval
  intro k
  by_cases h : k ≤ n
  · simpa only [observeWindow,h,↓reduceIte] using shell_meas k
  · simp [observeWindow,h]

lemma same_iff_read (n : ℕ) (x y : Config) :
    view.agree n x y ↔ observeWindow n x = observeWindow n y := by
  rw [show view.agree = same from rfl,same_shell]
  constructor
  · intro h
    funext k
    by_cases hk : k ≤ n
    · simp [observeWindow,hk,h k hk]
    · simp [observeWindow,hk]
  · intro h k hk
    simpa [observeWindow,hk] using congrFun h k

lemma down (n : ℕ) (x y : Config) (h : view.agree n x y) (j : ℕ) (hj : j ≤ n) :
    view.agree j x y :=
  (same_shell j x y).mpr fun k hk => (same_shell n x y).mp h k (hk.trans hj)

def shells : Completion.Shells view (Cloud ℝ) where
  piece := shell
  assemble := assemble
  piece_meas := shell_meas
  assemble_meas := assemble_meas
  recover := recover
  agree n u v h t ht := by
    change t ∈ (u (ringNo t)).pts ↔ t ∈ (v (ringNo t)).pts
    rw [h _ ((ringNo_le _ _).mpr ht)]

end Config
end RenewalSymmetry.Palm
