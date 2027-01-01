module

public import CloudStandard
public import CountableCounts
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# Exhaustion by finite clouds

The space of locally finite simple configurations, with the avoidance
sigma-field, is a measurable retract of sequences of finite clouds.
It is therefore standard Borel. The inverse discards spurious points
outside each shell and works even on inconsistent sequences.
-/

open Set Metric Bornology TopologicalSpace MeasureTheory Function
noncomputable section
namespace UniversalPoisson.Config

variable {E : Type*} [MetricSpace E] {A : Set E}

def cloud (A : Set E) (ba : IsBounded A) (x : Config E) : IIDCloud.Cloud E :=
  ⟨(x.locallyFinite A ba).toFinset⟩

@[simp] theorem mem_cloud (ba : IsBounded A) (x : Config E) (z : E) :
    z ∈ (cloud A ba x).pts ↔ z ∈ x.pts ∧ z ∈ A := by
  simp [cloud]

theorem count_cloud (ba : IsBounded A) (B : Set E) (x : Config E) :
    IIDCloud.count B (cloud A ba x) = count (A ∩ B) x := by
  classical
  have eq : (↑((cloud A ba x).pts.filter (· ∈ B)) : Set E) = x.pts ∩ (A ∩ B) := by
    ext z
    simp only [Finset.mem_coe,Finset.mem_filter,mem_cloud,mem_inter_iff,and_assoc]
  unfold count
  rw [← eq,ncard_coe_finset]
  rfl

theorem card_cloud (ba : IsBounded A) (x : Config E) :
    (cloud A ba x).card = count A x := by
  exact (ncard_eq_toFinset_card _ (x.locallyFinite A ba)).symm

def ofCloud (a : IIDCloud.Cloud E) : Config E :=
  ⟨a.pts, fun _ _ => a.pts.finite_toSet.subset inter_subset_left⟩

theorem ofCloud_cloud (ba : IsBounded A) (x : Config E) :
    ofCloud (cloud A ba x) = cut A x := by
  ext z
  exact mem_cloud ba x z

theorem ofCloud_count (a : IIDCloud.Cloud E) (A : Set E) :
    count A (ofCloud a) = IIDCloud.count A a := by
  classical
  unfold count ofCloud IIDCloud.count
  rw [← ncard_coe_finset (a.pts.filter (· ∈ A))]
  congr 1
  ext z
  simp

def shell (o : E) (n : ℕ) : Set E := {z | ⌈dist z o⌉₊ = n}

theorem shell_bound (o : E) (n : ℕ) : IsBounded (shell o n) := by
  apply (isBounded_closedBall (x := o) (r := n)).subset
  intro z hz
  apply mem_closedBall.mpr
  rw [← show ⌈dist z o⌉₊ = n from hz]
  exact Nat.le_ceil _

def assemble (o : E) (f : ℕ → IIDCloud.Cloud E) : Config E where
  pts := {z | z ∈ (f ⌈dist z o⌉₊).pts}
  locallyFinite B hb := by
    obtain ⟨n,hn⟩ := sub_ball o hb
    apply ((finite_Iic n).biUnion (t := fun i => (↑(f i).pts : Set E)) (fun i _ => (f i).pts.finite_toSet)).subset
    rintro z ⟨hz,hb⟩
    exact mem_iUnion₂.mpr ⟨⌈dist z o⌉₊,Nat.ceil_le.mpr (mem_closedBall.mp (hn hb)),hz⟩

def separate (o : E) (x : Config E) (n : ℕ) : IIDCloud.Cloud E :=
  cloud (shell o n) (shell_bound o n) x

theorem assemble_separate (o : E) : LeftInverse (assemble o) (separate o) := by
  intro x
  ext z
  change z ∈ (separate o x ⌈dist z o⌉₊).pts ↔ _
  simp [separate,shell]

variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

theorem measurable_cloud (ha : MeasurableSet A) (ba : IsBounded A) :
    Measurable (cloud A ba) := by
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  rintro ⟨B,hb⟩
  change Measurable (fun x => IIDCloud.count B (cloud A ba x))
  simp only [count_cloud]
  exact measurable_count (ha.inter hb) (ba.subset inter_subset_left)

theorem measurable_shell (o : E) (n : ℕ) : MeasurableSet (shell o n) :=
  measurableSet_eq_fun ((measurable_id.dist (measurable_const (a := o))).nat_ceil)
    measurable_const

theorem measurable_separate (o : E) : Measurable (separate o) :=
  Measurable.of_eval fun n => measurable_cloud (measurable_shell o n) (shell_bound o n)

omit [OpensMeasurableSpace E] [SecondCountableTopology E] in
theorem measurable_ofCloud : Measurable (ofCloud (E := E)) := by
  apply measurable_generateFrom (s := generators E)
  rintro _ ⟨A,ha,ba,rfl⟩
  have eq : ofCloud ⁻¹' miss A = IIDCloud.count A ⁻¹' {0} := by
    ext a
    rw [mem_preimage,in_miss_iff _ ba,ofCloud_count]
    rfl
  rw [eq]
  exact (IIDCloud.measurable_count ha) (measurableSet_singleton _)

theorem measurable_assemble (o : E) : Measurable (assemble o) := by
  apply measurable_generateFrom (s := generators E)
  rintro _ ⟨A,ha,ba,rfl⟩
  have eq : assemble o ⁻¹' miss A =
      ⋂ n, (fun f : ℕ → IIDCloud.Cloud E => ofCloud (f n)) ⁻¹' miss (A ∩ shell o n) := by
    ext f
    simp only [mem_preimage,mem_iInter,in_miss,eq_empty_iff_forall_notMem,mem_inter_iff,
      assemble,ofCloud,mem_ofPred_eq,shell,Finset.mem_coe]
    constructor
    · rintro h n z ⟨hz,hza,rfl⟩
      exact h z ⟨hz,hza⟩
    · exact fun h z hz => h _ z ⟨hz.1,hz.2,rfl⟩
  rw [eq]
  exact MeasurableSet.iInter fun n =>
    (measurable_miss (ha.inter (measurable_shell o n)) (ba.subset inter_subset_left)).preimage
      (measurable_ofCloud.comp (measurable_pi_apply n))

instance [StandardBorelSpace E] [Nonempty E] : StandardBorelSpace (Config E) :=
  let o := Classical.ofNonempty (α := E)
  IIDCloud.standardBorel_retract (measurable_separate o) (measurable_assemble o)
    (assemble_separate o)

end UniversalPoisson.Config
