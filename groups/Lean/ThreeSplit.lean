module

public import ThreePoisson
public import Subtuples

@[expose] public section

/-!
# Three colors in one finite block

For large scale factors, two outputs carry independent uniform marks
within their respective marginals. The third is unmarked. The partition
and equivariance identities hold on every finite input.
-/

open MeasureTheory Set Function Filter IIDCloud FinitePoissonSplitting
open UniversalPoisson.Codes EquivariantThinning.Cube
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Three

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {G : Set (S ≃ᵐ S)} {a b c : ℝ} {m n : ℕ} {T : Plan a b c m}

structure Split (ν : Measure S) (G : Set (S ≃ᵐ S)) (a b c : ℝ)
    (F : Cloud S → Output S) : Prop where
  meas : Measurable F
  partition : ∀ X, Partition X (F X)
  equiv : ∀ g ∈ G, ∀ X, F (X.move g) = transport g (F X)
  first : (process ν (a+(b+c))).map (fun X => (F X).1) = process ν a
  second : (process ν (a+(b+c))).map (fun X => (F X).2.1) = process (ν.prod unitLaw) b
  third : (process ν (a+(b+c))).map (fun X => (F X).2.2) = process (ν.prod unitLaw) c

omit [MeasurableSpace S] in
lemma partition_empty {Y : Output S} (p : Partition ∅ Y) : Y = (∅,∅,∅) := by
  have e (z : S) : z ∉ Y.1.pts ∧ z ∉ (Marked.erase Y.2.1).pts ∧
      z ∉ (Marked.erase Y.2.2).pts := by
    simpa only [pts_empty,Finset.notMem_empty,false_iff,not_or] using (p.2.2 z).1
  have a : Y.1 = ∅ := Cloud.ext (Finset.ext fun z => iff_of_false (e z).1 (Finset.notMem_empty _))
  have b : Marked.erase Y.2.1 = ∅ :=
    Cloud.ext (Finset.ext fun z => iff_of_false (e z).2.1 (Finset.notMem_empty _))
  have c : Marked.erase Y.2.2 = ∅ :=
    Cloud.ext (Finset.ext fun z => iff_of_false (e z).2.2 (Finset.notMem_empty _))
  exact Prod.ext a (Prod.ext (Marked.erase_eq_empty.mp b) (Marked.erase_eq_empty.mp c))

variable [StandardBorelSpace S]
  (L : ∀ n, Layer ν G T n)

def assemble (X : Cloud S) : Output S := (L X.card).rule (enum (⟨X,rfl⟩ : Class S X.card))

lemma class_rule (X : Class S n) : assemble L X = (L n).rule (enum X) := by
  rcases X with ⟨X,rfl⟩
  rfl

lemma assembled_part (X : Cloud S) : Partition X (assemble L X) := by
  have e := (L X.card).partition (enum (⟨X,rfl⟩ : Class S X.card))
  rwa [enum_sample] at e

lemma assembled_sample (x : Tuple S n) :
    assemble L (sample x) = (L n).rule x := by
  by_cases hx : Injective x
  · let X : Class S n := ⟨sample x,card_sample hx⟩
    obtain ⟨π,he⟩ := perm_of_sample_eq hx (enum_inj X) (enum_sample X).symm
    exact (class_rule L X).trans ((congrArg (L n).rule he).trans ((L n).labels π x))
  have e := (L n).partition x
  have k : sample x = ∅ := by simp [sample,hx]
  rw [k] at e ⊢
  exact (partition_empty (assembled_part L ∅)).trans (partition_empty e).symm

variable [IsProbabilityMeasure ν]

theorem split_of_layers (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Split ν G a b c (assemble L) := by
  have ms : Measurable (assemble L) := measurable_iff.mpr fun n => by
    rw [show assemble L ∘ sample (n := n) = (L n).rule from funext (assembled_sample L)]
    exact (L n).meas
  have hs := add_pos ha (add_pos hb hc)
  refine ⟨ms,assembled_part L,?_,?_,?_,?_⟩
  · intro g hg X
    have e (n) (x : Tuple S n) :
        assemble L ((sample x).move g) = transport g (assemble L (sample x)) := by
      rw [← move_sample,assembled_sample,assembled_sample]
      exact (L n).equiv _ hg x
    have h := e _ (enum (⟨X,rfl⟩ : Class S X.card))
    rwa [enum_sample] at h
  · apply mapping hs ha rfl T.margins.A ms.fst
    intro n
    have eq : (fun X => (assemble L X).1) ∘ sample (n := n) = Prod.fst ∘ (L n).rule :=
      funext fun x => congrArg Prod.fst (assembled_sample L x)
    rw [eq]
    exact (L n).left
  · apply mapping hs hb (by ring) T.margins.B ms.snd.fst
    intro n
    have eq : (fun X => (assemble L X).2.1) ∘ sample (n := n) =
        fun x => ((L n).rule x).2.1 :=
      funext fun x => congrArg (fun y : Output S => y.2.1) (assembled_sample L x)
    rw [eq]
    exact (L n).middle
  apply mapping hs hc (by ring) T.margins.C ms.snd.snd
  intro n
  have eq : (fun X => (assemble L X).2.2) ∘ sample (n := n) =
      fun x => ((L n).rule x).2.2 :=
    funext fun x => congrArg (fun y : Output S => y.2.2) (assembled_sample L x)
  rw [eq]
  exact (L n).right

variable [NullSingletonClass ν]

theorem split_of_plan (T : Plan a b c m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
    (codes : ∀ n, m < n → Nonempty (OrderCode ν G n)) :
    ∃ F, Split ν G a b c F := by
  have l (n) : Nonempty (Layer ν G T n) := by
    rcases le_or_gt n m with h|h
    · exact small_layer T h
    exact large_layer T hG (add_pos ha (add_pos hb hc)) h (codes n h).some
  exact ⟨_,split_of_layers (fun n => (l n).some) ha hb hc⟩

theorem marked_split (hG : ∀ g ∈ G, MeasurePreserving g ν ν) {z : Tuple S m → ℝ}
    (mz : Measurable z) (sz : Invariant G z) (hd : DiffuseCode (fun _ : Fin m => ν) z)
    (hm : 2 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, ∃ F, Split ν G (t*a) (t*b) (t*c) F := by
  filter_upwards [eventually_gt_atTop (0:ℝ), plan_eventually ha hb hc hm] with t ht plan
  exact split_of_plan plan.some (mul_pos ht ha) (mul_pos ht hb) (mul_pos ht hc)
    hG (fun _ hn => ⟨Subtuples.extend (by omega) hn mz sz hd⟩)

end Three
end PoissonGroups
