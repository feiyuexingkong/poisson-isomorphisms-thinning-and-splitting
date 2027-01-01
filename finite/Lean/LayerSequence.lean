module

public import LayerBalance

@[expose] public section

/-!
# Recursion up the count strata

At stratum n every nonconstant weight uses only corrections from smaller
strata. Endpoint decisions have constant weights and determine two new
corrections for subsequent strata. The recursion retains pointwise
partition and equivariance properties.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open FinitePoissonSplitting

noncomputable section
namespace PoissonGroups

variable {S : Type*} [MeasurableSpace S] {n m : ℕ} {ν : Measure S}
  {G : Set (S ≃ᵐ S)} {a b : ℝ}

def Entire (ν : Measure S) (P u : ℝ) (f : LabelRule S n) : Prop :=
  ∀ w ∈ Tests (Fin n) S,
    P * (∫ x, hit {y | f y = sample y} x * w x ∂iid ν n) = u * ∫ x, w x ∂iid ν n

lemma Decision.all_iff (D : Decision ν G n (Slot n)) (L : Side n) (d : LabelRule S n)
    {x : Tuple S n} (hx : x ∈ D.good) :
    D.respond L d x = sample x ↔ x ∈ D.event L.all := by
  constructor
  · obtain ⟨k,π,hk⟩ := hx.2
    rw [D.respond_on L d hx.1 hk]
    intro he
    have inj : Injective (perm π x ∘ L.port k) :=
      (hx.1.comp π.injective).comp (L.port k).injective
    have hsize := congrArg Cloud.card he
    rw [card_sample inj,card_sample hx.1] at hsize
    have heq : k = L.all := L.size.injective (Fin.ext (hsize.trans L.all_size.symm))
    exact ⟨π,heq ▸ hk⟩
  · rintro ⟨π,hπ⟩
    rw [D.respond_on L d hx.1 hπ,sample_full _ L.all_size,sample_perm]

lemma Follows.entire [MeasurableEq S] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {D : Decision ν G n (Slot n)} {A B : History ν G} {P Q : ℕ → ℝ} {t : Table}
    {L R : Side n} (h : Follows D A B P t L R) (M : Margin P Q t) (H : Partners L R)
    (d : LabelRule S n) : Entire ν (P n) (t n 0) (D.respond L d) := by
  intro w hw
  rw [← h.endpoint_law M H w hw]
  apply congrArg (_ * ·)
  apply integral_congr_ae
  filter_upwards [D.good_ae] with x hx
  have eq : x ∈ {y | D.respond L d y = sample y} ↔ x ∈ D.event L.all := D.all_iff L d hx
  by_cases he : x ∈ D.event L.all
  · rw [hit,hit,indicator_of_mem (eq.mpr he),indicator_of_mem he]
  · rw [hit,hit,indicator_of_notMem (mt eq.mp he),indicator_of_notMem he]

structure Layer (ν : Measure S) (G : Set (S ≃ᵐ S)) (n : ℕ) where
  f : LabelRule S n
  g : LabelRule S n
  fr : Row G f
  gr : Row G g
  part : ∀ x, Allocated (sample x) (f x) (g x)
  A : Correction ν G n
  B : Correction ν G n

abbrev Layers (ν : Measure S) (G : Set (S ≃ᵐ S)) := ∀ n, Layer ν G n

structure Coherent (T : BudgetPlan a b m) (X : Layers ν G) (n : ℕ) : Prop where
  left : Balance (fun i => (X i).A) (expTerm (a+b)) (fun i => Real.exp b * expTerm a i)
    T.t (X n).f
  right : Balance (fun i => (X i).B) (expTerm (a+b)) (fun j => Real.exp a * expTerm b j)
    (fun i j => T.t j i) (X n).g
  keep : n ≤ m → ∀ x, (X n).f x = sample x
  whole : m < n → Entire ν (expTerm (a+b) n) (T.t n 0) (X n).f

variable [MeasurableEq S] [IsProbabilityMeasure ν] [NullSingletonClass ν]
  (hG : ∀ g ∈ G, MeasurePreserving g ν ν)
  (codes : ∀ n, m < n → Nonempty (OrderCode ν G n))
  (hm : 1 ≤ m) (ha : 0 < a) (hb : 0 < b) (T : BudgetPlan a b m)

include hG codes hm ha hb in
lemma layer_step (n : ℕ) (Y : ∀ i, i < n → Layer ν G i) :
    ∃ u : Layer ν G n, ∀ X : Layers ν G, (∀ i (h : i < n), X i = Y i h) →
      X n = u → Coherent T X n := by
  classical
  have ma := T.left ha hb
  have mb := T.right ha hb
  by_cases hn : n ≤ m
  · let u : Layer ν G n := ⟨sample,fun _ => ∅, Row.keep,Row.erase,
      fun _ => Allocated.keep _,Correction.zero ν G n,Correction.zero ν G n⟩
    refine ⟨u,fun X _ hx => ⟨?_,?_,?_,?_⟩⟩
    · rw [hx]
      exact balance_keep ma (T.intact n hn) (by rw [hx])
    · rw [hx]
      exact balance_erase mb (T.intact n hn) (by rw [hx])
    · rw [hx]
      exact fun _ _ => rfl
    · exact fun h => (hn.not_gt h).elim
  have hlt : m < n := by omega
  have hn' : 1 < n := by omega
  have : NeZero n := ⟨by omega⟩
  let A : History ν G := fun i => if h : i < n then (Y i h).A else Correction.zero ν G i
  let B : History ν G := fun i => if h : i < n then (Y i h).B else Correction.zero ν G i
  obtain ⟨C⟩ := codes n hlt
  have H := initial_terminal n
  obtain ⟨D,h⟩ := create_decision C hG ma H A B
  let u : Layer ν G n :=
    ⟨D.respond (initial n) sample,D.respond (terminal n) (fun _ => ∅),
      D.respond_row _ _ Row.keep,D.respond_row _ _ Row.erase,D.respond_pair H,
      (h.endpoint ma H).correction ma hn',
      (h.flip.endpoint mb H.swap).correction mb hn'⟩
  refine ⟨u,fun X prev hx => ⟨?_,?_,fun h => (hn h).elim,?_⟩⟩
  · rw [hx]
    exact h.balance ma H hn' sample (fun i hi => by simp only [A,dite_eq_left hi,prev i hi])
      (by rw [hx])
  · rw [hx]
    exact h.flip.balance mb H.swap hn' (fun _ => ∅)
      (fun i hi => by simp only [B,dite_eq_left hi,prev i hi]) (by rw [hx])
  · rw [hx]
    exact fun _ => h.entire ma H sample

include hG codes hm ha hb in
theorem coherent_layers : ∃ X : Layers ν G, ∀ n, Coherent T X n := by
  choose step prop using layer_step hG codes hm ha hb T
  let X : Layers ν G := Nat.lt_wfRel.wf.fix step
  refine ⟨X,fun n => prop n (fun i _ => X i) X (fun _ _ => rfl) ?_⟩
  exact WellFounded.fix_eq Nat.lt_wfRel.wf step n

end PoissonGroups
