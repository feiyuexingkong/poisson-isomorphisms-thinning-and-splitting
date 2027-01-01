module

public import WholeProjection
public import PaymentLedger

@[expose] public section

/-!
# Converting any funded count allocation into a single equivariant rule
-/
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
namespace Family
open Cube EquivariantThinning.Ordering IIDCloud

variable {I S : Type*} [Fintype I] [MeasurableSpace S]
variable (F : Family I S)

open Large CircleRows Counts TV
variable [StandardBorelSpace S] {a b : ℝ} {P U : (I → ℕ) → Prop}
  {f : (I → ℕ) → (I → ℕ) → ℝ} {B : Set (Cloud S)}

lemma restricted_rows (w : F.EqualWeights) (hb : 0 ≤ b) (m : MeasurableSet B)
    (P : (I → ℕ) → Prop) :
    HasSum (fun y => (if P y then CircleRows.weight b y else 0) *
        (F.conditional y).real (F.merge ⁻¹' B))
      ((process F.law (pois b)).real {C ∈ B | P (counts (F.parts C))}) := by
  let A := {X : I → Cloud S | F.merge X ∈ B ∧ P (counts X)}
  have h : MeasurableSet A := (m.preimage F.merge_meas).inter
    (counts_meas (Set.to_countable {z | P z}).measurableSet)
  have q : F.parts ⁻¹' A = {C ∈ B | P (counts (F.parts C))} := by
    ext C
    simp [A,F.merge_parts]
  have g := F.product_sum hb h
  rw [← F.independent_parts hb,measureReal_def,Measure.map_apply F.parts_meas h,q,
    ← measureReal_def,weight_eq w] at g
  refine g.congr_fun fun y => ?_
  by_cases p : P y
  · have e : A =ᵐ[F.conditional y] F.merge ⁻¹' B := by
      filter_upwards [F.conditional_counts y] with X e
      simp [A,e,p]
    rw [measureReal_congr e,ite_eq_left p]
  have e : A =ᵐ[F.conditional y] ∅ := by
    filter_upwards [F.conditional_counts y] with X e
    simp [A,e,p]
  rw [measureReal_congr e,measureReal_empty,mul_zero,ite_eq_right p,zero_mul]

lemma ledger_rule (o : F.LocalOrders) (hm : 2 ≤ Fintype.card I) (ha : 0 < a)
    (l : Ledger a b P U f) (z : I → ℕ) :
    ∃ K, F.VectorRule K ∧ (¬U z → K = fun _ => ∅) ∧ ∀ B, MeasurableSet B → ∅ ∉ B →
      HasSum (fun y => f y z * (F.conditional y).real (F.merge ⁻¹' B))
        (CircleRows.weight a z * (F.conditional z).real (K ⁻¹' B)) := by
  by_cases q : ∃ y, f y z ≠ 0
  · obtain ⟨y,h⟩ := q
    obtain ⟨u,r⟩ := l.active y z h
    obtain ⟨K,g,H⟩ := F.payment_rule o hm ha r
    refine ⟨K,g,fun t => (t u).elim,fun B m e => ?_⟩
    rw [H B m e]
    refine (hasSum_ite_eq y _).congr_fun fun t => ?_
    by_cases v : t = y
    · subst t; simp
    have c : f t z = 0 := by
      by_contra n
      exact v (l.unique _ _ _ n h)
    simp [v,c]
  push Not at q
  exact ⟨_,F.empty_rule,fun _ => rfl,fun B _ e => by simp [q,e]⟩

def DeliversRows (a b : ℝ) (P U : (I → ℕ) → Prop) : Prop :=
  ∃ T, Thinning F.G T ∧ (∀ C, ¬U (counts (F.parts C)) → T C = ∅) ∧
    ∀ B, MeasurableSet B → ∅ ∉ B →
      (process F.law (pois a)).real (T ⁻¹' B) =
        (process F.law (pois b)).real {C ∈ B | P (counts (F.parts C))}

theorem realize_ledger (o : F.LocalOrders) (w : F.EqualWeights)
    (hm : 2 ≤ Fintype.card I) (ha : 0 < a) (hb : 0 ≤ b) (l : Ledger a b P U f) :
    F.DeliversRows a b P U := by
  choose K v u h using F.ledger_rule o hm ha l
  refine ⟨_,F.vector_thinning (F.dispatch_rule v),?_,fun B m e => ?_⟩
  · intro C t
    rw [Function.comp_apply,dispatch,u _ t]
  let x (y z : I → ℕ) := f y z * (F.conditional y).real (F.merge ⁻¹' B)
  have s := F.dispatched_mass w ha.le m v
  have t := F.restricted_rows w hb m P
  have r (y) : HasSum (x y) ((if P y then CircleRows.weight b y else 0) *
        (F.conditional y).real (F.merge ⁻¹' B)) := (l.total y).mul_right _
  have c (z) : HasSum (fun y => x y z) (CircleRows.weight a z *
        (F.conditional z).real (K z ⁻¹' B)) := h z B m e
  have sum : Summable (Function.uncurry x) := by
    refine (summable_prod_of_nonneg (fun i =>
      mul_nonneg (l.nonneg i.1 i.2) measureReal_nonneg)).mpr ⟨fun y => (r y).summable,?_⟩
    change Summable (fun y => ∑' z, x y z)
    simp only [fun y => (r y).tsum_eq]
    exact t.summable
  have q := sum.tsum_comm (f := x)
  simp only [fun z => (c z).tsum_eq,fun y => (r y).tsum_eq,t.tsum_eq,s.tsum_eq] at q
  exact q

end Family
end Tori
end EquivariantThinning
