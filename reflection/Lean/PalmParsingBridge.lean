module

public import PalmInjective

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Palm


namespace Line

open RenewalSymmetry.Segment (Piece offset duration reflected
  offset_meas duration_meas stitch_meas)

variable {A : Type*} [MeasurableSpace A] {len : A → ℝ}
  {E : Set (Series A)} {τ : A → A}

theorem expand_local (hl : Measurable len) :
    LocalOn (view (duration len) (reflected τ)) (view len τ) (Admitted len E) (expand len) := by
  have h := duration_meas hl
  refine ⟨fun n p => radius (duration len) p (left (duration len) n p) (right (duration len) n p),
    fun n => radius_meas h measurable_id (left_meas h n) (right_meas h n),?_⟩
  intro n p hp q hq eq
  let l := left (duration len) n p
  let r := right (duration len) n p
  obtain ⟨l0,r0,lo,hi⟩ := handles_window (admitted_valid hp) n
  obtain ⟨a,b⟩ := radius_bounds (duration len) p l r
  have block := Agree.block eq (admitted_valid hp) (admitted_valid hq) l0 r0 a b
  exact agree_of_block (expand_block hp hq l0 r0 block) (expand_valid hp).1
    (expand_valid hq).1 (by rw [edge_point];exact lo) (by rw [edge_point];exact hi)

lemma edge_meas (hl : Measurable len) {i : State (Piece A) → ℤ} (mi : Measurable i) :
    Measurable (fun p => edge len p (i p)) := by
  have m : Measurable (fun q : Series (Piece A) × ℤ => offset q.1 q.2) :=
    measurable_from_prod_countable_left fun j => offset_meas j
  exact (m.comp (measurable_fst.prodMk mi)).sub
    ((index_meas hl).comp ((stitch_meas.comp measurable_fst).prodMk measurable_snd))

theorem compress_local (hl : Measurable len) {d : ℕ} (test : FiniteTest E d)
    {g : State A → State (Piece A)} (mg : Measurable g)
    (eg : ∀ p ∈ Admitted len E, g (expand len p) = p) :
    LocalOn (view len τ) (view (duration len) (reflected τ)) (expand len '' Admitted len E) g := by
  let L (n : ℕ) (p : State (Piece A)) := edge len p (left (duration len) n p) - (d:ℤ)
  let R (n : ℕ) (p : State (Piece A)) := edge len p (right (duration len) n p) + (d:ℤ) + 1
  have mL (n : ℕ) : Measurable (L n) :=
    (edge_meas hl (left_meas (duration_meas hl) n)).sub measurable_const
  have mR (n : ℕ) : Measurable (R n) :=
    ((edge_meas hl (right_meas (duration_meas hl) n)).add measurable_const).add measurable_const
  refine ⟨fun n x => radius len x (L n (g x)) (R n (g x)),
    fun n => radius_meas hl measurable_id ((mL n).comp mg) ((mR n).comp mg),?_⟩
  rintro n _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ eq
  simp only [eg p hp] at eq
  rw [eg p hp,eg q hq]
  obtain ⟨l0,r0,lo,hi⟩ := handles_window (admitted_valid hp) n
  have e := edge_root hp
  have l' := (edge_strict len p).monotone l0
  have r' := (edge_strict len p).monotone
    (show 1 ≤ right (duration len) n p by omega)
  obtain ⟨a,b⟩ := radius_bounds len (expand len p) (L n p) (R n p)
  have block := Agree.block eq (expand_valid hp) (expand_valid hq)
    (l := L n p) (r := R n p) (by unfold L;omega) (by unfold R;omega) a b
  exact agree_of_block (compress_block test hp hq l0 r0 block) hp.1.good hq.1.good lo hi

variable {F : Measure A} [IsProbabilityMeasure F] {P : Measure (Piece A)}

theorem expand_on (a : Parsing F P E τ) (hl : Measurable len)
    (hp : ∀ᵐ v ∂F, 0 < len v) (ht : mean F len ≠ ∞) (hτ : ∀ v, len (τ v) = len v) :
    On (view (duration len) (reflected τ)) (view len τ)
      (renewal P (duration len)) (renewal F len) (expand len) (Admitted len E) :=
  ⟨a.expand_mp hl hp ht,admitted_meas hl a.event,a.full hl hp,admitted_stable a.reverse hτ,
    fun _ h => expand_moves h,fun _ h => expand_flips h hτ,expand_local hl⟩

/-- A symmetric, finitely tested cut at the point Palm level, with iid
segments concatenating to the conditional point Palm sequence, suffices
for a stationary isomorphism with finite windows in both directions. -/
theorem parsing_bridge [StandardBorelSpace A] (a : Parsing F P E τ) (hl : Measurable len)
    (hp : ∀ᵐ v ∂F, 0 < len v) (ht : mean F len ≠ ∞) (hτ : ∀ v, len (τ v) = len v) :
    Nonempty (Bridge (view len τ) (view (duration len) (reflected τ))
      (renewal F len) (renewal P (duration len))) := by
  obtain ⟨v,_⟩ := hp.exists
  have : Nonempty (State (Piece A)) := ⟨(fun _ => ⟨0,fun _ => v⟩,0)⟩
  obtain ⟨_,test⟩ := a.finite
  obtain ⟨b⟩ := (expand_on a hl hp ht hτ).bridge_of_injective
    (expand_inj test) (fun _ mg eg => compress_local hl test mg eg)
  exact ⟨b.symm⟩

end Line
end RenewalSymmetry.Palm
