module

public import RareRow

@[expose] public section

/-!
# The full row is a single orbit, even with one of its points marked
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.Late.Cycle
open Cube EquivariantThinning.Ordering Repair

variable {p n : ℕ} [Fact p.Prime] {S : Type*} [MeasurableSpace S]
open Family Counts TV CircleRows
namespace Density
variable (D : Density)

lemma part_one {C : Cloud (X p)} (h : C ∈ D.E p) (i : ZMod p) :
    ∃! x, x ∈ C.pts ∧ label x = some i := by
  have z : ((D.model p).parts C (some i)).pts.card = 1 :=
    congrFun (show counts ((D.model p).parts C) = once from h) (some i)
  obtain ⟨x,u⟩ := Finset.card_eq_one.mp z
  have q := (D.model p).mem_parts C (some i)
  refine ⟨x,(q x).mp (by rw [u]; simp),fun y hy => ?_⟩
  have e := (q y).mpr hy
  rwa [u,Finset.mem_singleton] at e

lemma part_zero {C : Cloud (X p)} (h : C ∈ D.E p) {x} (hx : x ∈ C.pts) :
    label x ≠ none := by
  intro k
  have z : ((D.model p).parts C none).pts.card = 0 :=
    congrFun (show counts ((D.model p).parts C) = once from h) none
  have e := ((D.model p).mem_parts C none _).mpr ⟨hx,k⟩
  rw [Finset.card_eq_zero.mp z] at e
  exact Finset.notMem_empty _ e

lemma between {C B : Cloud (X p)} (h : C ∈ D.E p) (b : B ∈ D.E p)
    (k : ZMod p) : ∃ g ∈ D.group p, C.move g = B ∧ ∀ x, label (g x) = shift k (label x) := by
  choose f hf uf using D.part_one h
  choose t ht _ using D.part_one b
  let w (i) := rot (-k) (t (k+i))
  let z : V p := fun i => value (w i) i - value (f i) i
  have a (i) : label (w i) = label (f i) := by
    change shift (-k) (label (t (k+i))) = label (f i)
    rw [(ht _).2,(hf _).2,shift_some,neg_add_cancel_left]
  have q (i) : translate z (f i) = w i := by
    apply Coordinates.shift_to J (f i) (w i) (a i)
    intro j hj
    change j ∈ J (label (f i)) at hj
    rw [(hf _).2,J,Finset.mem_singleton] at hj
    subst j
    rfl
  let g := (translate z).trans (rot k)
  refine ⟨g,⟨k,translate z,⟨z,rfl⟩,rfl⟩,?_,fun _ => rfl⟩
  apply eq_of_subset
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (D.part_zero h hy)
    have e := uf i y ⟨hy,hi⟩
    change rot k (translate z y) ∈ B.pts
    rw [e,q]
    change rot k (rot (-k) (t (k+i))) ∈ B.pts
    rw [show rot k (rot (-k) (t (k+i))) = t (k+i) from (D.action p).neg_rot _ _]
    exact (ht _).1
  rw [card_move,D.size_E h,D.size_E b]

lemma stabilizer {C : Cloud (X p)} (h : C ∈ D.E p) {x y} (a : x ∈ C.pts) (b : y ∈ C.pts) :
    ∃ g ∈ D.group p, C.move g = C ∧ g x = y := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (D.part_zero h a)
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp (D.part_zero h b)
  obtain ⟨g,m,e,u⟩ := D.between h h (j-i)
  refine ⟨g,m,e,(D.part_one h j).unique ⟨?_,?_⟩ ⟨b,hj⟩⟩
  · rw [← e]
    exact Finset.mem_map.mpr ⟨_,a,rfl⟩
  rw [u,hi,shift_some,sub_add_cancel]

theorem rare_decision {T} (u : Thinning (D.group p) T) :
    (∀ C ∈ D.E p, T C = ∅) ∨ (∀ C ∈ D.E p, T C = C) := by
  by_cases h : ∀ C ∈ D.E p, T C = ∅
  · exact Or.inl h
  push Not at h
  obtain ⟨C,hC,t⟩ := h
  obtain ⟨x,hx⟩ := Finset.ne_empty_iff_nonempty.mp
    (show (T C).pts ≠ ∅ from fun e => t (Cloud.ext e))
  have q : T C = C := by
    apply Cloud.ext
    apply Finset.Subset.antisymm (u.sub C)
    intro y hy
    obtain ⟨g,m,e,d⟩ := D.stabilizer hC (u.sub C hx) hy
    have z := u.equiv g m C
    rw [e] at z
    rw [z]
    exact Finset.mem_map.mpr ⟨x,hx,d⟩
  right
  intro B b
  obtain ⟨g,m,e,_⟩ := D.between hC b 0
  rw [← e,u.equiv g m,q]

end Density
end EquivariantThinning.Tori.Late.Cycle
