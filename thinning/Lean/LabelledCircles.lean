module

public import StarBridge

@[expose] public section

/-!
# Labelled circles rotating together, an independent circle and the two-torus
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori
open TV Counts

structure StarData (K : Type*) [Fintype K] where
  a : ℝ
  b : K → ℝ
  c : ℝ
  ha : 0 < a
  hb : ∀ i, 0 < b i
  hc : 0 < c
  sum : a + (∑ i, b i) + c = 1

namespace StarData

variable {K : Type*} [Fintype K] (D : StarData K)

abbrev Idx (K : Type*) := Option (Option K)

scoped instance discrete (K : Type*) : MeasurableSpace (Idx K) := ⊤
scoped instance singletons (K : Type*) : MeasurableSingletonClass (Idx K) :=
  ⟨fun _ => trivial⟩

def leaf (j : K) : Idx K := some (some j)

omit [Fintype K] in
lemma leaf_inj : Function.Injective (leaf (K := K)) :=
  fun _ _ h => Option.some.inj (Option.some.inj h)

def J : Idx K → Finset (Fin 2)
  | none => {0}
  | some none => {0,1}
  | some (some _) => {1}

omit [Fintype K] in
lemma nonempty (i : Idx K) : (J i).Nonempty := by
  rcases i with _|(_|i) <;> simp [J]

def w : Idx K → ℝ
  | none => D.a
  | some none => D.c
  | some (some j) => D.b j

lemma pos (i : Idx K) : 0 < D.w i := by
  rcases i with _|(_|i)
  · exact D.ha
  · exact D.hc
  · exact D.hb i

lemma total : ∑ i, D.w i = 1 := by
  rw [Fintype.sum_option,Fintype.sum_option]
  change D.a + (D.c + ∑ i, D.b i) = 1
  linarith only [D.sum]

def model := Coordinates.family J nonempty D.w D.pos D.total

def graph : D.model.Star where
  hub := none
  cover := by
    rintro (_|(_|i)) (_|(_|j)) e <;> simp
    all_goals
      change Coordinates.edge J _ _ at e
      rw [Coordinates.edge_iff_disjoint] at e
      simp [J,Finset.disjoint_iff_inter_eq_empty] at e

lemma arcs : D.model.Arcs := Coordinates.arcs J nonempty _ _ _

lemma leaves : D.graph.leaves = Finset.univ.image leaf := by
  ext i
  rw [D.graph.mem_leaves]
  change Coordinates.edge J none i ↔ _
  rw [Coordinates.edge_iff_disjoint]
  rcases i with _|(_|i) <;> simp [J,leaf]

def B := ∑ i, D.b i

lemma b_pos [Nonempty K] : 0 < D.B := Finset.sum_pos (fun i _ => D.hb i) Finset.univ_nonempty

lemma leaf_mass (U : Finset K) : D.model.weight (U.image leaf) = ∑ i ∈ U, D.b i := by
  rw [Family.weight,Finset.sum_image leaf_inj.injOn]
  rfl

lemma a_eq : D.graph.a = D.a := rfl
lemma b_eq : D.graph.b = D.B := by rw [Family.Star.b,D.leaves,D.leaf_mass]; rfl
lemma c_eq : D.graph.c = D.c := by
  rw [Family.Star.c,D.a_eq,D.b_eq,B]
  linarith only [D.sum]

end StarData
end Tori
end EquivariantThinning
