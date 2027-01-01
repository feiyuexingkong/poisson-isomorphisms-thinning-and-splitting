module

public import AngleChamber
public import LiftUniform

@[expose] public section

/-!
# The fundamental domain ignores positions with isolated labels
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

variable {n : ℕ}

def Active (l : Fin n → I) (i : Fin n) := ∃ j, j ≠ i ∧ ¬ F.edge (l i) (l j)

lemma pair_active {l : Fin n → I} {i j : Fin n} (u : i ≠ j) (b : l i = l j) :
    F.Active l i ∧ F.Active l j := by
  have q : ¬ F.edge (l i) (l j) := by rw [b]; exact F.irrefl _
  exact ⟨⟨_,u.symm,q⟩,⟨_,u,mt F.symm q⟩⟩

def filler (l : Fin n → I) (i : Fin n) := (F.label_exists (l i)).choose

lemma filler_label (l : Fin n → I) (i : Fin n) :
    F.label (F.filler l i) = l i := (F.label_exists _).choose_spec

def extend (l : Fin n → I) (x : Subtype (F.Active l) → S) :=
  combine (F.Active l) x (F.filler l)

lemma extend_meas (l : Fin n → I) : Measurable (F.extend l) :=
  (combine_meas (F.Active l)).comp measurable_prodMk_right

def baseDomain (l : Fin n → I) :=
  F.extend l ⁻¹' (F.row l ∩ chamber n F.sortEntry)

lemma base_meas [MeasurableEq S] (l : Fin n → I) : MeasurableSet (F.baseDomain l) :=
  ((F.row_meas l).inter (chamber_meas F.sort_meas)).preimage (F.extend_meas l)

variable {F} {x y : Fin n → S} {l : Fin n → I}

lemma inj_of_same (_b : F.labels x = l) (c : F.labels y = l)
    (k : ∀ i, F.Active l i → x i = y i) (h : Function.Injective x) :
    Function.Injective y := by
  intro i j e
  by_contra ne
  have q : l i = l j := by rw [← c]; exact congrArg F.label e
  obtain ⟨u,v⟩ := F.pair_active ne q
  exact ne (h ((k i u).trans (e.trans (k j v).symm)))

lemma Arcs.same_entry (a : F.Arcs) (b : F.labels x = l) (c : F.labels y = l)
    (k : ∀ i, F.Active l i → x i = y i) (i j : Fin n) :
    F.sortEntry (x i,x j) = F.sortEntry (y i,y j) := by
  have u (i) : F.label (x i) = l i := congrFun b i
  have v (i) : F.label (y i) = l i := congrFun c i
  have t : F.index (x i) = F.index (y i) := F.index_eq.mpr ((u i).trans (v i).symm)
  by_cases d : i = j
  · subst j
    simp [sortEntry,t,localAngle,a.diag _ _ (F.index_eq.mp t)]
  by_cases e : l i = l j
  · obtain ⟨p,q⟩ := F.pair_active d e
    rw [k i p,k j q]
  · simp [sortEntry,t,localAngle,u,v,e]

lemma Arcs.same_chamber (a : F.Arcs) (b : F.labels x = l) (c : F.labels y = l)
    (k : ∀ i, F.Active l i → x i = y i) :
    x ∈ chamber n F.sortEntry ↔ y ∈ chamber n F.sortEntry := by
  have u (π : P n) : pairCode (Fin n) F.sortEntry (perm π x) =
      pairCode (Fin n) F.sortEntry (perm π y) :=
    congrArg (embeddingReal _) (funext fun e => a.same_entry b c k (π e.1) (π e.2))
  have v : pairCode (Fin n) F.sortEntry x = pairCode (Fin n) F.sortEntry y := u 1
  constructor
  · exact fun p => ⟨inj_of_same b c k p.1,fun π ne => by rw [← v,← u]; exact p.2 π ne⟩
  · exact fun p => ⟨inj_of_same c b (fun i z => (k i z).symm) p.1,
      fun π ne => by rw [v,u]; exact p.2 π ne⟩

lemma Arcs.same_domain (a : F.Arcs) (e : F.labels x = F.labels y)
    (k : ∀ i, F.Active l i → x i = y i) :
    x ∈ F.row l ∩ chamber n F.sortEntry ↔ y ∈ F.row l ∩ chamber n F.sortEntry := by
  by_cases d : F.labels y = l
  · have b := e.trans d
    exact and_congr (by simp [row,b,d]) (a.same_chamber b d k)
  · simp [row,e,d]

lemma Arcs.base_stable (a : F.Arcs) (l : Fin n → I) : Cube.Stable F.G (F.baseDomain l) := by
  intro g hg x
  have e : F.labels (F.extend l (move g x)) = F.labels (move g (F.extend l x)) := by
    funext i
    by_cases p : F.Active l i <;> simp [labels,extend,combine,move,p,F.stable g hg]
  rw [baseDomain,mem_preimage,mem_preimage,a.same_domain e (l := l)
    (fun i p => by simp [extend,combine,p,move])]
  exact and_congr (F.row_stable l g hg _) (chamber_stable F.sort_inv g hg _)

lemma Arcs.base_ae (a : F.Arcs) (l : Fin n → I) :
    part (F.Active l) ⁻¹' F.baseDomain l =ᵐ[F.components l] chamber n F.sortEntry := by
  filter_upwards [F.row_support l] with x hx
  have e : F.labels (F.extend l (part (F.Active l) x)) = F.labels x := by
    funext i
    have v : F.label (x i) = l i := congrFun hx i
    by_cases p : F.Active l i <;> simp [labels,extend,part,combine,p,F.filler_label,v]
  exact (a.same_domain e (l := l) (fun i p => by simp [extend,combine,part,p])).trans
    (and_iff_right (show x ∈ F.row l from hx))

end Family
end Tori
end EquivariantThinning
