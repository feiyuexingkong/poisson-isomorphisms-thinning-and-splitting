module

public import SeedFrames

@[expose] public section

/-!
# Injectivity of the requests

A source site and a level determine the entire parent cell. The
winning frame there is independent of the requester. Distinct
positions within the cell have distinct ranks.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S : Type*} {m : ℕ} [MeasurableSpace S]
  {v : Views I S m} {K : Frames I S m} {l : I → ℝ}

namespace Nest

variable (N : Nest I)

lemma reaches {p : I → Prop} (hp : ∃ j, p j) (i : I) :
    ∃ j ∈ N.cell i (N.level p i), p j := by
  obtain ⟨j,hj⟩ := hp
  obtain ⟨k,hk⟩ := N.cover i j
  exact request (p := fun n => ∃ j ∈ N.cell i n, p j) ⟨k,j,hk,hj⟩

lemma early {p : I → Prop} {i j : I} {k : ℕ} (hj : j ∈ N.cell i k)
    (hp : p j) : N.level p i ≤ k :=
  seek_le (p := fun n => ∃ j ∈ N.cell i n, p j) ⟨j,hj,hp⟩

lemma has_frame (h : Favorable K v) (i : I) :
    ready v (N.reference K v i) :=
  (wins i (N.reaches h.frames i) h.apart).2.1

lemma frame_chosen (h : Favorable K v) {i : I} {k : ℕ}
    (r : ∃ j ∈ N.cell i k, ready v j) :
    Least (N.cell i k) (ready v) (fun j => K.label (v j).2.2) (N.frame K v i k) :=
  wins i r h.apart

lemma shares_frame (h : Favorable K v) {i : I} {k : ℕ}
    (r : ∃ j ∈ N.cell i k, ready v j) {j : I} (eq : N.cell j k = N.cell i k) :
    N.frame K v j k = N.frame K v i k := by
  rw [frame,eq]
  exact (N.frame_chosen h r).chosen j

lemma funded (h : Favorable K v) (hl : Injective l) (i : I) :
    Least (N.cell i (N.level (donor v) i)) (donor v) l
      (winner i (N.cell i (N.level (donor v) i)) (donor v) l) :=
  wins i (N.reaches h.supply i) (fun _ _ _ _ => @hl _ _)

lemma readable (h : Favorable K v) {i : I} (hi : targets v i ≠ ∅) :
    ∃ j ∈ N.cell i (N.level (donor v) i), ready v j := by
  obtain ⟨j,hj,dj⟩ := N.reaches h.supply i
  rcases h.pair i j hi dj with a|b
  · exact ⟨i,N.self _ _,a⟩
  exact ⟨j,hj,b⟩

theorem distinct (h : Favorable K v) (hl : Injective l) :
    Distinct (targets v) (N.route K (v,l)) := by
  intro i j x y hx hy e
  simp only [route,Prod.mk.injEq] at e
  obtain ⟨ew,el,er⟩ := e
  have r := N.readable h (i := i) (fun eq => by rw [eq] at hx; exact Finset.notMem_empty _ hx)
  have a := (N.funded h hl i).1
  have b := (N.funded h hl j).1
  rw [← ew,← el] at b
  have same := (N.same b).symm.trans (N.same a)
  have fr := N.shares_frame h r same
  rw [← el,fr,same] at er
  have inj := h.valid _ (N.frame_chosen h r).2.1
  have hj := N.self j (N.level (donor v) i)
  rw [same] at hj
  exact rank_unique _ _ inj (N.self _ _) hj hx hy er

theorem serves (h : Favorable K v) (hl : Injective l) :
    Serves (N.route K) (v,l) := by
  refine ⟨N.distinct h hl,fun i x _ => ⟨(N.funded h hl i).2.1,?_⟩⟩
  intro t ht
  have e : winner i (N.cell i (N.level (donor v) i)) (donor v) t =
      winner i (N.cell i (N.level (donor v) i)) (donor v) l :=
    winner_agree i (fun _ _ => Iff.rfl) (fun k _ d => ht k d)
  simp only [route,e]

variable [StandardBorelSpace S] (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem works (h : Favorable K v) : Works ν (N.source K ν) v := by
  intro i hi
  have hp : 0 < (v i).2.1 := lt_of_le_of_lt (Nat.zero_le _) hi
  have hact : (v i).1.card < (v i).2.1 := hi
  by_cases hl : m < (v i).2.1
  · simp only [source,rebuild,ite_eq_left hact,ite_eq_left hl,ite_eq_right hl.not_ge]
    exact MeasurePreserving.id _
  let a := N.reference K v i
  have inj : Injective (coordinates K v a i) := by
    intro x y e
    have p : (i,x) = (i,y) := h.valid a (N.has_frame h i) e
    exact congrArg Prod.snd p
  have mk : Measurable (coordinates K v a i) :=
    (K.key_meas a i).comp (measurable_const.prodMk measurable_id)
  simp only [source,rebuild,ite_eq_left hact,ite_eq_right hl,ite_eq_left (le_of_not_gt hl)]
  exact percentile_mp ν mk inj hp

end Nest

end Binary
end PoissonGroups
