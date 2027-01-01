module

public import FixedCount
public import ComponentLaw
public import EqualCircles
public import ReserveRows

@[expose] public section

/-!
# Each reserved row has an equivariant deletion with the required probability on its repeated circle
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

open Rounding

theorem component_drop (hm : 2 ≤ m) (i : Fin m) (n : ℕ) (hn : 0 < n)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    let F := equal hm
    ∃ T, Thinning F.G T ∧ ∀ B : Set (Cloud (Coordinates.X (J (I := Fin m)))), MeasurableSet B →
      (∅ : Cloud _) ∉ B → pointProb (F.comp i) (n+1) (T ⁻¹' B) = r * pointProb (F.comp i) n B := by
  intro F
  have ok : Feasible (F.comp i) F.G (exactCount (n+1)) (partialDrop n r) :=
    (Coordinates.component_criterion J nonempty F.w F.pos F.total i (exact_law _)
      (partial_law hr _)).mpr (partial_criterion hn hr)
  obtain ⟨T,h,e⟩ := ok
  refine ⟨T,h,fun B mb no => ?_⟩
  have l := sum_preimage (exact_law _) h.meas mb e
  have p := process_sum (F.comp i) (partial_law hr n) mb
  have z := point_empty (F.comp i) no
  have k := (hasSum_ite_eq (n+1) (pointProb (F.comp i) (n+1) (T ⁻¹' B)))
  have d := (hasSum_ite_eq 0 ((1-r) * pointProb (F.comp i) 0 B)).add
    (hasSum_ite_eq n (r * pointProb (F.comp i) n B))
  rw [z,mul_zero,zero_add] at d
  refine Eq.trans (l.unique (k.congr_fun ?_)).symm (p.unique (d.congr_fun ?_))
  · intro j
    by_cases t : j = n+1 <;> simp [exactCount,t]
  · intro j
    by_cases t : j = n
    · subst j; simp [partialDrop,exactCount,hn.ne']
    by_cases y : j = 0
    · subst j; simp [partialDrop,exactCount,hn.ne,z]
    simp [partialDrop,exactCount,t,y]

theorem reserved_deletion (hm : 2 ≤ m) (ha : 0 < a) (l : a ≤ 1 / m)
    (hb : 0 ≤ b) (u : b ≤ U a) (y : Many (Fin m)) :
    let F := equal hm
    let i := chooseLabel y
    ∃ T, Thinning F.G T ∧ ∀ B : Set (Cloud (Coordinates.X (J (I := Fin m)))), MeasurableSet B →
      (∅ : Cloud _) ∉ B →
      F.rowProb a (reserved y) * pointProb (F.comp i) (reserved y i) (T ⁻¹' B) =
        F.rowProb b y.val * pointProb (F.comp i) (y.val i) B := by
  intro F i
  obtain ⟨r,t,v⟩ := Family.reserve_fraction (weights_eq hm) (by simpa using hm)
    ha (by simpa only [Fintype.card_fin] using l) hb u y
  obtain ⟨T,h,p⟩ := component_drop hm i _ (choose_pos y) ⟨t.1,t.2.le⟩
  refine ⟨T,h,fun B mb no => ?_⟩
  have e : reserved y i = y.val i + 1 := by simp [reserved,duplicate,i]
  rw [e,p B mb no,← mul_assoc,v]

end Tori.Circles
end EquivariantThinning
