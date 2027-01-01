module

public import DirectionExit

@[expose] public section

/-!
# Disjoint closed intervals in either source direction
-/
open MeasureTheory Set Filter IIDCloud
open scoped Classical
noncomputable section
namespace EquivariantThinning
namespace Tori.Circles
open Counts TV Bands

variable {m k : ℕ} {a b : ℝ}

variable {f : ℝ → ℝ}

/-- Ordered from the last interval encountered to the first. -/
def Blocks (m : ℕ) (A : Set ℝ) : Prop :=
  ∃ u v : Fin ((m+1)/2) → ℝ,
    A = ⋃ i, Icc (u i) (v i) ∧ (∀ i, u i < v i) ∧
      ∀ i j, i < j → v j < u i

def sectionAt (hm : 2 ≤ m) (f : ℝ → ℝ) :=
  {x ∈ Ioc 0 (cap m) | f x ∈ feasible hm x}

theorem direction_bands (d : Direction m f) : Blocks m (sectionAt d.card f) := by
  have hm := d.card
  let J := Fin ((m+1)/2)
  have hk (i : J) : 2*i.val < m := by omega
  choose u p q e using fun i : J => d.enter (hk i)
  choose v t r a using fun i : J => d.exit_point (hk i) (p i) (q i) (e i)
  have vpos (i : J) := (p i).trans (t i)
  have mem {x : ℝ} (hx : 0 < x) (l : x ≤ cap m) (i : J) :
      x ∈ Icc (u i) (v i) ↔ inequalities m x (f x) i := by
    rw [mem_Icc,← d.entry_iff (hk i) hx (p i) (e i),
      ← d.exit_iff hx l (vpos i) (r i) (a i),le_upper_iff hm hx (hk i),
      scale_iff hm hx,inequalities,and_comm]
  refine ⟨u,v,?_,t,?_⟩
  · ext x
    rw [sectionAt,mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨⟨hx,l⟩,g⟩
      obtain ⟨_,k,hk,y⟩ := (iff_test hm hx l).mp g
      exact ⟨⟨k,by omega⟩,(mem hx l _).mpr y⟩
    · rintro ⟨i,y⟩
      have hx := (p i).trans_le y.1
      have l := y.2.trans (r i)
      have g := (mem hx l i).mp y
      have z := (le_upper_iff hm hx (hk i)).mpr g.2
      exact ⟨⟨hx,l⟩,(iff_test hm hx l).mpr
        ⟨⟨(d.pos _ hx).le,z.trans_lt ((upper_le hm hx (hk i)).trans_lt (U_lt_self hx))⟩,
          i,hk i,g⟩⟩
  · intro i j hij
    by_contra! z
    have l := (d.exit_iff (p i) (q i).le (vpos j) (r j) (a j)).mpr z
    rw [scale_iff hm (p i),e] at l
    have aij := separated hm (p i) (q i).le hij (hk j)
    obtain ⟨w,h⟩ := lower_spec hm (p i) (q i).le (hk j)
    have y := (monotone_p1.lt_iff_lt (upper_mem hm (p i) (q i).le (hk i)) w).mpr aij
    rw [h] at y
    exact y.not_ge l

end Tori.Circles
end EquivariantThinning
