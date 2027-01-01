module

public import ActiveUniform
public import DeletionRule

@[expose] public section

/-!
# Sampling within an ordered input row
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

variable {m n : ℕ} {l : Fin n → I} {u : (Fin n → S) → ℝ}

def cell (l : Fin n → I) := F.row l ∩ chamber n F.sortEntry

lemma cell_meas [MeasurableEq S] (l : Fin n → I) : MeasurableSet (F.cell l) :=
  (F.row_meas l).inter (chamber_meas F.sort_meas)

lemma cell_stable (l : Fin n → I) : Cube.Stable F.G (F.cell l) :=
  fun g hg x => and_congr (F.row_stable l g hg x) (chamber_stable F.sort_inv g hg x)

structure Source (m : ℕ) where
  i : Fin m
  j : Fin m
  ne : i ≠ j
  k : I → I → I → ℝ
  kernel : F.TripleKernel k
  arcs : F.Arcs
  U : (Fin (m+1) → I) → (Fin (m+1) → S) → ℝ
  cond : ∀ l, F.ActiveUniform l (U l)

variable {F}

lemma Arcs.source [MeasurableEq S] (a : F.Arcs) (r : F.TripleRule) (b : 2 ≤ m) :
    Nonempty (F.Source m) := by
  obtain ⟨k,h⟩ := F.triple_iff.mp r
  choose U p using (fun l : Fin (m+1) → I => a.active_uniform l)
  exact ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp,k,h,a,U,p⟩⟩

lemma ActiveUniform.row_law [MeasurableEq S] (r : F.ActiveUniform l u) {t : ℝ}
    (lo : 0 ≤ t) (hi : t ≤ 1) {H : Set (Fin n → S)} (m : MeasurableSet H)
    {i : Fin n} (e : F.Active l i) (d : Blind i H) :
    (iid F.law n).real (({x | u x ≤ t} ∩ F.cell l) ∩ H) =
      t * (iid F.law n).real (F.cell l ∩ H) := by
  have z : ({x | u x ≤ t} ∩ F.cell l) ∩ H =
      F.row l ∩ (({x | u x ≤ t} ∩ chamber n F.sortEntry) ∩ H) := by
    ext x
    simp only [cell,mem_inter_iff]
    tauto
  have b := chamber_meas (n := n) F.sort_meas
  rw [z,F.row_real _ (((measurableSet_le r.meas measurable_const).inter b).inter m),
    cell,inter_assoc (F.row l),F.row_real _ (b.inter m),r.law t lo hi H m i e d]
  ring

lemma ActiveUniform.interval [MeasurableEq S] (r : F.ActiveUniform l u) {a b : ℝ}
    (lo : 0 ≤ a) (ab : a ≤ b) (hi : b ≤ 1) {H : Set (Fin n → S)} (m : MeasurableSet H)
    {i : Fin n} (e : F.Active l i) (d : Blind i H) :
    (iid F.law n).real (({x | u x ∈ Ioc a b} ∩ F.cell l) ∩ H) =
      (b - a) * (iid F.law n).real (F.cell l ∩ H) := by
  let D (t : ℝ) := ({x | u x ≤ t} ∩ F.cell l) ∩ H
  have p : D a ⊆ D b := fun _ h => ⟨⟨le_trans h.1.1 ab,h.1.2⟩,h.2⟩
  have ma : MeasurableSet (D a) :=
    ((measurableSet_le r.meas measurable_const).inter (F.cell_meas _)).inter m
  have z : ({x | u x ∈ Ioc a b} ∩ F.cell l) ∩ H = D b \ D a := by
    ext x
    simp only [D,mem_inter_iff,mem_ofPred_eq,mem_Ioc,Set.mem_sdiff]
    grind
  rw [z,measureReal_sdiff p ma]
  unfold D
  rw [r.row_law (lo.trans ab) hi m e d,r.row_law lo (ab.trans hi) m e d,sub_mul]

end Family
end Tori
end EquivariantThinning
