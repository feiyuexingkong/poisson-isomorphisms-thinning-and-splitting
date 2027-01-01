module

public import CutLaw

@[expose] public section

/-!
# From a random triple to an ordered sample of any size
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

namespace Source

variable {F} {m : ℕ} (R : F.Source m)

lemma cons_sum (f : (Fin m → I) → ℝ) :
    ∑ l : Fin (m+1) → I, R.density l * F.freq l * f (l ∘ Fin.succ) =
      ∑ q, F.freq q * f q := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => I)),Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e (x : I) : R.density (Fin.cons x q) * F.freq (Fin.cons x q) *
      f (Fin.cons x q ∘ Fin.succ) =
      F.w x * R.k x (q R.i) (q R.j) * (F.freq q * f q) := by
    have b : Fin.cons (α := fun _ : Fin (m+1) => I) x q ∘ Fin.succ = q :=
      funext (fun i => Fin.cons_succ (α := fun _ : Fin (m+1) => I) x q i)
    rw [b,density,freq,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,freq]
    ring
  change ∑ x, R.density (Fin.cons x q) * F.freq (Fin.cons x q) *
    f (Fin.cons x q ∘ Fin.succ) = _
  simp only [e,← Finset.sum_mul,R.kernel.output,one_mul]

lemma kept_mp (l : Fin (m+1) → I) :
    MeasurePreserving (kept 1) (F.components l) (F.components (l ∘ Fin.succ)) :=
  mp_project (fun i => F.comp (l i)) (Fin.succ_injective _)

lemma density_law {A : Set (Fin m → S)} (a : MeasurableSet A) :
    ∑ l, R.density l * (iid F.law (m+1)).real (F.row l ∩ kept 1 ⁻¹' A) =
      (iid F.law m).real A := by
  rw [F.iid_real a,← R.cons_sum (fun q => (F.components q).real A)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [F.row_real _ (a.preimage (kept_meas _)),
    (kept_mp l).measureReal_preimage a.nullMeasurableSet,mul_assoc]

end Source

end Family
end Tori
end EquivariantThinning
