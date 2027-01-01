module

public import CompactOrbits

@[expose] public section

/-!
# Compact semidirect actions

The linear part acts continuously by group automorphisms. Adding all
translations of the compact block gives a compact transformation group.
-/

open MeasureTheory Set Function TopologicalSpace IIDCloud

noncomputable section
namespace PoissonGroups
namespace Affine

structure ActionData (H M : Type*) [Group H] [Group M] [TopologicalSpace H]
    [TopologicalSpace M] where
  act : M → H → H
  unit : ∀ x, act 1 x = x
  comp : ∀ k l x, act (k*l) x = act k (act l x)
  dist : ∀ k x y, act k (x*y) = act k x * act k y
  cont : Continuous (fun t : M × H => act t.1 t.2)

namespace ActionData
variable {H M : Type*} [Group H] [Group M] [TopologicalSpace H] [TopologicalSpace M]
    (D : ActionData H M)

@[ext]
structure Part (D : ActionData H M) where
  shift : H
  op : M

lemma one (k : M) : D.act k 1 = 1 := by
  have h := D.dist k 1 1
  rw [one_mul] at h
  exact (mul_left_cancel (show D.act k 1 * D.act k 1 = D.act k 1 * 1 by
    rw [← h,mul_one])).trans rfl

instance : Group (Part D) where
  one := ⟨1,1⟩
  mul a b := ⟨a.shift * D.act a.op b.shift,a.op * b.op⟩
  inv a := ⟨D.act a.op⁻¹ a.shift⁻¹,a.op⁻¹⟩
  mul_assoc a b c := by
    refine Part.ext ?_ (mul_assoc _ _ _)
    change a.shift * D.act a.op b.shift * D.act (a.op*b.op) c.shift =
      a.shift * D.act a.op (b.shift * D.act b.op c.shift)
    rw [D.comp,D.dist,mul_assoc]
  one_mul a := Part.ext
    (by change 1 * D.act 1 a.shift = a.shift; rw [D.unit,one_mul]) (one_mul _)
  mul_one a := Part.ext
    (by change a.shift * D.act a.op 1 = a.shift; rw [D.one,mul_one]) (mul_one _)
  inv_mul_cancel a := by
    refine Part.ext ?_ (inv_mul_cancel _)
    change D.act a.op⁻¹ a.shift⁻¹ * D.act a.op⁻¹ a.shift = 1
    rw [← D.dist,inv_mul_cancel,D.one]

instance : MulAction (Part D) H where
  smul k x := k.shift * D.act k.op x
  one_smul x := by change 1 * D.act 1 x = x; rw [D.unit,one_mul]
  mul_smul k l x := by
    change k.shift * D.act k.op l.shift * D.act (k.op*l.op) x =
      k.shift * D.act k.op (l.shift * D.act l.op x)
    rw [D.comp,D.dist,mul_assoc]

lemma smul_eq (k : Part D) (x : H) : k • x = k.shift * D.act k.op x := rfl

def coords (p : Part D) : H × M := (p.shift,p.op)

instance : TopologicalSpace (Part D) := TopologicalSpace.induced D.coords inferInstance

instance : MeasurableSpace (Part D) := borel _
instance : BorelSpace (Part D) := ⟨rfl⟩

lemma shift_cont : Continuous (fun p : Part D => p.shift) := (continuous_induced_dom (f := D.coords)).fst
lemma op_cont : Continuous (fun p : Part D => p.op) := (continuous_induced_dom (f := D.coords)).snd

instance [CompactSpace H] [CompactSpace M] : CompactSpace (Part D) where
  isCompact_univ := by
    let f (x : H × M) : Part D := ⟨x.1,x.2⟩
    have cf : Continuous f := continuous_induced_rng.mpr (show Continuous (@id (H × M)) from continuous_id)
    have hf : Surjective f := fun k => ⟨D.coords k,rfl⟩
    rw [← hf.range_eq]
    exact isCompact_range cf

variable [IsTopologicalGroup H]

instance [IsTopologicalGroup M] : IsTopologicalGroup (Part D) where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    exact ((D.shift_cont.comp continuous_fst).mul (D.cont.comp
      ((D.op_cont.comp continuous_fst).prodMk (D.shift_cont.comp continuous_snd)))).prodMk
        ((D.op_cont.comp continuous_fst).mul (D.op_cont.comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    exact (D.cont.comp (D.op_cont.inv.prodMk D.shift_cont.inv)).prodMk D.op_cont.inv

instance : ContinuousSMul (Part D) H where
  continuous_smul := (D.shift_cont.comp continuous_fst).mul (D.cont.comp
    ((D.op_cont.comp continuous_fst).prodMk continuous_snd))

variable [MeasurableSpace H] [BorelSpace H]

lemma includes : lefts H ⊆ actions (Part D) H := by
  rintro _ ⟨g,rfl⟩
  refine ⟨⟨g,1⟩,?_⟩
  ext x
  change g * D.act 1 x = g*x
  rw [D.unit]

end ActionData
end Affine
end PoissonGroups
