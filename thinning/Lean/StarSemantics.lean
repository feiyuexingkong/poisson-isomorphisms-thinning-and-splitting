module

public import StarBits

@[expose] public section

/-!
# Relabelling the positive rows preserves the original universal thinning problem
-/
open DescriptiveComplexity FirstOrder
open scoped Classical
noncomputable section
namespace EquivariantThinning.Tori.BinaryStar.Presentation
open scoped EquivariantThinning.Tori.StarData

variable {A K L : Type}
  [Language.binWeights.Structure A] [Fintype K] [Fintype L]

def Represents (A : Type) [Language.binWeights.Structure A] (D : IntegerStar K) : Prop :=
  centreMass A = D.a ∧ torusMass A = D.c ∧ copyMass A = D.c ∧
  ∃ e : K ≃ PositiveLeaf A, ∀ i, BWWeight (e i).val = D.b i

lemma splits_equiv {D : StarData K} {F : StarData L} (e : K ≃ L)
    (a : F.a = D.a) (b : ∀ i, F.b (e i) = D.b i) :
    F.Splits ↔ D.Splits := by
  have t : F.B = D.B := (Fintype.sum_equiv e _ _ (fun i => (b i).symm)).symm
  have q : F.L = D.L := by rw [StarData.L,StarData.L,a]
  have p (U : Finset K) : ∑ j ∈ e.finsetCongr U, F.b j = ∑ j ∈ U, D.b j := by
    rw [Equiv.finsetCongr_apply,Finset.sum_map]
    exact Finset.sum_congr rfl fun _ _ => b _
  unfold StarData.Splits
  rw [e.finsetCongr.symm.exists_congr_left]
  apply exists_congr
  intro U
  rw [Equiv.symm_symm,F.compl,D.compl,t,p,q]

omit [Fintype K] in
lemma Represents.positive {D : IntegerStar K} [Nonempty K] (h : Represents A D) :
    Nonempty (PositiveLeaf A) := by
  obtain ⟨e,_⟩ := h.2.2.2
  exact Nonempty.map e inferInstance

lemma Represents.truth [Finite A] [Nonempty K] {D : IntegerStar K} (h : Represents A D)
    (hc : 1/3 ≤ D.data.c) : Ordinary A ↔ Universal D.data.model.law D.data.model.G := by
  let := Fintype.ofFinite (PositiveLeaf A)
  have ne := h.positive
  obtain ⟨a,c,q,e,b⟩ := h
  have u : 0 < centreMass A := by rw [a]; exact D.ha
  have v : 0 < torusMass A := by rw [c]; exact D.hc
  let W := decoded A u v
  have x : W.a = D.a := a
  have y : W.c = D.c := c
  have z (i) : W.b (e i) = D.b i := b i
  have s : W.den = D.den := by
    rw [IntegerStar.den,IntegerStar.den,x,y,← e.sum_comp W.b]
    simp only [z]
  have cov : 1/3 ≤ W.data.c := by
    rw [IntegerStar.large_iff,s,y]
    exact D.large_iff.mp hc
  have eq : W.data.Splits ↔ D.data.Splits := by
    apply splits_equiv e
    · simp only [IntegerStar.data,s,x]
    · intro i
      simp only [IntegerStar.data,s,z]
  rw [D.data.universal_iff hc,← eq,← W.data.universal_iff cov]
  exact ⟨fun ⟨_,_,_,_,_,g⟩ => g,fun g => ⟨u,v,ne,c.trans q.symm,cov,g⟩⟩

end EquivariantThinning.Tori.BinaryStar.Presentation
