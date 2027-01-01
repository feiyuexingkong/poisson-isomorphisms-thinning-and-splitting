module

public import MarkedFieldLaw

@[expose] public section

/-!
# Transport through changing charts

A symmetry of every coset partition induces one permutation of the
base sites. The local maps include the exact change of representative.
Both the original positions and the clipped marked coordinates commute
with these changes on every input.
-/

open MeasureTheory MeasurableSpace Set Filter Function TopologicalSpace IIDCloud
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal Pointwise

noncomputable section
namespace PoissonGroups

namespace Tower
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

structure Motion (U : Tower G) (T : G → G) where
  bij : Bijective T
  stable : ∀ k x y, (U.chain k).index (T x) = (U.chain k).index (T y) ↔
      (U.chain k).index x = (U.chain k).index y
  lin : U.base.H ≃ᵐ U.base.H
  mul : ∀ (x : G) (z : U.base.H), T (x * z.val) = T x * (lin z).val

namespace Motion

variable {U : Tower G} {T : G → G} (h : U.Motion T)

def onIndex (i : U.Site) := U.base.index (T (U.base.rep i))

include h in
lemma index_apply (x : G) : onIndex (U := U) (T := T) (U.base.index x) =
    U.base.index (T x) :=
  (h.stable 0 _ _).mpr (U.base.index_rep _)

def perm : Equiv.Perm U.Site := Equiv.ofBijective (onIndex (U := U) (T := T)) (by
  constructor
  · intro i j eq
    have e := (h.stable 0 _ _).mp eq
    exact (U.base.index_rep _).symm.trans (e.trans (U.base.index_rep _))
  intro i
  obtain ⟨x,hx⟩ := h.bij.surjective (U.base.rep i)
  exact ⟨U.base.index x,(h.index_apply x).trans (by rw [hx,U.base.index_rep])⟩)

lemma representative (i : U.Site) :
    U.base.index (U.base.rep (h.perm i)) = U.base.index (T (U.base.rep i)) :=
  U.base.index_rep (h.perm i)

lemma cells [IsTopologicalGroup G] (i : U.Site) (k : ℕ) (j : U.Site) :
    h.perm j ∈ U.nest.cell (h.perm i) k ↔ j ∈ U.nest.cell i k := by
  change h.perm j ∈ U.cell (h.perm i) k ↔ j ∈ U.cell i k
  rw [U.mem_cell,U.mem_cell,U.class_of_base (h.representative i),
    U.class_of_base (h.representative j),h.stable]

def offset (i : U.Site) : U.base.H :=
  (U.base.in_range (h.representative i)).choose

lemma origin (i : U.Site) :
    U.base.place (h.perm i) (h.offset i) = T (U.base.rep i) :=
  (U.base.in_range (h.representative i)).choose_spec

variable [IsTopologicalGroup G] [BorelSpace G]

def coord (i : U.Site) : U.base.H ≃ᵐ U.base.H :=
  h.lin.trans (MeasurableEquiv.mulLeft (h.offset i))

lemma at_point (i : U.Site) (x : U.base.H) :
    U.base.place (h.perm i) (h.coord i x) = T (U.base.place i x) := by
  change U.base.rep _ * ((h.offset i * h.lin x : U.base.H) : G) = T (U.base.rep i * x.val)
  rw [Subgroup.coe_mul,← mul_assoc,h.mul]
  exact congrArg (· * (h.lin x).val) (h.origin i)

lemma read (X Y : Config G) (eq : Y.pts = T '' X.pts) (i : U.Site) :
    U.base.unroll Y (h.perm i) = (U.base.unroll X i).move (h.coord i) := by
  ext y
  obtain ⟨x,rfl⟩ := (h.coord i).surjective y
  rw [Block.unroll,Block.unroll,Block.mem_read]
  change U.base.place (h.perm i) (h.coord i x) ∈ Y.pts ↔ _
  rw [h.at_point,eq,h.bij.injective.mem_set_image]
  simp only [Cloud.move,Finset.mem_map]
  constructor
  · exact fun hx => ⟨x,(U.base.mem_read _ _ _).mpr hx,rfl⟩
  rintro ⟨z,hz,e⟩
  have ex := (h.coord i).injective (show h.coord i z = h.coord i x from e)
  subst z
  exact (U.base.mem_read _ _ _).mp hz

lemma sewn (X Y : U.base.MarkField)
    (eq : ∀ i, Y (h.perm i) = (X i).move (Marked.liftMove (h.coord i))) :
    (U.base.sew Y).pts = Prod.map T (id : ℝ → ℝ) '' (U.base.sew X).pts := by
  have e (i : U.Site) (x : U.base.H) (u : ℝ) :
      (T (U.base.place i x),u) ∈ (U.base.sew Y).pts ↔
      (U.base.place i x,u) ∈ (U.base.sew X).pts := by
    rw [← h.at_point,Block.mem_sew,Block.mem_sew,eq]
    apply exists_congr
    intro v
    apply and_congr_left
    intro _
    simp only [Cloud.move,Finset.mem_map]
    constructor
    · rintro ⟨z,hz,he⟩
      have r : z = (x,v) := (Marked.liftMove (h.coord i)).injective he
      exact r ▸ hz
    exact fun hx => ⟨(x,v),hx,rfl⟩
  ext ⟨z,u⟩
  obtain ⟨x,rfl⟩ := h.bij.surjective z
  obtain ⟨y,hy⟩ := U.base.placed x
  have he := e (U.base.index x) y u
  rw [hy] at he
  rw [he]
  constructor
  · exact fun h => ⟨(x,u),h,rfl⟩
  rintro ⟨⟨a,b⟩,ha,hab⟩
  change (T a,b) = (T x,u) at hab
  obtain ⟨q,rfl⟩ := Prod.mk.inj hab
  exact (h.bij.injective q) ▸ ha

end Motion

def translation (U : Tower G) (t : G) : Motion U (t * ·) where
  bij := (Equiv.mulLeft t).bijective
  stable k x y := (U.chain k).translate_class t x y
  lin := MeasurableEquiv.refl _
  mul x z := (mul_assoc t x z.val).symm

end Tower
end PoissonGroups
