module

public import FieldSharp

@[expose] public section

/-! # Pointwise equivariance of the binary hierarchy -/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S : Type*} [MeasurableSpace S] {m : ℕ}
    {K : Frames I S m} {N : Nest I} {G : Set (S ≃ᵐ S)}
    {e : I ≃ I} {g : I → S ≃ᵐ S} {v w : Views I S m}

def reframe (f : S ≃ᵐ S) : OptFrame S m → OptFrame S m :=
  Sum.map id (fun x => f ∘ x)

structure Preserves (N : Nest I) (K : Frames I S m)
    (G : Set (S ≃ᵐ S)) (e : I ≃ I) (g : I → S ≃ᵐ S) : Prop where
  cell : ∀ i k j, e j ∈ N.cell (e i) k ↔ j ∈ N.cell i k
  localMap : ∀ i, g i ∈ G
  labels : ∀ i P, K.label (reframe (g i) P) = K.label P
  keys : ∀ i P j x, K.key (e i) (reframe (g i) P) (e j) (g j x) = K.key i P j x

structure Tracks (v w : Views I S m) (e : I ≃ I) (g : I → S ≃ᵐ S) : Prop where
  points : ∀ i, targets w (e i) = (targets v i).move (g i)
  size : ∀ i, (w (e i)).2.1 = (v i).2.1
  tuple : ∀ i, (w (e i)).2.2 = reframe (g i) (v i).2.2

lemma Tracks.donors (a : Tracks v w e g) (i) : donor w (e i) ↔ donor v i := by
  change (targets w (e i)).card < (w (e i)).2.1 ↔ (targets v i).card < (v i).2.1
  rw [a.points,a.size,card_move]

lemma Tracks.large (a : Tracks v w e g) (i) : ready w (e i) ↔ ready v i := by
  change m < (w (e i)).2.1 ↔ m < (v i).2.1
  rw [a.size]

namespace Preserves
open Nest

variable (h : Preserves N K G e g) (a : Tracks v w e g)
include h

lemma levels {p q : I → Prop} (eq : ∀ i, q (e i) ↔ p i) (i) :
    N.level q (e i) = N.level p i := by
  unfold level
  apply congrArg seek
  funext k
  apply propext
  constructor
  · rintro ⟨d,hd,qd⟩
    obtain ⟨j,rfl⟩ := e.surjective d
    exact ⟨j,(h.cell i k j).mp hd,(eq _).mp qd⟩
  rintro ⟨j,hj,pj⟩
  exact ⟨e j,(h.cell i k j).mpr hj,(eq _).mpr pj⟩

include a

lemma frames (i k) : N.frame K w (e i) k = e (N.frame K v i k) := by
  apply winner_transport e i (h.cell i k) (fun j _ => a.large j)
  intro j _ _
  rw [a.tuple,h.labels]

lemma keys_at (i j x) :
    coordinates K w (e i) (e j) (g j x) = coordinates K v i j x := by
  rw [coordinates,coordinates,a.tuple,h.keys]

lemma routes {l t : I → ℝ} (eq : ∀ i, t (e i) = l i) (i x) :
    N.route K (w,t) (e i) (g i x) =
      Prod.map e id (N.route K (v,l) i x) := by
  let k := N.level (donor v) i
  have ew := winner_transport e i (h.cell i k) (p := donor v) (q := donor w)
    (s := l) (t := t) (fun j _ => a.donors j) (fun j _ _ => eq j)
  have er := rank_transport e g (h.cell i k) (fun j _ => a.points j)
    (fun j _ => h.keys_at a (N.frame K v i k) j)
    (coordinates K v (N.frame K v i k) i x)
  simp only [route,h.levels a.donors,h.frames a,h.keys_at a,Prod.map_apply,id_eq]
  exact Prod.ext ew (Prod.ext rfl er)

variable [StandardBorelSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

lemma sources (hg : ∀ i, MeasurePreserving (g i) ν ν) (i) (z : Token S) :
    N.source K ν w (e i) (z.1,z.2.move (g i)) = N.source K ν v i z := by
  have r : N.reference K w (e i) = e (N.reference K v i) := by
    rw [reference,reference,h.levels a.large,h.frames a]
  rw [source,source,a.size,r]
  have mk : Measurable (coordinates K w (e (N.reference K v i)) (e i)) :=
    (K.key_meas _ _).comp (measurable_const.prodMk measurable_id)
  simp only [percentile_move ν _ (hg i) _ mk (h.keys_at a (N.reference K v i) i)]

end Preserves

variable [StandardBorelSpace S] {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]

lemma paint_move (a : S ≃ᵐ S) (X : Cloud S) (f h : S → ℝ)
    (q : ∀ x, h (a x) = f x) :
    paint (X.move a) h = (paint X f).move (Marked.liftMove a) := by
  ext z
  obtain ⟨x,u⟩ := z
  obtain ⟨x,rfl⟩ := a.surjective x
  rw [mem_paint]
  simp only [Cloud.move,Finset.mem_map,mem_paint]
  constructor
  · rintro ⟨⟨y,hy,e⟩,rfl⟩
    have e' : y = x := a.injective e
    subst y
    exact ⟨(x,f x),⟨hy,rfl⟩,Prod.ext rfl (q x).symm⟩
  rintro ⟨⟨y,v⟩,⟨hy,hv⟩,he⟩
  change v = f y at hv
  subst v
  have eq : y = x := a.injective (congrArg Prod.fst he)
  subst y
  exact ⟨⟨x,hy,rfl⟩,(congrArg Prod.snd he).symm.trans (q x).symm⟩

def Equivariant (N : Nest I) (K : Frames I S m) (G : Set (S ≃ᵐ S)) (A : Coloring I S) :=
  ∀ e g, Preserves N K G e g → ∀ (X Y : I → Cloud S), (∀ i, Y (e i) = (X i).move (g i)) →
    ∀ i, A Y (e i) = (A X i).move (Marked.liftMove (g i))

theorem color_equiv (N : Nest I) (K : Frames I S m) {F : Cloud S → Cloud S}
    {R : Cloud S → Report S m} (q : Detail ν G m F R)
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) :
    Equivariant N K G (color N K ν R) := by
  intro e g h X Y z i
  let r := compileReports R X
  let t := compileReports R Y
  let v := observed r
  let w := observed t
  let u := emit (N.source K ν) r
  let b := emit (N.source K ν) t
  have eq (j) : t (e j) = carry (g j) (r j) := by
    change R (Y (e j)) = carry (g j) (R (X j))
    rw [z,q.equiv _ (h.localMap j)]
  have a : Tracks v w e g := by
    constructor <;> intro j <;> simp only [targets,w,v,observed,eq,carry,reframe]
  have eb (j) : b (e j) = u j := by
    change N.source K ν w (e j) (t (e j)).2 = N.source K ν v j (r j).2
    rw [eq]
    exact h.sources a (fun k => hG _ (h.localMap k)) j _
  have el (j) : (openSeeds b).1 (e j) = (openSeeds u).1 j := by simp [openSeeds,eb]
  change paint (targets w (e i))
    ((openSeeds b).2 ∘ N.route K (w,(openSeeds b).1) (e i)) =
    (paint (targets v i) ((openSeeds u).2 ∘ N.route K (v,(openSeeds u).1) i)).move _
  rw [a.points]
  apply paint_move
  intro x
  rw [comp_apply,comp_apply,h.routes a el]
  simp [openSeeds,eb]


theorem equivariant_hierarchy [Countable I] [Infinite I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (N : Nest I) (K : Frames I S m)
    (q : AdequateFrames ν K)
    (hG : ∀ g ∈ G, MeasurePreserving g ν ν) (codes : ∀ n, m < n → Nonempty (OrderCode ν G n))
    (hm : 2 ≤ m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (T : CountPlan a b m) :
    ∃ F H A B, BlockSplit ν G a b m F H ∧ MarkedHierarchy N ν ha hb F H A B ∧
      Equivariant N K G A ∧ Equivariant N K G B ∧
      ∀ i k, ExactCell (N.cell i k) (clouds I ν (add_pos ha hb)) a b A B := by
  obtain ⟨F,H,p,⟨_,h⟩,_,d⟩ := prepared_split ν hG codes hm ha hb T
  have r := hierarchy_of_details N K q ha hb p h d
  exact ⟨F,H,_,_,p,r,color_equiv N K h hG,color_equiv N K d hG,r.exact⟩

end Binary
end PoissonGroups
