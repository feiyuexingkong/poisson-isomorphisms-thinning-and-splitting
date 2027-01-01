module

public import SeedCode

@[expose] public section

/-! # Refreshing one unobserved entry chosen from the tags -/
open MeasureTheory Set Filter Function IIDCloud PoissonGroups EquivariantThinning.Cube
open UniversalPoisson.Codes
noncomputable section
namespace FinitePoissonSplitting
namespace Roles


section
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I]
    {μ : Measure X} {ν : Measure Y}

lemma by_index {f : I → X → Y} (mf : ∀ i, Measurable (f i))
    {s : X → I} (ms : Measurable s) : Measurable (fun x => f (s x) x) :=
  (measurable_from_prod_countable_left (f := fun p : X × I => f p.2 p.1) mf).comp
    (measurable_id.prodMk ms)

lemma mp_select {f : I → X → Y} (mp : ∀ i, MeasurePreserving (f i) μ ν)
    {s : Y → I} (ms : Measurable s) {t : X → I} (mt : Measurable t)
    (same : ∀ i x, s (f i x) = t x) :
    MeasurePreserving (fun x => f (t x) x) μ ν := by
  have m := by_index (fun i => (mp i).measurable) mt
  refine ⟨m,?_⟩
  ext A hA
  let B (i : I) := A ∩ s ⁻¹' {i}
  have mb (i) : MeasurableSet (B i) := hA.inter (ms (measurableSet_singleton _))
  have db : Pairwise (Function.onFun Disjoint B) := by
    intro i j ij
    exact disjoint_left.mpr fun _ a b => ij (a.2.symm.trans b.2)
  have e : ⋃ i, B i = A := by
    ext y
    exact ⟨fun hy => (mem_iUnion.mp hy).choose_spec.1,fun hy => mem_iUnion.mpr ⟨s y,hy,rfl⟩⟩
  rw [← e,measure_iUnion db mb,measure_iUnion db mb]
  refine tsum_congr fun i => ?_
  rw [Measure.map_apply m (mb i),← (mp i).measure_preimage (mb i).nullMeasurableSet]
  congr 1
  ext x
  simp only [B,mem_preimage,mem_inter_iff,mem_singleton_iff,same]
  by_cases h : t x = i <;> simp [h]

end

variable {n : ℕ}

abbrev Address (n : ℕ) := Fin n × Key
abbrev Tags (n : ℕ) := Fin n → ℝ

def tags (x : Tuple Seed n) : Tags n := fun i => x i (0,0,0)
def tick (s : Seed) (k : Key) := s (k.1+1,k.2)
def put (x : Tuple Seed n) (a : Address n) (v : ℝ) : Tuple Seed n :=
  fun i k => if i = a.1 ∧ k = (a.2.1+1,a.2.2) then v else x i k

lemma tags_meas : Measurable (tags (n := n)) :=
  Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply i)

@[simp] lemma tags_put (x : Tuple Seed n) (a : Address n) (v : ℝ) :
    tags (put x a v) = tags x := by
  funext i
  simp [tags,put]

lemma put_ne {i : Fin n} {a : Address n} (h : i ≠ a.1) (x : Tuple Seed n) (v : ℝ) :
    put x a v i = x i := by
  funext k
  simp [put,h]

lemma tick_put (x : Tuple Seed n) (a : Address n) (v : ℝ) (i : Fin n) (k : Key) :
    tick (put x a v i) k = if i = a.1 ∧ k = a.2 then v else tick (x i) k := by
  rcases a with ⟨j,l,kl⟩
  rcases k with ⟨b,kb⟩
  simp [put,tick]

def fresh (a : Address n) (y : Tuple Seed n) := tick (y a.1) a.2

lemma mp_fresh (a : Address n) : MeasurePreserving (fresh a) (iid bank n) unitLaw :=
  (bank_eval (a.2.1+1,a.2.2)).comp (measurePreserving_eval (fun _ => bank) a.1)

lemma mp_put (a : Address n) :
    MeasurePreserving (fun p : Tuple Seed n × Tuple Seed n => put p.1 a (fresh a p.2))
      ((iid bank n).prod (iid bank n)) (iid bank n) := by
  let g (i : Fin n) (k : Key) : ℝ × ℝ → ℝ :=
    if i = a.1 ∧ k = (a.2.1+1,a.2.2) then Prod.snd else Prod.fst
  have mg (i k) : MeasurePreserving (g i k) (unitLaw.prod unitLaw) unitLaw := by
    unfold g
    split
    · exact measurePreserving_snd
    · exact measurePreserving_fst
  let f (i : Fin n) (p : Seed × Seed) := fun k => g i k (p.1 k,p.2 k)
  have mf (i) : MeasurePreserving (f i) (bank.prod bank) bank := mp_combine (mg i)
  have h := mp_combine mf
  simp only [Measure.infinitePi_eq_pi] at h
  have e : (fun p : Tuple Seed n × Tuple Seed n => put p.1 a (fresh a p.2)) =
      fun p => fun i => f i (p.1 i, p.2 i) := by
    funext p i k
    simp only [put,f,g]
    split
    · next h => rw [h.1,h.2]; rfl
    · rfl
  rw [e]
  exact h

theorem mp_refresh {s : Tags n → Address n} (ms : Measurable s) :
    MeasurePreserving (fun p : Tuple Seed n × Tuple Seed n =>
      put p.1 (s (tags p.1)) (fresh (s (tags p.1)) p.2))
      ((iid bank n).prod (iid bank n)) (iid bank n) :=
  mp_select mp_put (ms.comp tags_meas) ((ms.comp tags_meas).comp measurable_fst)
    (fun _ _ => by simp)

end Roles
end FinitePoissonSplitting
