module

public import ThreePlan
public import MarkTuple

@[expose] public section

/-!
# Three consecutive segments of an ordered sample

The unmarked sample receives the first segment. The next two carry
marks, generated separately from the same auxiliary uniform seed.
The positions partition the entire input with no repetition.
-/

open MeasureTheory Set Function Filter IIDCloud
open UniversalPoisson.Codes
noncomputable section
namespace PoissonGroups
namespace Three

abbrev Output (S : Type*) := Cloud S × Cloud (S × ℝ) × Cloud (S × ℝ)

variable {S : Type*} {n i j k : ℕ} {p : Cell}

def UniqueMarks (C : Cloud (S × ℝ)) : Prop :=
  ∀ y ∈ C.pts, ∀ z ∈ C.pts, y.1 = z.1 → y = z

def Partition (X : Cloud S) (Y : Output S) : Prop :=
  UniqueMarks Y.2.1 ∧ UniqueMarks Y.2.2 ∧
  ∀ z, (z ∈ X.pts ↔ z ∈ Y.1.pts ∨ z ∈ (Marked.erase Y.2.1).pts ∨
      z ∈ (Marked.erase Y.2.2).pts) ∧
    (z ∈ Y.1.pts → z ∉ (Marked.erase Y.2.1).pts ∧ z ∉ (Marked.erase Y.2.2).pts) ∧
    (z ∈ (Marked.erase Y.2.1).pts → z ∉ (Marked.erase Y.2.2).pts)

def intact (x : Tuple S n) : Output S := (sample x,∅,∅)

lemma partition_intact (x : Tuple S n) : Partition (sample x) (intact x) := by
  simp [Partition,UniqueMarks,intact]

lemma unique_marks {x : Tuple S n} (hx : Injective x) (u : ℝ) :
    UniqueMarks (sample (Marked.attach (x,u))) := by
  have inj : Injective (Marked.attach (x,u)) :=
    fun _ _ e => hx (congrArg Prod.fst e)
  intro y hy z hz he
  obtain ⟨i,rfl⟩ := (mem_sample inj).mp hy
  obtain ⟨j,rfl⟩ := (mem_sample inj).mp hz
  exact congrArg _ (hx he)

def port (offset width n : ℕ) (h : offset + width ≤ n) : Port width n :=
  ⟨fun k => ⟨offset + k.val,by omega⟩,fun _ _ e => Fin.ext
    (Nat.add_left_cancel (congrArg Fin.val e))⟩

def onePort (h : total p = n) : Port (first p) n :=
  port 0 _ _ (by unfold first; unfold total at h; omega)
def twoPort (h : total p = n) : Port (second p) n :=
  port p.1 _ _ (by unfold second; unfold total at h; omega)
def threePort (h : total p = n) : Port (third p) n :=
  port (p.1+p.2.1) _ _ (by unfold third; unfold total at h; omega)

def assignment (h : total p = n) (x : Tuple S n) (u : ℝ) : Output S :=
  (sample (x ∘ onePort h),sample (Marked.attach (x ∘ twoPort h,u)),
    sample (Marked.attach (x ∘ threePort h,u)))

lemma mem_port {x : Tuple S n} (hx : Injective x) (h : i+j ≤ n) (a : Fin n) :
    x a ∈ (sample (x ∘ port i j n h)).pts ↔ i ≤ a.val ∧ a.val < i+j := by
  rw [mem_sample (hx.comp (port _ _ _ h).injective)]
  constructor
  · rintro ⟨b,he⟩
    have e : i+b.val = a.val := congrArg Fin.val (hx he)
    omega
  intro ha
  exact ⟨⟨a.val-i,by omega⟩,congrArg x (Fin.ext (show i+(a.val-i) = a.val by omega))⟩

lemma partition_assignment (h : total p = n) {x : Tuple S n} (hx : Injective x) (u : ℝ) :
    Partition (sample x) (assignment h x u) := by
  have hy := hx.comp (twoPort h).injective
  have hz := hx.comp (threePort h).injective
  refine ⟨unique_marks hy _,unique_marks hz _,?_⟩
  intro y
  simp only [assignment,Marked.erase_attach hy,Marked.erase_attach hz]
  by_cases mem : y ∈ (sample x).pts
  · obtain ⟨a,rfl⟩ := (mem_sample hx).mp mem
    unfold onePort twoPort threePort
    rw [mem_port hx,mem_port hx,mem_port hx]
    simp [mem,first,second,third]
    unfold total at h
    omega
  have no (l) (e : Port l n) : y ∉ (sample (x ∘ e)).pts := by
    intro he
    obtain ⟨b,rfl⟩ := (mem_sample (hx.comp e.injective)).mp he
    exact mem ((mem_sample hx).mpr ⟨e b,rfl⟩)
  simp [mem,no]

variable [MeasurableSpace S]

def transport (g : S ≃ᵐ S) (Y : Output S) : Output S :=
  (Y.1.move g,Y.2.1.move (Marked.liftMove g),Y.2.2.move (Marked.liftMove g))

lemma assignment_move (g : S ≃ᵐ S) (h : total p = n) (x : Tuple S n) (u : ℝ) :
    assignment h (g ∘ x) u = transport g (assignment h x u) := by
  simp only [assignment,transport,Function.comp_assoc,move_sample,Marked.attach_move]

lemma intact_move (g : S ≃ᵐ S) (x : Tuple S n) :
    intact (g ∘ x) = transport g (intact x) := by
  simp [intact,transport,move_sample]

lemma assignment_meas [StandardBorelSpace S] (h : total p = n)
    {u : Tuple S n → ℝ} (mu : Measurable u) :
    Measurable (fun x => assignment h x (u x)) :=
  (measurable_sample.comp (proj_meas _)).prodMk
    ((measurable_sample.comp (Marked.measurable_attach.comp ((proj_meas _).prodMk mu))).prodMk
      (measurable_sample.comp (Marked.measurable_attach.comp ((proj_meas _).prodMk mu))))

lemma intact_meas [MeasurableEq S] : Measurable (intact (S := S) (n := n)) :=
  measurable_sample.prodMk measurable_const

end Three
end PoissonGroups
