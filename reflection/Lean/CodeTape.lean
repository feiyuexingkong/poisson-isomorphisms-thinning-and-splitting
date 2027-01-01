module

public import CodeDirection
public import CodeCompression

@[expose] public section

/-! # A radius one two-sided code, preserving every individual length -/
open MeasureTheory Set Filter Function
open scoped ENNReal
noncomputable section
namespace RenewalSymmetry.Segment

variable {E : Type*} [MeasurableSpace E]


open RenewalSymmetry.Palm.Line UniversalPoisson.Codes

namespace Compression

variable {μ : Measure E} {s : E → ℝ} {φ : E → E}
variable (c : Compression μ s)

def pack (v : E) := (s v,c.write v)
def zip (φ : E → E) (x : Series E) : Series (ℝ × ℝ) := c.pack ∘ orient s φ x
def unzip (φ : E → E) (y : Series (ℝ × ℝ)) := orient s φ (c.read ∘ y)

lemma pack_meas : Measurable c.pack := c.store.measurable

lemma zip_meas (ms : Measurable s) (mf : Measurable φ) : Measurable (c.zip φ) :=
  measurable_pi_iff.mpr fun i => c.pack_meas.comp
    ((measurable_pi_apply i).comp (orient_meas ms mf))

lemma unzip_meas (ms : Measurable s) (mf : Measurable φ) : Measurable (c.unzip φ) :=
  (orient_meas ms mf).comp (measurable_pi_iff.mpr fun i =>
    c.recover.measurable.comp (measurable_pi_apply i))

lemma zip_roll (φ : E → E) (x : Series E) (n : ℤ) :
    c.zip φ (roll n x) = roll n (c.zip φ x) := by
  rw [zip,orient_roll]
  rfl

lemma unzip_roll (φ : E → E) (x : Series (ℝ × ℝ)) (n : ℤ) :
    c.unzip φ (roll n x) = roll n (c.unzip φ x) :=
  orient_roll s φ (c.read ∘ x) n

lemma zip_len (h : ∀ a, s (φ a) = s a) (x : Series E) (i : ℤ) :
    (c.zip φ x i).1 = s (x i) := orient_len h x i

lemma zip_mirror (h : ∀ a, s (φ a) = s a) (inv : Involutive φ)
    {x : Series E} (d : Untied s x) :
    c.zip φ (mirror φ x) = mirror id (c.zip φ x) := by
  rw [zip,orient_mirror h inv d]
  rfl

lemma unzip_mirror (h : ∀ a, s (φ a) = s a) (inv : Involutive φ)
    {y : Series (ℝ × ℝ)} (d : Untied s (c.read ∘ y)) :
    c.unzip φ (mirror id y) = mirror φ (c.unzip φ y) :=
  mirror_orient h inv d

/-- Locality on arbitrary inputs, in both directions. -/
lemma zip_local (φ : E → E) {x y : Series E} {i : ℤ} (l : x (i-1) = y (i-1))
    (m : x i = y i) (r : x (i+1) = y (i+1)) : c.zip φ x i = c.zip φ y i := by
  simp only [zip,comp_apply,orient,lookRight,l,m,r]
  rfl

lemma unzip_local (φ : E → E) {x y : Series (ℝ × ℝ)} {i : ℤ}
    (l : x (i-1) = y (i-1)) (m : x i = y i) (r : x (i+1) = y (i+1)) :
    c.unzip φ x i = c.unzip φ y i := by
  simp only [unzip,orient,lookRight,comp_apply,l,m,r]
  rfl

variable [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem zip_iid (ms : Measurable s) (mf : MeasurePreserving φ μ μ)
    (h : ∀ a, s (φ a) = s a) (e : μ.map s = ν) :
    MeasurePreserving (c.zip φ) (iid ℤ μ) (iid ℤ (ν.prod unitLaw)) := by
  have p : MeasurePreserving c.pack μ (ν.prod unitLaw) := by
    rw [← e]
    exact c.store
  exact (iid_wise (fun _ => c.pack) fun _ => p).comp (orient_law ms mf h)

theorem unzip_iid (ms : Measurable s) (mf : MeasurePreserving φ μ μ)
    (h : ∀ a, s (φ a) = s a) (e : μ.map s = ν) :
    MeasurePreserving (c.unzip φ) (iid ℤ (ν.prod unitLaw)) (iid ℤ μ) := by
  have p : MeasurePreserving c.read (ν.prod unitLaw) μ := by
    rw [← e]
    exact c.recover
  exact (orient_law ms mf h).comp (iid_wise (fun _ => c.read) fun _ => p)

end Compression

end RenewalSymmetry.Segment
