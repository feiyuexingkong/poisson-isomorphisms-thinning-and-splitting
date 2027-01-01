module

public import CubeDigits

@[expose] public section

/-!
# From fair finite strings to an invariant uniform random variable

The distribution function is squeezed on the unique dyadic interval
containing the threshold. There is no choice of binary expansion at the
endpoints and no ambiguity about null exceptional sets.
-/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace EquivariantThinning
namespace Cube

def left : List Bool → ℝ
  | [] => 0
  | false :: l => left l
  | true :: l => left l + prob l / 2

lemma prob_nonneg (l : List Bool) : 0 ≤ prob l := by unfold prob; positivity

def low (u : ℕ → Bool) (n : ℕ) := left (history u n)
def high (u : ℕ → Bool) (n : ℕ) := low u n + prob (history u n)
def decode (u : ℕ → Bool) := ⨆ n, low u n

lemma low_step (u : ℕ → Bool) (n : ℕ) :
    low u (n+1) = low u n + if u n then ((2:ℝ)⁻¹)^n / 2 else 0 := by
  cases e : u n <;> simp [low,history,e,left,prob,history_length]

lemma low_mono (u : ℕ → Bool) : Monotone (low u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [low_step]
  split <;> linarith [show 0 ≤ ((2:ℝ)⁻¹)^n by positivity]

lemma high_anti (u : ℕ → Bool) : Antitone (high u) := by
  apply antitone_nat_of_succ_le
  intro n
  simp only [high,low_step,prob,history_length,pow_succ]
  split <;> linarith [show 0 ≤ ((2:ℝ)⁻¹)^n by positivity]

lemma low_high (u : ℕ → Bool) (m n : ℕ) : low u m ≤ high u n := by
  have h (k : ℕ) : low u k ≤ high u k := le_add_of_nonneg_right (prob_nonneg _)
  rcases le_total m n with h'|h'
  · exact (low_mono u h').trans (h n)
  · exact (h m).trans (high_anti u h')

lemma decode_bounds (u : ℕ → Bool) (n : ℕ) :
    low u n ≤ decode u ∧ decode u ≤ high u n := by
  refine ⟨le_ciSup ?_ n,ciSup_le (fun m => low_high u m n)⟩
  exact ⟨high u 0,by rintro _ ⟨m,rfl⟩; exact low_high u m 0⟩

lemma decode_unit (u : ℕ → Bool) : 0 ≤ decode u ∧ decode u ≤ 1 := by
  simpa [high,low,history,prob,left] using decode_bounds u 0

lemma decode_prefix {u : ℕ → Bool} {l : List Bool} (e : history u l.length = l) :
    left l ≤ decode u ∧ decode u ≤ left l + prob l := by
  simpa only [high,low,e] using decode_bounds u l.length


lemma decode_meas : Measurable decode := by
  have h (n : ℕ) : Measurable (fun u => low u n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      simp only [low_step]
      exact ih.add (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)
        measurable_const measurable_const)
  exact Measurable.iSup h

section
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {u : Ω → ℕ → Bool}

def start (u : Ω → ℕ → Bool) (l : List Bool) :=
  {x | history (u x) l.length = l}

omit [MeasurableSpace Ω] in
lemma mem_cons {b : Bool} {l : List Bool} {x : Ω} :
    x ∈ start u (b :: l) ↔ u x l.length = b ∧ x ∈ start u l := by
  simp only [start,mem_ofPred_eq,List.length_cons,history,List.cons.injEq]

lemma start_meas (hu : Measurable u) (l : List Bool) : MeasurableSet (start u l) := by
  induction l with
  | nil =>
    have eq : start u [] = univ := by ext x; simp [start,history]
    rw [eq]
    exact MeasurableSet.univ
  | cons b l ih =>
    have eq : start u (b :: l) = {x | u x l.length = b} ∩ start u l :=
      Set.ext fun _ => mem_cons
    rw [eq]
    exact (measurableSet_eq_fun ((measurable_pi_apply _).comp hu) measurable_const).inter ih

def below (u : Ω → ℕ → Bool) (t : ℝ) := {x | decode (u x) ≤ t}

def mass (ν : Measure Ω) (u : Ω → ℕ → Bool) (l : List Bool) (t : ℝ) :=
  ν.real (start u l ∩ below u t)

omit [IsProbabilityMeasure ν] in
lemma mass_low {t : ℝ} {l : List Bool} (lt : t < left l + prob l / 2) :
    mass ν u l t = mass ν u (false :: l) t := by
  have eq : start u l ∩ below u t = start u (false :: l) ∩ below u t := by
    ext x
    simp only [mem_inter_iff,mem_cons]
    refine ⟨fun h => ⟨⟨?_,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    apply Bool.eq_false_iff.mpr
    intro e
    have hx : x ∈ start u (true :: l) := mem_cons.mpr ⟨e,h.1⟩
    exact not_le.mpr lt ((decode_prefix (u := u x) (l := true :: l) hx).1.trans h.2)
  exact congrArg ν.real eq

lemma mass_high (hu : Measurable u) (fair : ∀ l, ν.real (start u l) = prob l)
    {t : ℝ} {l : List Bool} (ge : left l + prob l / 2 ≤ t) :
    mass ν u l t = prob l / 2 + mass ν u (true :: l) t := by
  have eq : start u l ∩ below u t =
      start u (false :: l) ∪ (start u (true :: l) ∩ below u t) := by
    ext x
    constructor
    · rintro ⟨hx,bx⟩
      cases e : u x l.length
      · exact Or.inl (mem_cons.mpr ⟨e,hx⟩)
      · exact Or.inr ⟨mem_cons.mpr ⟨e,hx⟩,bx⟩
    · rintro (h|⟨h,b⟩)
      · have upper := (decode_prefix (u := u x) (l := false :: l) h).2
        rw [left,prob_cons] at upper
        exact ⟨(mem_cons.mp h).2,upper.trans ge⟩
      · exact ⟨(mem_cons.mp h).2,b⟩
  have dj : Disjoint (start u (false :: l)) (start u (true :: l) ∩ below u t) := by
    apply disjoint_left.mpr
    intro x a b
    exact Bool.false_ne_true ((mem_cons.mp a).1.symm.trans (mem_cons.mp b.1).1)
  unfold mass
  rw [eq,measureReal_union' dj (start_meas hu _),fair,prob_cons]


lemma mass_bound (hu : Measurable u) (fair : ∀ l, ν.real (start u l) = prob l)
    (t : ℝ) (n : ℕ) (l : List Bool) (a : left l ≤ t) (b : t ≤ left l + prob l) :
    |mass ν u l t - (t - left l)| ≤ prob l * ((2:ℝ)⁻¹)^n := by
  induction n generalizing l with
  | zero =>
    have m : 0 ≤ mass ν u l t := measureReal_nonneg
    have M : mass ν u l t ≤ prob l :=
      (measureReal_mono (μ := ν) inter_subset_left).trans (fair l).le
    rw [pow_zero,mul_one,abs_le]
    constructor <;> linarith
  | succ n ih =>
    rcases lt_or_ge t (left l + prob l / 2) with lt|ge
    · have h := ih (false :: l) a (by rw [left,prob_cons]; exact lt.le)
      rw [left,prob_cons] at h
      rw [mass_low lt,pow_succ]
      linarith
    · have h := ih (true :: l) ge (by rw [left,prob_cons]; linarith)
      rw [left,prob_cons] at h
      rw [mass_high hu fair ge,pow_succ,
        show prob l / 2 + mass ν u (true :: l) t - (t - left l) =
          mass ν u (true :: l) t - (t - (left l + prob l / 2)) by ring]
      linarith

theorem decode_dist (hu : Measurable u) (fair : ∀ l, ν.real (start u l) = prob l)
    (t : ℝ) (a : 0 ≤ t) (b : t ≤ 1) : ν.real (below u t) = t := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
  have bound (n : ℕ) : |ν.real (below u t) - t| ≤ ((2:ℝ)⁻¹)^n := by
    have h := mass_bound hu fair t n [] a (by simpa [left,prob] using b)
    have e : start u [] = univ := by ext x; simp [start,history]
    simpa [mass,e,prob,left] using h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto lim (Eventually.of_forall bound)))

lemma uniform_diffuse {z : Ω → ℝ} (mz : Measurable z)
    (hz : ∀ x, 0 ≤ z x ∧ z x ≤ 1)
    (dist : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ν.real {x | z x ≤ t} = t) (t : ℝ) :
    ∀ᵐ x ∂ν, z x ≠ t := by
  by_cases hit : ∃ x, z x = t
  · have unit : 0 ≤ t ∧ t ≤ 1 := by obtain ⟨x,rfl⟩ := hit; exact hz x
    let A := {x | z x = t}
    have top (s : ℝ) (ls : s < t) : ν.real A + s ≤ t := by
      by_cases pos : 0 ≤ s
      · have dis : Disjoint A {x | z x ≤ s} :=
          disjoint_left.mpr (fun x (h : z x = t) (h' : z x ≤ s) => ls.not_ge (h ▸ h'))
        have sub : A ∪ {x | z x ≤ s} ⊆ {x | z x ≤ t} := by
          rintro x (h|h)
          · exact le_of_eq h
          · exact le_trans h ls.le
        have bound := measureReal_mono (μ := ν) sub
        rw [measureReal_union dis (measurableSet_le mz measurable_const),
          dist _ pos (ls.le.trans unit.2),dist t unit.1 unit.2] at bound
        exact bound
      · have sub : A ⊆ {x | z x ≤ t} := fun _ h => le_of_eq h
        have bound := measureReal_mono (μ := ν) sub
        rw [dist t unit.1 unit.2] at bound
        linarith
    have zero : ν.real A = 0 := by
      by_contra he
      have p : 0 < ν.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm he)
      linarith [top (t - ν.real A / 2) (by linarith)]
    simpa [ae_iff,A] using (measureReal_eq_zero_iff (measure_ne_top ν A)).mp zero
  · exact ae_of_all _ (fun x h => hit ⟨x,h⟩)

end


variable {I S : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace S]
variable {μ : I → Measure S} [∀ i, IsProbabilityMeasure (μ i)]
variable {G : Set (S ≃ᵐ S)}

def UniformCode (μ : I → Measure S) (G : Set (S ≃ᵐ S)) (U : (I → S) → ℝ) :=
  Measurable U ∧ Invariant G U ∧ (∀ x, 0 ≤ U x ∧ U x ≤ 1) ∧
  ∀ i, ∀ᵐ x ∂Measure.pi μ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    (Measure.pi μ).real {y | U (firstFresh i (x,y)) ≤ t} = t

theorem uniform_of_fair {u : (I → S) → ℕ → Bool} (h : Fair μ G u) :
    UniformCode μ G (decode ∘ u) := by
  refine ⟨decode_meas.comp h.1,?_,fun _ => decode_unit _,?_⟩
  · intro g hg x
    exact congrArg decode (h.2.1 g hg x)
  intro i
  filter_upwards [h.2.2 i] with x hx
  have m : Measurable (fun y => u (firstFresh i (x,y))) :=
    h.1.comp ((mp_firstFresh μ i).measurable.comp measurable_prodMk_left)
  exact decode_dist m hx

theorem diffuse_of_uniform {U : (I → S) → ℝ} (h : UniformCode μ G U) : DiffuseCode μ U := by
  intro i
  filter_upwards [h.2.2.2 i] with x hx
  have m : Measurable (fun y => U (firstFresh i (x,y))) :=
    h.1.comp ((mp_firstFresh μ i).measurable.comp measurable_prodMk_left)
  exact uniform_diffuse m (fun _ => h.2.2.1 _) hx

/-- Full three-way equivalence for a finite product with arbitrary coordinate laws. -/
theorem invariant_cut_theorem [Nonempty I]
    (hG : ∀ g ∈ G, ∀ i, MeasurePreserving g (μ i) (μ i)) :
    ((∃ z, Measurable z ∧ Invariant G z ∧ DiffuseCode μ z) ↔ Cuts μ G) ∧
    (Cuts μ G ↔ ∃ U, UniformCode μ G U) := by
  refine ⟨(cuts_iff_code hG).symm,?_,?_⟩
  · intro hc
    obtain ⟨u,hu⟩ := fair_of_cuts hc
    exact ⟨_,uniform_of_fair hu⟩
  · rintro ⟨U,hU⟩
    exact cuts_of_code hG hU.1 (diffuse_of_uniform hU) hU.2.1

end Cube
end EquivariantThinning
