module

public import SeedColor

@[expose] public section

/-!
# Exact locality when both colors are present

The reference search of each small donor terminates no later than the
request that uses it. Filling all sites outside the observing cell
with arbitrary data does not affect any of the answered requests.
-/

open MeasureTheory Set Filter Function IIDCloud EquivariantThinning.Cube
open UniversalPoisson.Codes FinitePoissonSplitting
open scoped ENNReal

noncomputable section
namespace PoissonGroups
namespace Binary

variable {I S : Type*} {m : ℕ}

lemma winner_mem {C : Finset I} {i : I} (hi : i ∈ C)
    (p : I → Prop) (s : I → ℝ) : winner i C p s ∈ C := by
  unfold winner
  split
  · next h => exact h.choose_spec.1
  exact hi

namespace Nest

variable (N : Nest I) {i j : I} {k : ℕ} {p q : I → Prop}

lemma level_same (hp : ∃ d ∈ N.cell i k, p d)
    (e : ∀ d ∈ N.cell i k, p d ↔ q d) :
    N.level p i = N.level q i := by
  refine seek_agree hp ?_
  intro l hl
  constructor
  · rintro ⟨d,hd,dp⟩
    exact ⟨d,hd,(e d (N.mono i hl hd)).mp dp⟩
  rintro ⟨d,hd,dq⟩
  exact ⟨d,hd,(e d (N.mono i hl hd)).mpr dq⟩

variable [MeasurableSpace S] (K : Frames I S m) {v w : Views I S m}

lemma frame_same (e : ∀ d ∈ N.cell i k, v d = w d) :
    N.frame K v i k = N.frame K w i k := by
  apply winner_agree
  · intro d hd
    simp only [ready,e d hd]
  intro d hd _
  rw [e d hd]

lemma local_key (hp : ∃ d ∈ N.cell i k, ready v d)
    (e : ∀ d ∈ N.cell i k, v d = w d) :
    coordinates K v (N.reference K v i) = coordinates K w (N.reference K w i) := by
  obtain ⟨d,hd,pd⟩ := hp
  have l : N.level (ready v) i = N.level (ready w) i :=
    N.level_same (k := k) ⟨d,hd,pd⟩ (fun r hr => by rw [ready,ready,e r hr])
  have sub := N.mono i (N.early hd pd)
  have eq := N.frame_same K (fun r hr => e r (sub hr))
  have mem : N.frame K v i (N.level (ready v) i) ∈ N.cell i k :=
    sub (winner_mem (N.self _ _) (ready v) (fun j => K.label (v j).2.2))
  rw [reference,reference,← l,← eq,coordinates,coordinates,e _ mem]

lemma route_same {l t : I → ℝ} (hp : ∃ d ∈ N.cell i k, donor v d)
    (e : ∀ d ∈ N.cell i k, v d = w d) (a : ∀ d ∈ N.cell i k, l d = t d) (x : S) :
    N.route K (v,l) i x = N.route K (w,t) i x ∧
    (N.route K (v,l) i x).1 ∈ N.cell i k := by
  obtain ⟨d,hd,pd⟩ := hp
  have l0 : N.level (donor v) i = N.level (donor w) i :=
    N.level_same (k := k) ⟨d,hd,pd⟩ (fun r hr => by simp only [donor,e r hr])
  have sub := N.mono i (N.early hd pd)
  let C := N.cell i (N.level (donor v) i)
  have ew : winner i C (donor v) l = winner i C (donor w) t :=
    winner_agree i (fun r hr => by simp only [donor,e r (sub hr)]) (fun r hr _ => a r (sub hr))
  have eq := N.frame_same K (fun r hr => e r (sub hr))
  have mem : N.frame K v i (N.level (donor v) i) ∈ N.cell i k :=
    sub (winner_mem (N.self _ _) _ _)
  have hkey : coordinates K v (N.frame K v i (N.level (donor v) i)) =
      coordinates K w (N.frame K w i (N.level (donor v) i)) := by
    rw [← eq,coordinates,coordinates,e _ mem]
  refine ⟨?_,sub (winner_mem (N.self _ _) (donor v) l)⟩
  simp only [route,← l0,hkey]
  rw [show winner i (N.cell i (N.level (donor v) i)) (donor v) l = _ from ew]
  apply congrArg
  apply congrArg
  apply Finset.sum_congr rfl
  intro r hr
  simp only [targets,e r (sub hr)]

variable [StandardBorelSpace S] (ν : Measure S)

lemma output_local {r s : Reports I S m}
    (e : ∀ d ∈ N.cell i k, r d = s d)
    (hp : ∃ d ∈ N.cell i k, donor (observed r) d)
    (fr : ∃ d ∈ N.cell i k, ready (observed r) d) :
    output (N.route K) (N.source K ν) r i = output (N.route K) (N.source K ν) s i := by
  have h (d) (hd : d ∈ N.cell i k) : observed r d = observed s d :=
    congrArg Prod.fst (e d hd)
  let u := emit (N.source K ν) r
  let z := emit (N.source K ν) s
  have same (d) (hd : d ∈ N.cell i k) : u d = z d := by
    have eq := N.same hd
    have h1 : ∃ j ∈ N.cell d k, ready (observed r) j := by rw [eq]; exact fr
    have key := N.local_key K h1 (w := observed s) (by rw [eq]; exact h)
    change N.source K ν (observed r) d (r d).2 = N.source K ν (observed s) d (s d).2
    rw [source,source,key,h d hd,e d hd]
  have lab (d) (hd : d ∈ N.cell i k) : (openSeeds u).1 d = (openSeeds z).1 d := by
    simp only [openSeeds,same d hd]
  have Y : targets (observed r) i = targets (observed s) i := congrArg Prod.fst (h i (N.self _ _))
  let c := N.route K (observed r,(openSeeds u).1) i
  let b := N.route K (observed s,(openSeeds z).1) i
  change paint _ ((openSeeds u).2 ∘ c) = paint _ ((openSeeds z).2 ∘ b)
  rw [Y]
  apply congrArg
  funext x
  have a : c x = b x ∧ (c x).1 ∈ N.cell i k := N.route_same K hp h lab x
  simp only [comp_apply,← a.1,openSeeds,same _ a.2]

end Nest
end Binary
end PoissonGroups
