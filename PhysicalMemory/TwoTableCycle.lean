module

public import PhysicalMemory.TwoTableBase
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Logic.Relation

/-!
# A cycle of tight comparisons

At a feasible boundary, any strict ordering of the tight edges could
perturb the times to solve the strict problem. Thus a tight cycle exists.
After contracting runs of local order, choose a smallest nonempty set
of cross-thread edges in which every edge has a successor. Taking a
shortcut at a repeated visit would contradict this minimality.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two

open Filter Topology Relation

variable {O : Type} [Finite O]

/-- If there were no tight cycle, the number of strict predecessors
would give a perturbation increasing on every tight edge. -/
private theorem tight_loop (G : O → O → Prop) (W : O → O → ℝ) (t : O → ℝ)
    (weak : ∀ i j, G i j → t i + W i j ≤ t j)
    (bad : ¬ ∃ z : O → ℝ, ∀ i j, G i j → z i + W i j < z j) :
    ∃ i, TransGen (fun i j => G i j ∧ t i + W i j = t j) i i := by
  let R := fun i j => G i j ∧ t i + W i j = t j
  let pred := fun i => {j | TransGen R j i}
  let rank := fun i => ((pred i).ncard : ℝ)
  by_contra h
  have inc (i j) (hij : R i j) : rank i < rank j := by
    have sub : pred i ⊂ pred j :=
      ⟨fun _ hk => TransGen.tail hk hij, fun h' => h ⟨i, h' (TransGen.single hij)⟩⟩
    exact Nat.cast_lt.mpr (Set.ncard_lt_ncard sub)
  let z (ε : ℝ) (i : O) := t i + ε * rank i
  have possible : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, G i j → z ε i + W i j < z ε j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hij => ?_
    rcases (weak i j hij).eq_or_lt with he | hl
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      unfold z
      have hp : 0 < ε := hε
      linarith [mul_lt_mul_of_pos_left (inc i j ⟨hij, he⟩) hp]
    · have ht (k : O) : ContinuousAt (fun ε => z ε k) 0 :=
        continuousAt_const.add (continuousAt_id.mul continuousAt_const)
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact ((ht i).add continuousAt_const).eventually_lt (ht j) (by simpa [z] using hl)
  obtain ⟨ε, hε⟩ := possible.exists
  exact bad ⟨z ε, hε⟩

/-- A smallest finite nonempty set closed under taking some successor
has a single forced successor and a single predecessor at every vertex. -/
private theorem minimal_chain {α : Type} [Finite α] (U : Set α) (L : α → α → Prop)
    (hne : U.Nonempty) (succ : ∀ e ∈ U, ∃ f ∈ U, L e f) (irr : ∀ e ∈ U, ¬ L e e) :
    ∃ F : Finset α, F.Nonempty ∧ (∀ e ∈ F, e ∈ U) ∧
      (∀ e ∈ F, ∃ f ∈ F, L e f) ∧ (∀ f ∈ F, ∃ e ∈ F, L e f) ∧
      (∀ e ∈ F, ∀ f ∈ F, ∀ g ∈ F, L e f → L e g → f = g) ∧
      (∀ e ∈ F, ∀ f ∈ F, ∀ g ∈ F, L e g → L f g → e = f) := by
  classical
  let _ := Fintype.ofFinite α
  let family : Set (Finset α) := {F | F.Nonempty ∧ (∀ e ∈ F, e ∈ U) ∧
    ∀ e ∈ F, ∃ f ∈ F, L e f}
  have ne : family.Nonempty := by
    refine ⟨(Set.toFinite U).toFinset, ?_⟩
    simp only [family, Set.mem_ofPred_eq, ← Finset.coe_nonempty, Set.Finite.coe_toFinset,
      Set.Finite.mem_toFinset]
    exact ⟨hne, fun _ h => h, succ⟩
  obtain ⟨F, ⟨hF, hU, hL⟩, hmin⟩ := Set.exists_min_image family Finset.card (Set.toFinite _) ne
  have forced (g : F) : ∃ e : F, L e g ∧ ∀ f : F, L e f → f = g := by
    by_contra h
    apply (Finset.card_erase_lt_of_mem g.property).not_ge
    apply hmin
    refine ⟨?_, fun i hi => hU i (Finset.mem_of_mem_erase hi), ?_⟩
    · obtain ⟨i, hi, hgi⟩ := hL g g.property
      refine ⟨i, Finset.mem_erase.mpr ⟨?_, hi⟩⟩
      rintro rfl
      exact irr _ (hU _ g.property) hgi
    · intro i hi
      have hi' := Finset.mem_of_mem_erase hi
      by_contra h'
      have only (f : F) (hf : L i f) : f = g := by
        apply Subtype.ext
        exact of_not_not fun hne' => h' ⟨f, Finset.mem_erase.mpr ⟨hne', f.property⟩, hf⟩
      obtain ⟨j, hj, hij⟩ := hL _ hi'
      have heq := only ⟨j, hj⟩ hij
      exact h ⟨⟨i, hi'⟩, heq ▸ (show L i (⟨j,hj⟩ : F) from hij), only⟩
  choose p hp hu using forced
  have inj : Function.Injective p := by
    intro f g heq
    exact hu g f (heq ▸ hp f)
  have eq (e f : F) (h : L e f) : p f = e := by
    obtain ⟨g, rfl⟩ := Finite.surjective_of_injective inj e
    rw [hu g f h]
  refine ⟨F, hF, hU, hL, fun f hf => ⟨_, (p ⟨f,hf⟩).property, hp ⟨f,hf⟩⟩, ?_, ?_⟩
  · intro e he f hf g hg hef heg
    exact congrArg Subtype.val (inj ((eq ⟨e,he⟩ ⟨f,hf⟩ hef).trans (eq ⟨e,he⟩ ⟨g,hg⟩ heg).symm))
  · intro e he f hf g hg heg hfg
    exact congrArg Subtype.val ((eq ⟨e,he⟩ ⟨g,hg⟩ heg).symm.trans (eq ⟨f,hf⟩ ⟨g,hg⟩ hfg))

/-- At a non-strict feasible boundary a tight cycle exists with no
repeated visit to the same thread at the same time. -/
theorem cycle {O : Type} [LinearOrder O] [Finite O] (a : O → Bool)
    (G : O → O → Prop) (W : O → O → ℝ) (t : O → ℝ)
    (same : ∀ i j, a i = a j → (G i j ↔ i < j) ∧ W i j = 0)
    (weak : ∀ i j, G i j → t i + W i j ≤ t j)
    (bad : ¬ ∃ z : O → ℝ, ∀ i j, G i j → z i + W i j < z j) :
    Nonempty (Cycle a G W t) := by
  let R := fun i j => G i j ∧ t i + W i j = t j
  let S := {i | TransGen R i i}
  let U := {e : O × O | e.2 ∈ S ∧ R e.1 e.2 ∧ a e.1 ≠ a e.2}
  let L := fun (e f : O × O) => a e.2 = a f.1 ∧ t e.2 = t f.1 ∧ e.2 ≤ f.1
  -- Follow local order to the last vertex of S at this thread and
  -- time. Its next tight edge must be a cross-thread comparison.
  have step (i : O) (hi : i ∈ S) :
      ∃ e ∈ U, a i = a e.1 ∧ t i = t e.1 ∧ i ≤ e.1 := by
    let T := {j | j ∈ S ∧ a i = a j ∧ t i = t j}
    obtain ⟨j, ⟨hj, haj, htj⟩, hmax⟩ :=
      Set.exists_max_image T id (Set.toFinite _) ⟨i, hi, rfl, rfl⟩
    obtain ⟨k, h, hk⟩ := TransGen.head'_iff.mp (show TransGen R j j from hj)
    have hs : k ∈ S := TransGen.tail' hk h
    have hne : a j ≠ a k := by
      intro ha
      obtain ⟨he, hw⟩ := same j k ha
      have ht : t j = t k := by simpa [hw] using h.2
      exact (he.mp h.1).not_ge (hmax k ⟨hs, haj.trans ha, htj.trans ht⟩)
    exact ⟨(j,k), ⟨hs, h, hne⟩, haj, htj, hmax i ⟨hi, rfl, rfl⟩⟩
  have un : U.Nonempty := by
    obtain ⟨i, hi⟩ := tight_loop G W t weak bad
    obtain ⟨e, he, _⟩ := step i hi
    exact ⟨e, he⟩
  obtain ⟨F, hne, hu, hs, hp, singleOut, singleIn⟩ :=
    minimal_chain U L un (fun e he => step e.2 he.1) (fun _ he h => he.2.2 h.1.symm)
  -- At a repeated source, the edge entering the earlier operation
  -- could also lead to the later one. The target argument is dual.
  have src (e : O × O) (he : e ∈ F) (f : O × O) (hf : f ∈ F)
      (ha : a e.1 = a f.1) (ht : t e.1 = t f.1) (hl : e.1 ≤ f.1) : e = f := by
    obtain ⟨g, hg, h⟩ := hp e he
    exact singleOut g hg e he f hf h ⟨h.1.trans ha, h.2.1.trans ht, h.2.2.trans hl⟩
  have tgt (e : O × O) (he : e ∈ F) (f : O × O) (hf : f ∈ F)
      (ha : a e.2 = a f.2) (ht : t e.2 = t f.2) (hl : e.2 ≤ f.2) : e = f := by
    obtain ⟨g, hg, h⟩ := hs f hf
    exact singleIn e he f hf g hg ⟨ha.trans h.1, ht.trans h.2.1, hl.trans h.2.2⟩ h
  refine ⟨⟨F, hne, fun e he => (hu e he).2.1.1, fun e he => (hu e he).2.1.2,
    fun e he => (hu e he).2.2, ?_, ?_, hs, hp⟩⟩
  · intro e he f hf ha ht
    exact (le_total e.1 f.1).elim (src e he f hf ha ht)
      (fun h => (src f hf e he ha.symm ht.symm h).symm)
  · intro e he f hf ha ht
    exact (le_total e.2 f.2).elim (tgt e he f hf ha ht)
      (fun h => (tgt f hf e he ha.symm ht.symm h).symm)

end PhysicalMemory.Fixed.Two
