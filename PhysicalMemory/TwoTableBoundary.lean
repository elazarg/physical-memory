module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# A boundary for strict difference constraints

In the two-by-two argument in `notes/TWOBYTWO.md`, changing a round trip
varies finitely many edge weights continuously. Eliminating one potential
at a time shows that the parameters allowing weak inequalities form a
closed set. Thus a boundary of strict feasibility still has a weak schedule.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two

open Set

variable {O : Type}

/-- The lower and upper bounds on the potential at a vertex fit together. -/
private theorem interpolate (L U : Set O) (hL : L.Finite) (hU : U.Finite) (l u : O → ℝ)
    (h : ∀ i ∈ L, ∀ j ∈ U, l i ≤ u j) :
    ∃ v : ℝ, (∀ i ∈ L, l i ≤ v) ∧ ∀ j ∈ U, v ≤ u j := by
  by_cases hn : L.Nonempty
  · obtain ⟨i, hi, hm⟩ := exists_max_image L l hL hn
    exact ⟨l i, hm, h i hi⟩
  · obtain ⟨v, hv⟩ := (hU.image u).bddBelow
    exact ⟨v, fun i hi => False.elim (hn ⟨i, hi⟩), fun j hj => hv (mem_image_of_mem u hj)⟩

private def weak (s : Set O) (G : O → O → Prop) (W : ℝ → O → O → ℝ) : Set ℝ :=
  {r | ∃ t : O → ℝ, ∀ i ∈ s, ∀ j ∈ s, G i j → t i + W r i j ≤ t j}

/-- To eliminate x, retain the stronger of the direct bound and the one
through x, whenever both exist. A loop at x requires a separate check. -/
private theorem weak_closed (s : Set O) (hs : s.Finite) (G : O → O → Prop)
    (W : ℝ → O → O → ℝ) (hc : ∀ i j, Continuous (fun u => W u i j)) :
    IsClosed (weak s G W) := by
  classical
  induction s, hs using Set.Finite.induction_on generalizing G W with
  | empty =>
    have he : weak ∅ G W = univ := eq_univ_of_forall fun _ =>
      ⟨fun _ => 0, fun _ h => False.elim h⟩
    rw [he]
    exact isClosed_univ
  | @insert x s hx hs ih =>
    let via (i j : O) := G i x ∧ G x j
    let G' (i j : O) := G i j ∨ via i j
    let W' (r : ℝ) (i j : O) :=
      if G i j then
        if via i j then max (W r i j) (W r i x + W r x j) else W r i j
      else W r i x + W r x j
    have hc' (i j : O) : Continuous (fun r => W' r i j) := by
      have hv : Continuous (fun r => W r i x + W r x j) := (hc i x).add (hc x j)
      unfold W'
      split_ifs
      exacts [(hc i j).max hv, hc i j, hv]
    have bound (r : ℝ) (t : O → ℝ) (i j : O) :
        (G' i j → t i + W' r i j ≤ t j) ↔
          (G i j → t i + W r i j ≤ t j) ∧
          (via i j → t i + W r i x ≤ t j - W r x j) := by
      by_cases hd : G i j <;> by_cases hv : via i j <;>
        simp [G', W', hd, hv, add_max, max_le_iff, le_sub_iff_add_le, add_assoc]
    have he : weak (insert x s) G W = {r | G x x → W r x x ≤ 0} ∩ weak s G' W' := by
      ext r
      constructor
      · rintro ⟨t, ht⟩
        have xp : x ∈ insert x s := mem_insert _ _
        refine ⟨fun h => ?_, t, fun i hi j hj => (bound r t i j).2 ⟨?_, ?_⟩⟩
        · exact (add_le_iff_nonpos_right _).mp (ht x xp x xp h)
        · exact ht i (mem_insert_of_mem _ hi) j (mem_insert_of_mem _ hj)
        · rintro ⟨h₁, h₂⟩
          exact (ht i (mem_insert_of_mem _ hi) x xp h₁).trans
            (le_sub_iff_add_le.mpr (ht x xp j (mem_insert_of_mem _ hj) h₂))
      · rintro ⟨hloop, t, ht⟩
        obtain ⟨v, hl, hu⟩ := interpolate {i ∈ s | G i x} {j ∈ s | G x j}
          (hs.sep _) (hs.sep _) (fun i => t i + W r i x) (fun j => t j - W r x j)
          (fun i hi j hj => ((bound r t i j).1 (ht i hi.1 j hj.1)).2 ⟨hi.2, hj.2⟩)
        let t' (i : O) := if i = x then v else t i
        have tx : t' x = v := ite_eq_left rfl
        have ts (i : O) (hi : i ∈ s) : t' i = t i := ite_eq_right (fun e : i = x => hx (e ▸ hi))
        refine ⟨t', ?_⟩
        rintro i (rfl | hi) j (rfl | hj) hg
        · exact add_le_of_nonpos_right (hloop hg)
        · rw [tx, ts _ hj]
          exact le_sub_iff_add_le.mp (hu _ ⟨hj, hg⟩)
        · rw [ts _ hi, tx]
          exact hl _ ⟨hi, hg⟩
        · rw [ts _ hi, ts _ hj]
          exact ((bound r t i j).1 (ht i hi j hj)).1 hg
    rw [he]
    refine IsClosed.inter ?_ (ih G' W' hc')
    by_cases hg : G x x
    · simpa only [hg, true_implies] using
        (isClosed_le (hc x x) (continuous_const (y := (0 : ℝ))))
    · simp [hg]

/-- A strict schedule at q and its failure at r imply a parameter with a
weak schedule but no strict one. Only continuity and finiteness are used. -/
theorem boundary_on [Finite O] {s : Set ℝ} (hs : IsPreconnected s) (G : O → O → Prop) (W : ℝ → O → O → ℝ)
    (hc : ∀ i j, Continuous (fun u => W u i j)) (q r : ℝ)
    (hq : q ∈ s) (hr : r ∈ s)
    (ok : ∃ t : O → ℝ, ∀ i j, G i j → t i + W q i j < t j)
    (bad : ¬ ∃ t : O → ℝ, ∀ i j, G i j → t i + W r i j < t j) :
    ∃ u ∈ s, ∃ t : O → ℝ, (∀ i j, G i j → t i + W u i j ≤ t j) ∧
      ¬ (∃ z : O → ℝ, ∀ i j, G i j → z i + W u i j < z j) := by
  let S := {u | ∃ t : O → ℝ, ∀ i j, G i j → t i + W u i j < t j}
  have ho : IsOpen S := by
    unfold S
    simp only [ofPred_exists, ofPred_forall]
    exact isOpen_iUnion fun t => isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_const.add (hc i j)) continuous_const
  have hcl : closure S ⊆ weak univ G W := by
    refine closure_minimal ?_ (weak_closed univ (toFinite _) G W hc)
    rintro u ⟨t, ht⟩
    exact ⟨t, fun i _ j _ h => (ht i j h).le⟩
  by_contra hn
  apply bad
  refine hs.subset_of_closure_inter_subset ho ⟨q, hq, ok⟩ ?_ hr
  rintro u ⟨hu, hi⟩
  obtain ⟨t, ht⟩ := hcl hu
  exact Classical.byContradiction fun h =>
    hn ⟨u, hi, t, fun i j => ht i trivial j trivial, h⟩

/-- Specialization to short round trips of length three and long round
trips varying in (3, 6]. -/
theorem boundary [Finite O] (G : O → O → Prop) (W : ℝ → O → O → ℝ)
    (hc : ∀ i j, Continuous (fun u => W u i j)) (q r : ℝ)
    (hq : q ∈ Set.Ioc (3:ℝ) 6) (hr : r ∈ Set.Ioc (3:ℝ) 6)
    (ok : ∃ t : O → ℝ, ∀ i j, G i j → t i + W q i j < t j)
    (bad : ¬ ∃ t : O → ℝ, ∀ i j, G i j → t i + W r i j < t j) :
    ∃ u ∈ Set.Ioc (3:ℝ) 6, ∃ t : O → ℝ, (∀ i j, G i j → t i + W u i j ≤ t j) ∧
      ¬ (∃ z : O → ℝ, ∀ i j, G i j → z i + W u i j < z j) :=
  boundary_on isPreconnected_Ioc G W hc q r hq hr ok bad

end PhysicalMemory.Fixed.Two
