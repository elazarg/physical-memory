module

public import PhysicalMemory.DimensionTestThree
public import PhysicalMemory.Sphere
public import PhysicalMemory.Geometry.Events

/-!
# Thirty-five operations force the order of the fourteen subsets

The four singleton events are landings, the six pair events are write
issues, and the four triple events are the reads returning zero. A signal
can arrive early for each cover of the inclusion order. The four misses
rule out every other direction, even if threads and registers all move.
The affine obstruction in `Subsets` then excludes the plane.
-/

@[expose] public section

namespace PhysicalMemory

variable {X : Type} [MetricSpace X] [Nonempty X]

/-- Replace each stationary site by a body following a constant path. -/
theorem Possible.moving_of_rest {P : Program} {v : P.Op → ℕ}
    (h : Possible (World.rest X) P v) : Possible (World.moving X) P v := by
  obtain ⟨E,hE⟩ := h
  change Execution P (Delays.metric X).world at E
  let a : P.Thread → Body X := fun i => .atRest (E.line i)
  let b : P.Reg → Body X := fun r => .atRest (E.regLine r)
  have land (r : P.Reg) (w : P.Op) :
      (World.moving X).arr (a (P.thread w)) (b r) (E.time w) = E.land r w :=
    congrArg (fun s : (Set.univ : Set ℝ) => (s : WithTop (Set.univ : Set ℝ)))
      (Subtype.ext (Body.arrive_atRest _ _ _))
  let F : Execution P (World.moving X) :=
    { line := a
      regLine := b
      time := E.time
      time_lt := E.time_lt
      land_ne := fun r i j hi hj hn t he he' => E.land_ne _ _ _ hi hj hn t
        ((land r i).symm.trans he) ((land r j).symm.trans he') }
  have known (r : P.Reg) (w i : P.Op) : E.Known r w i ↔ F.Known r w i := by
    rw [E.known_iff, Execution.known_iff_reach]
    change E.issue w + @dist X _ (E.line (P.thread w)) (E.regLine r) +
      @dist X _ (E.regLine r) (E.line (P.thread i)) ≤ E.issue i ↔
      @dist X _ (E.regLine r) (E.line (P.thread i)) ≤ E.issue i -
      (@Body.atRest X _ (E.line (P.thread w))).arrive (@Body.atRest X _ (E.regLine r)) (E.issue w)
    erw [Body.arrive_atRest, le_sub_iff_add_le']
  refine ⟨F, fun i r hi => Execution.returns_congr (fun w _ => known r w i) ?_ (hE i r hi)⟩
  intro u w _ _ _ _ hu
  exact (land r u).le.trans (hu.trans (land r w).ge)

/-- A later operation on the same body has time to receive a signal
from the earlier one, even if the body moves. -/
theorem Execution.reachEarly_of_before {P : Program} (E : Execution P (World.moving X))
    {i j : P.Op} (h : P.Before i j) : ReachEarly (E.opAt i) (E.opAt j) := by
  unfold Execution.opAt
  rw [h.1]
  exact Body.reachEarly_at _ (E.time_lt i j h)

namespace DimensionTest

/-! The labels are singletons, pairs in register order, then triples
indexed by the singleton they omit. -/

private def label : Fin 14 → Finset (Fin 4) :=
  ![{0}, {1}, {2}, {3}, {0,1}, {1,2}, {2,3}, {0,3}, {0,2}, {1,3},
    {1,2,3}, {0,2,3}, {0,1,3}, {0,1,2}]

private def cell : Fin 14 → Fin 10 := ![0,1,2,3,4,5,6,7,8,9, 0,1,2,3]

private def op : Fin 14 → Fin 35 := ![0,1,2,3,6,12,18,24,27,30, 15,21,34,9]

private theorem complete : ∀ S : Finset (Fin 4), S.Nonempty ∧ S ≠ Finset.univ →
    ∃ i, label i = S := by decide +kernel

private theorem injective : ∀ i j, label i = label j → i = j := by decide +kernel

/-- A cover of the inclusion order. -/
private def adjacent (i j : Fin 14) : Prop :=
  label i ⊂ label j ∧ (label i).card + 1 = (label j).card

private theorem paths : ∀ i j, label i ⊂ label j →
    adjacent i j ∨ ∃ k, adjacent i k ∧ adjacent k j := by
  unfold adjacent
  decide +kernel

/-- For a shared thread the next event is later on that thread.
Otherwise the thread reads the required value before its event. -/
private theorem edges : ∀ i j, adjacent i j →
    4 ≤ j ∧ ((4 ≤ i ∧ program.Before (op i) (op j)) ∨
      (op i = writer (cell i) ∧ ∃ k : Fin 35, program.act k = .read (cell i) ∧
        values k = 1 ∧ ¬ program.Before (op i) k ∧ program.Before k (op j))) := by
  unfold adjacent Program.Before
  decide +kernel

private theorem misses : ∀ l : Fin 4, ∃ i j, label i = {l} ∧ label j = {l}ᶜ ∧
    i < 4 ∧ 4 ≤ j ∧ program.act (op j) = .read (cell i) ∧ values (op j) = 0 := by
  decide +kernel

variable (E : Execution program (World.moving X))

private noncomputable def event (i : Fin 14) : ℝ × X :=
  if i < 4 then E.landAt (cell i) (writer (cell i)) else E.opAt (op i)

private theorem reaches (hE : E.Produces values) (i j : Fin 14) (h : adjacent i j) :
    ReachEarly (event E i) (event E j) := by
  obtain ⟨hj,h⟩ := edges i j h
  simp only [event, ite_eq_right (not_lt.mpr hj)]
  rcases h with ⟨hi,hij⟩ | ⟨hi,k,hk,hv,hn,hb⟩
  · rw [ite_eq_right (not_lt.mpr hi)]
    exact E.reachEarly_of_before hij
  · have hr := hE k _ hk
    rw [hv] at hr
    obtain ⟨w,hw,hwk⟩ := hr.exists_write one_ne_zero
    rw [unique _ w ⟨_,hw⟩] at hwk
    rw [hi] at hn
    have reach := Execution.known_iff_reach.mp (hwk.resolve_left hn)
    refine Reach.trans_early ?_ (E.reachEarly_of_before hb)
    split
    · exact reach
    · rw [hi]
      exact (E.reach_landAt _ _).trans reach

private theorem misses_triple (hE : E.Produces values) (l : Fin 4) :
    ∃ i j, label i = {l} ∧ label j = {l}ᶜ ∧ ¬ Reach (event E i) (event E j) := by
  obtain ⟨i,j,hi,hj,hs,ht,hr,hv⟩ := misses l
  refine ⟨i,j,hi,hj,?_⟩
  rw [event, ite_eq_left hs, event, ite_eq_right (not_lt.mpr ht)]
  intro h
  have hit := Execution.returns_of_unique (writes (cell i)) (unique _) (Execution.known_iff_reach.mpr h)
  have miss := hE (op j) _ hr
  rw [hv] at miss
  exact one_ne_zero ((E.existsUnique_returns _ _).unique hit miss)

/-- The reads of zero marking the four triples in the original program. -/
def tripleEnds : Finset (Fin 35) := {9,15,21,34}

/-- Each subset event lies between a singleton write and the last
read of a triple. These bounds let us add operations before the
singletons and after each triple. -/
theorem subset_events (hE : E.Produces values) :
    ∃ e : Middle 4 → ℝ × X,
      (∀ S, ∃ i j : Fin 35, i < 4 ∧ j ∈ tripleEnds ∧
        Reach (E.opAt i) (e S) ∧ Reach (e S) (E.opAt j)) ∧
      (∀ S T, S.1 ⊂ T.1 → ReachEarly (e S) (e T)) ∧
      ∀ S T, Reach (e S) (e T) ↔ S.1 ⊆ T.1 := by
  have lt (i j) (h : label i ⊂ label j) : ReachEarly (event E i) (event E j) := by
    rcases paths i j h with h | ⟨k,h,h'⟩
    · exact reaches E hE i j h
    · exact (reaches E hE i k h).trans (reaches E hE k j h').reach
  have le (i j) (h : label i ⊆ label j) : Reach (event E i) (event E j) := by
    rcases eq_or_ne (label i) (label j) with he | he
    · rw [injective _ _ he]
      exact Reach.refl _
    · exact (lt _ _ (h.ssubset_of_ne he)).reach
  have no (i j) (h : ¬ label i ⊆ label j) : ¬ Reach (event E i) (event E j) := by
    intro hij
    obtain ⟨l,hi,hj⟩ := Finset.not_subset.mp h
    obtain ⟨p,q,hp,hq,hn⟩ := misses_triple E hE l
    apply hn
    refine ((le p i ?_).trans hij).trans (le j q ?_)
    · rwa [hp, Finset.singleton_subset_iff]
    · rw [hq]
      intro m hm
      simpa using (show m ≠ l from fun he => hj (he ▸ hm))
  choose k hk using fun S : Middle 4 => complete S.1 S.2
  refine ⟨fun S => event E (k S), ?_, fun S T h => lt _ _ (by rwa [hk, hk]), ?_⟩
  · have bounds : ∀ m, ∃ i j, i < 4 ∧ 4 ≤ j ∧ writer (cell i) < 4 ∧
        op j ∈ tripleEnds ∧ label i ⊆ label m ∧ label m ⊆ label j := by decide +kernel
    intro S
    obtain ⟨i,j,hi,hj,hw,hr,hl,hu⟩ := bounds (k S)
    refine ⟨_, _, hw, hr, Reach.trans ?_ (le _ _ hl), ?_⟩
    · rw [event, ite_eq_left hi]
      exact E.reach_landAt _ _
    · simpa only [event, ite_eq_right (not_lt.mpr hj)] using le _ _ hu
  · intro S T
    rw [← hk S, ← hk T]
    exact ⟨fun h => of_not_not fun hn => no _ _ hn h, le _ _⟩

/-- The four misses exclude every signal in a direction inconsistent
with inclusion. This requires no restriction on the motion of any part. -/
theorem occursOver_of_possible (h : Possible (World.moving X) program values) :
    OccursOver X fun S T : Middle 4 => S.1 ⊂ T.1 := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨e, _, early, h⟩ := subset_events E hE
  refine ⟨fun S => (e S).1, fun S => (e S).2, early, ?_⟩
  intro S T hne h₁ h₂
  exact spacelike_iff.mpr
    ⟨fun hs => h₁ (((h S T).mp hs).ssubset_of_ne (fun he => hne (Subtype.ext he))),
     fun ht => h₂ (((h T S).mp ht).ssubset_of_ne (fun he => hne (Subtype.ext he.symm)))⟩

theorem not_moving_plane :
    ¬ Possible (World.moving (EuclideanSpace ℝ (Fin 2))) program values :=
  fun h => not_occursOver_euclidean two_pos (occursOver_of_possible h)

theorem not_rest_plane :
    ¬ Possible (World.rest (EuclideanSpace ℝ (Fin 2))) program values :=
  fun h => not_moving_plane h.moving_of_rest

open Filter Topology

/-- Allowing a signal to arrive exactly on time does not change the
obstruction for subsets. Delay a set's event in proportion to its size.
All strict inclusions become early arrivals, while every miss persists
under a sufficiently small perturbation. -/
theorem not_signal_order {d : ℕ} (hd : 0 < d) :
    ¬ ∃ e : Middle (d + 2) → ℝ × EuclideanSpace ℝ (Fin d),
      ∀ S T, Reach (e S) (e T) ↔ S.1 ⊆ T.1 := by
  rintro ⟨e,he⟩
  apply not_occursOver_euclidean hd
  let t (ε : ℝ) (S : Middle (d + 2)) := (e S).1 + ε * S.1.card
  have stable : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ S T, ¬ S.1 ⊆ T.1 →
      t ε T - t ε S < dist (e S).2 (e T).2 := by
    refine eventually_all.2 fun S => eventually_all.2 fun T => eventually_all.2 fun hn => ?_
    have ht (A : Middle (d + 2)) : ContinuousAt (fun ε => t ε A) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact ((ht T).sub (ht S)).eventually_lt continuousAt_const
      (by simpa [t] using not_le.mp (mt (he S T).mp hn))
  obtain ⟨ε, hε, h⟩ := (stable.and (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from
    self_mem_nhdsWithin)).exists
  refine ⟨t ε, fun S => (e S).2, ?_, ?_⟩
  · intro S T hST
    have hc : (S.1.card : ℝ) < T.1.card := Nat.cast_lt.mpr (Finset.card_lt_card hST)
    refine lt_of_le_of_lt ((he S T).mpr hST.1) ?_
    unfold t
    linarith [mul_lt_mul_of_pos_left hc h]
  · intro S T hne h₁ h₂
    have hs := hε S T (fun hs => h₁ (hs.ssubset_of_ne (fun he => hne (Subtype.ext he))))
    have ht := hε T S (fun ht => h₂ (ht.ssubset_of_ne (fun he => hne (Subtype.ext he.symm))))
    rw [dist_comm] at ht
    exact abs_lt.mpr ⟨by linarith, hs⟩

theorem card_program : Nat.card program.Op = 35 := Nat.card_fin _

/-- With arbitrary motion, the threshold in Euclidean space is exactly
three dimensions. Only the read values are prescribed. -/
theorem moving_iff {d : ℕ} :
    Possible (World.moving (EuclideanSpace ℝ (Fin d))) program values ↔ 3 ≤ d := by
  refine ⟨fun h => ?_, fun hd => (possible_euclidean hd).moving_of_rest⟩
  by_contra! hd
  obtain ⟨f,hf⟩ := euclidean_embedding (show d ≤ 2 by omega)
  obtain ⟨t,x,early,apart⟩ := occursOver_of_possible h
  apply not_occursOver_euclidean two_pos
  refine ⟨t, f ∘ x, ?_, ?_⟩
  · intro S T hST
    simpa only [Function.comp_apply, hf.dist_eq] using early S T hST
  · intro S T hn hST hTS
    simpa only [Function.comp_apply, hf.dist_eq] using apart S T hn hST hTS

/-- The same threshold holds when all threads and registers stay still. -/
theorem rest_iff {d : ℕ} :
    Possible (World.rest (EuclideanSpace ℝ (Fin d))) program values ↔ 3 ≤ d :=
  ⟨fun h => moving_iff.mp h.moving_of_rest, possible_euclidean⟩

end DimensionTest

end PhysicalMemory
