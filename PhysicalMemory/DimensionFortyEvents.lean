module

public import PhysicalMemory.DimensionFortyProgram
public import PhysicalMemory.DimensionTest

/-!
# An event unrelated to every subset

Forgetting the fresh register w splits Z into four threads on the same
trajectory. The old reads still determine the order of the subsets.
The first arrival of the write to w is spacelike to all fourteen events.
-/

@[expose] public section

namespace PhysicalMemory

variable {X : Type} [MetricSpace X] [Nonempty X]

/-- A signal cannot beat its own landing. Hence an event strictly
after the issue, still out of reach of the landing, cannot signal
the landing either. -/
theorem Execution.spacelike_landAt {P : Program} (E : Execution P (World.moving X))
    {r : P.Reg} {w : P.Op} {e : ℝ × X}
    (ha : ReachEarly (E.opAt w) e) (hn : ¬ Reach (E.landAt r w) e) :
    Spacelike (E.landAt r w) e := by
  refine spacelike_iff.mpr ⟨hn, fun h => ?_⟩
  exact lt_irrefl _ ((Body.arrive_lt_iff _ _).2 (ha.trans h))

namespace DimensionForty

private theorem extend_old {α : Type} (a : α) (f : Fin 35 → α) (g : Fin 4 → α) (i : Fin 35) :
    extend a f g (old i) = f i := by
  simp only [extend, old, Fin.cons_succ, Fin.append_left]

private theorem thread_old (i : Fin 35) :
    program.thread (old i) = thread (DimensionTest.program.thread i) := by
  simp only [program, Program.numbered, extend_old, Function.comp_apply]

private theorem before_old {i j : Fin 35} (h : DimensionTest.program.Before i j) :
    program.Before (old i) (old j) := by
  refine ⟨by rw [thread_old, thread_old, h.1], ?_⟩
  exact Nat.succ_lt_succ h.2

/-- Split Z along its original trajectory. Every register in the
restriction has only one write, so landing ties are impossible. -/
private def restrict (E : Execution program (World.moving X)) :
    Execution DimensionTest.program (World.moving X) where
  line := E.line ∘ thread
  regLine := E.regLine ∘ Fin.castSucc
  time i := E.time (old i)
  time_lt _ _ h := E.time_lt _ _ (before_old h)
  land_ne r i j hi hj hn := absurd
    ((DimensionTest.unique r i hi).trans (DimensionTest.unique r j hj).symm) hn

variable (E : Execution program (World.moving X))

private theorem opAt_old (i : Fin 35) : (restrict E).opAt i = E.opAt (old i) := by
  unfold Execution.opAt
  rw [thread_old]
  rfl

private theorem known_old (r : Fin 10) (w i : Fin 35) :
    (restrict E).Known r w i ↔ E.Known r.castSucc (old w) (old i) := by
  rw [Execution.known_iff_reach, Execution.known_iff_reach, opAt_old]
  unfold Execution.landAt
  rw [thread_old]
  rfl

private theorem unique_old : ∀ (r : Fin 10) (w : Fin 40),
    program.IsWrite w r.castSucc → w = old (DimensionTest.writer r) := by decide +kernel

private theorem no_forwarding : ∀ (i : Fin 35) (r : Fin 10), DimensionTest.program.act i = .read r →
    ¬ program.Before (old (DimensionTest.writer r)) (old i) := by
  unfold Program.Before
  decide +kernel

private theorem act_old (i : Fin 35) :
    program.act (old i) = action (DimensionTest.program.act i) := by
  simp only [program, Program.numbered, extend_old, Function.comp_apply]

/-- Merging the four writers creates no forwarding at any of the original reads. -/
private theorem produces (hE : E.Produces values) : (restrict E).Produces DimensionTest.values := by
  intro i r hi
  have read := hE (old i) r.castSucc (by rw [act_old, hi]; rfl)
  have hv : values (old i) = DimensionTest.values i := extend_old _ _ _ _
  rw [hv] at read
  have hn := no_forwarding i r hi
  by_cases hk : E.Known r.castSucc (old (DimensionTest.writer r)) (old i)
  · have hw : program.act (old (DimensionTest.writer r)) = .write r.castSucc 1 := by
      rw [act_old, DimensionTest.writes]
      rfl
    have hit := Execution.returns_of_unique hw (unique_old r) hk
    rw [(E.existsUnique_returns _ _).unique read hit]
    exact Execution.returns_of_unique (DimensionTest.writes r) (DimensionTest.unique r)
      ((known_old E r _ _).mpr hk)
  · have hz : DimensionTest.values i = 0 := by
      by_contra h
      obtain ⟨w,hw,ho⟩ := read.exists_write h
      rw [unique_old r w ⟨_,hw⟩] at ho
      exact hk (ho.resolve_left hn)
    refine .inr ⟨?_, .inr ⟨hz, ?_⟩⟩
    · intro w hw hb
      rw [DimensionTest.unique r _ hw] at hb
      exact absurd (before_old hb) hn
    · intro w hw
      rw [DimensionTest.unique r _ hw]
      exact mt (known_old E r _ _).mp hk

theorem possible_thirty_five (h : Possible (World.moving X) program values) :
    Possible (World.moving X) DimensionTest.program DimensionTest.values := by
  obtain ⟨E, hE⟩ := h
  exact ⟨restrict E, produces E hE⟩

private theorem write_before_singletons : ∀ i : Fin 35, i < 4 → program.Before 0 (old i) := by
  unfold Program.Before
  decide +kernel

private theorem read_after_triples : ∀ j ∈ DimensionTest.tripleEnds,
    ∃ k, program.Before (old j) k ∧ program.act k = .read 10 ∧ values k = 0 := by
  unfold Program.Before
  decide +kernel

private theorem unique : ∀ w, program.IsWrite w 10 → w = 0 := by decide +kernel

/-- All the subset events lie between the issue of the write to w
and reads missing that write. This makes the landing itself a common
spacelike event, even for moving threads and registers. -/
theorem subset_events (hE : E.Produces values) :
    ∃ e : Middle 4 → ℝ × X,
      (∀ S, Spacelike (E.landAt 10 0) (e S)) ∧
      ∀ S T, Reach (e S) (e T) ↔ S.1 ⊆ T.1 := by
  obtain ⟨e, bounds, _, order⟩ := DimensionTest.subset_events _ (produces E hE)
  refine ⟨e, ?_, order⟩
  intro S
  obtain ⟨i, j, hi, hj, hl, hu⟩ := bounds S
  rw [opAt_old] at hl hu
  apply E.spacelike_landAt ((E.reachEarly_of_before (write_before_singletons i hi)).trans hl)
  intro h
  obtain ⟨k, hk, hr, hz⟩ := read_after_triples j hj
  have miss := hE k 10 hr
  rw [hz] at miss
  have known := Execution.known_iff_reach.mpr
    ((h.trans hu).trans (E.reachEarly_of_before hk).reach)
  have hit := Execution.returns_of_unique (v := 1) rfl unique known
  exact one_ne_zero ((E.existsUnique_returns _ _).unique hit miss)

end DimensionForty

end PhysicalMemory
