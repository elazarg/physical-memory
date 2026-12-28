module

public import PhysicalMemory.RecallReplay

/-!
# Timing the messengers

Keep each event inside its pattern window. To record a reach from d to e,
issue the mark just after d's window, early enough to land before e's.
Avoid ties between these landings when choosing the issue times. A helper
can then read a tag at the very instant it lands. Send all the ones for a
given event just before it, preserving every required miss. The helper has
time to write zero between seeing its tag and the one arriving.
-/

namespace PhysicalMemory.Recall

variable {Q : Pattern} {M : World} {b : Bool}

private def line (O : Occurrence Q M) : Thread Q → M.Line
  | .inl e => O.line (Q.chain e)
  | .inr (.inl m) => O.line (Q.chain m.val.1)
  | .inr (.inr y) => O.line (chain y.val.2)

private def place (O : Occurrence Q M) : Reg Q → M.Line
  | .inl p => O.line p
  | .inr y => O.line (chain y.val.2)

/-- Choosing the event and mark writes first leaves a strict miss at the
target of each comparison. -/
private theorem choose_writers (O : Occurrence Q M) :
    ∃ t : ∀ i : Op Q b, M.clock (line O (thread i)),
      (∀ r i j, (program Q b).IsWrite i r → (program Q b).IsWrite j r → i ≠ j →
        ∀ s : M.clock (place O r), M.arr _ (place O r) (t i) = s → M.arr _ (place O r) (t j) ≠ s) ∧
      (∀ m : Mark Q, t (.event m.val.1) < t (.send m)) ∧
      ∀ y : Edge Q, ∃ s : M.clock (O.line (chain y.val.2)),
        M.arr _ (O.line (chain y.val.2)) (t (writer y.val.2)) = s ∧
        s < M.arr _ (O.line (chain y.val.2)) (t (.event y.val.1)) := by
  classical
  obtain ⟨l, u, hlu, ho, hr, hm⟩ := Pattern.exists_window O
  have room (m : Mark Q) := M.exists_gt_arr_lt (hr m.val.1 m.val.2 m.property)
  choose v hv hv' using room
  -- Only the windows for event and mark writes matter at this point.
  -- The other times returned by exists_time_land_ne will be replaced.
  let lo : ∀ i : Op Q b, M.clock (line O (thread i))
    | .event e => l e
    | .recv m | .send m => u m.val.1
    | .hi y => l y.val.1
    | .get y | .lo y | .check y _ => Classical.arbitrary _
  let hi : ∀ i : Op Q b, M.clock (line O (thread i))
    | .event e => u e
    | .recv m | .send m => v m
    | .hi y => u y.val.1
    | .get y | .lo y | .check y _ => (exists_gt (Classical.arbitrary _)).choose
  have lh (i : Op Q b) : lo i < hi i := by
    cases i
    · exact (hlu _).1.trans (hlu _).2
    · exact hv _
    · exact hv _
    · exact (exists_gt _).choose_spec
    · exact (exists_gt _).choose_spec
    · exact (hlu _).1.trans (hlu _).2
    · exact (exists_gt _).choose_spec
  obtain ⟨t, ht, hn⟩ := exists_time_land_ne (P := program Q b) (M := M)
    (line := line O) (regLine := place O) lh
  have te (e) : l e < t (.event e) ∧ t (.event e) < u e := ht (.event e)
  have ts (m : Mark Q) : u m.val.1 < t (.send m) ∧ t (.send m) < v m := ht (.send m)
  refine ⟨t, hn, fun m => (te _).2.trans (ts m).1, ?_⟩
  have local_lt {p q : M.Line} (s : M.clock p) (t : M.clock q)
      (he : p = q) (hl : (s : ℝ) < t) : s < M.arr _ p t := by
    subst q
    rw [M.arr_self]
    exact WithTop.coe_lt_coe.mpr hl
  rintro ⟨⟨e, f | m⟩, h⟩
  · refine ⟨t (.event f), M.arr_self _ _, ?_⟩
    rcases (show Q.Misses e f ∨ (Q.chain f = Q.chain e ∧ f < e) from h) with h | ⟨hc, hf⟩
    · exact (WithTop.coe_lt_coe.mpr (te f).2).trans
        ((hm e f h).trans_le (M.arr_mono (te e).1.le))
    · exact local_lt _ _ (congrArg O.line hc) (lt_of_lt_of_le (show (t (.event f) : ℝ) < u f from
        (te f).2) ((ho _ _ hc hf).trans (show (l e : ℝ) ≤ t (.event e) from (te e).1.le)))
  · change m.val.2 = e at h
    subst e
    have hlt := (M.arr_mono (ts m).2.le).trans_lt (hv' m)
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
    refine ⟨s, hs.symm, ?_⟩
    exact (hs.trans_lt hlt).trans (local_lt _ (t (.event m.val.2)) rfl (te _).1)

/-- One ordered sequence of early sends for each event, each preserving
every outgoing miss. -/
private theorem choose_sends (O : Occurrence Q M)
    (t : ∀ i : Op Q b, M.clock (line O (thread i)))
    (get : ∀ y : Edge Q, M.clock (O.line (chain y.val.2)))
    (hm : ∀ y, get y < M.arr _ (O.line (chain y.val.2)) (t (.event y.val.1))) :
    ∃ hi : ∀ e, ℕ → M.clock (O.line (Q.chain e)), (∀ e, StrictMono (hi e)) ∧
      (∀ e i, hi e i < t (.event e)) ∧
      (∀ y : Edge Q, get y < M.arr _ (O.line (chain y.val.2)) (hi y.val.1 (idx y))) := by
  classical
  have room (e : Q.Event) (y : Edge Q) :
      ∃ s < t (.event e), y.val.1 = e → get y < M.arr _ (O.line (chain y.val.2)) s := by
    by_cases h : y.val.1 = e
    · subst e
      obtain ⟨s, hs, hs'⟩ := M.exists_lt_lt_arr (hm y)
      exact ⟨s, hs, fun _ => hs'⟩
    · obtain ⟨s, hs⟩ := exists_lt (t (.event e))
      exact ⟨s, hs, fun h' => (h h').elim⟩
  choose s hs hs' using room
  let := Fintype.ofFinite (Edge Q)
  have exists_send (e : Q.Event) : ∃ g : ℕ → M.clock (O.line (Q.chain e)), StrictMono g ∧
      (∀ i, g i < t (.event e)) ∧
      ∀ y : Edge Q, y.val.1 = e → get y < M.arr _ (O.line (chain y.val.2)) (g (idx y)) := by
    obtain ⟨a, ha, ha'⟩ := Order.exists_between_finsets (Finset.univ.image (s e)) {t (.event e)}
      (by
        simp only [Finset.mem_image, Finset.mem_singleton]
        rintro _ ⟨y, _, rfl⟩ _ rfl
        exact hs e y)
    obtain ⟨g, hg, hg'⟩ := exists_strictMono_between (A := ℕ) (ha' _ (Finset.mem_singleton_self _))
    refine ⟨g, hg, fun i => (hg' i).2, fun y h => (hs' e y h).trans_le (M.arr_mono ?_)⟩
    exact (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))).le.trans (hg' _).1.le
  choose hi h1 h2 h3 using exists_send
  exact ⟨hi, h1, h2, fun y => h3 _ y rfl⟩

private theorem ordered (t : Op Q b → ℝ)
    (h₁ : ∀ m, t (.recv m) < t (.send m))
    (h₂ : ∀ y, t (.get y) < t (.lo y))
    (h₃ : ∀ y h, t (.lo y) < t (.check y h))
    (h₄ : ∀ y, t (.hi y) < t (.event y.val.1))
    (h₅ : ∀ y z : Edge Q, y.val.1 = z.val.1 → idx y < idx z → t (.hi y) < t (.hi z))
    (i j : Op Q b) (hb : (program Q b).Before i j) : t i < t j := by
  obtain ⟨ht, ho⟩ := hb
  change thread i = thread j at ht
  change key i < key j at ho
  cases i <;> cases j <;> simp [thread] at ht <;>
    simp [key, Prod.Lex.toLex_lt_toLex] at ho
  all_goals try subst_vars
  all_goals try exact (lt_irrefl _ ho).elim
  all_goals try first | exact h₁ _ | exact h₂ _ | exact h₃ _ _ | exact h₄ _
  · exact (h₂ _).trans (h₃ _ _)
  · exact h₅ _ _ ht ho

/-- Both programs can run with the same placements. All the auxiliary
registers end at one, and the optional reads of these registers return one. -/
public theorem run (ha : Arrives M) (O : Occurrence Q M) :
    ∃ E : Execution (program Q b) M, E.Produces outcome ∧
      ∀ y : Edge Q, E.Final (.inr y) 1 := by
  classical
  obtain ⟨t, hn, hs, hget⟩ := choose_writers (b := b) O
  choose get hget hmiss using hget
  obtain ⟨hi, hmono, hhi, hh⟩ := choose_sends O t get hmiss
  have later (y : Edge Q) :
      ∃ s : M.clock (O.line (chain y.val.2)),
        M.arr _ (O.line (chain y.val.2)) (hi y.val.1 (idx y)) = s ∧ get y < s := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
      (ha _ (O.line (chain y.val.2)) (hi y.val.1 (idx y)))
    exact ⟨s, hs.symm, WithTop.coe_lt_coe.mp ((hh y).trans_eq hs.symm)⟩
  choose check hc hgc using later
  choose lo hgl hlc using fun y => exists_between (hgc y)
  let time : ∀ i : Op Q b, M.clock (line O (thread i))
    | .event e => t (.event e)
    | .recv m => t (.event m.val.1)
    | .send m => t (.send m)
    | .get y => get y
    | .lo y => lo y
    | .hi y => hi y.val.1 (idx y)
    | .check y _ => check y
  have ord : ∀ i j, (program Q b).Before i j → (time i : ℝ) < time j := by
    apply ordered (fun i => (time i : ℝ)) (fun m => hs m) (fun y => hgl y)
      (fun y _ => hlc y) (fun y => hhi _ _)
    have heq (e f : Q.Event) (h : e = f) (i j) (hl : i < j) : (hi e i : ℝ) < hi f j := by
      subst e
      exact hmono f hl
    exact fun y z he hl => heq _ _ he _ _ hl
  have tw (n : Node Q) : time (writer n) = t (writer n) := by cases n <;> rfl
  have hl (y : Edge Q) :
      M.arr _ (place O (.inr y)) (time (.lo y)) <
      M.arr _ (place O (.inr y)) (time (.hi y)) := by
    exact ((M.arr_self _ (lo y)).trans_lt (WithTop.coe_lt_coe.mpr (hlc y))).trans_eq (hc y).symm
  have ne : ∀ r i j, (program Q b).IsWrite i r → (program Q b).IsWrite j r → i ≠ j →
      ∀ s : M.clock (place O r), M.arr _ (place O r) (time i) = s →
        M.arr _ (place O r) (time j) ≠ s := by
    intro r i j wi wj hij s ei ej
    rcases r with p | y
    · obtain ⟨n, _, rfl⟩ := chain_writer (i := i) (p := p) wi
      obtain ⟨m, _, rfl⟩ := chain_writer (i := j) (p := p) wj
      rw [tw] at ei ej
      exact hn _ _ _ wi wj hij s ei ej
    · rcases aux_writer (i := i) (y := y) wi with rfl | rfl <;>
        rcases aux_writer (i := j) (y := y) wj with rfl | rfl
      · exact hij rfl
      · exact (hl y).ne (ei.trans ej.symm)
      · exact (hl y).ne (ej.trans ei.symm)
      · exact hij rfl
  let E : Execution (program Q b) M := ⟨line O, place O, time, ord, ne⟩
  refine ⟨E, replay E ?_ ?_ hl ?_ ha⟩
  · exact fun m => ⟨rfl, t (.event m.val.1), M.arr_self _ _, rfl⟩
  · intro y
    refine ⟨rfl, get y, ?_, rfl⟩
    change M.arr _ (O.line (chain y.val.2)) (time (writer y.val.2)) = _
    rw [tw]
    exact hget y
  · exact fun y _ => ⟨check y, hc y, (M.arr_self _ _).le⟩

end PhysicalMemory.Recall
