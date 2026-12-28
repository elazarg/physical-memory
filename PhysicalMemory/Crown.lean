module

public import PhysicalMemory.Sphere
public import PhysicalMemory.Geometry.Flat
public import PhysicalMemory.Geometry.UnitSphere
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Three threads that distinguish a line from a plane

The program of the introduction of the memory paper, with three threads and fifteen operations. Its reads can all
return `1` in `W(X)` if and only if the order `crown` of six events occurs over `X`, for every `X` with shortest
paths. In one direction this is true in every world, for all moments between certain operations (`Crown.events`). The
order occurs over a plane and over a circle, and it does not occur over a straight line.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-- The order of the events `a 0, a 1, a 2, b 0, b 1, b 2` with `a i < b j` for `i ≠ j`. -/
def crown : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Prop
  | .inl i, .inr j => i ≠ j
  | _, _ => False

/-- The thread `k`, counted modulo `3`, runs `write (x k) 1; write (y k) 1; read (y (k - 1)); write (x (k + 1)) 0;
read (x (k + 1))`. The registers `x k` and `y k` are `inl k` and `inr k`. Operations are pairs of a thread and a
position in it. -/
def crownProgram : Program where
  Thread := Fin 3
  Reg := Fin 3 ⊕ Fin 3
  Op := Fin 3 ×ₗ Fin 5
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstanceAs (Finite (Fin 3 × Fin 5))
  order := inferInstance
  thread o := (ofLex o).1
  act o := ![.write (.inl (ofLex o).1) 1, .write (.inr (ofLex o).1) 1, .read (.inr ((ofLex o).1 - 1)),
    .write (.inl ((ofLex o).1 + 1)) 0, .read (.inl ((ofLex o).1 + 1))] (ofLex o).2

instance {n : ℕ} : Nonempty (UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩

namespace Crown

/-- The operation of the thread `k` at the position `n`. -/
def op (k : Fin 3) (n : Fin 5) : crownProgram.Op := toLex (k, n)

theorem card_op : Nat.card crownProgram.Op = 15 := by
  change Nat.card (Fin 3 × Fin 5) = 15
  simp

theorem exists_op (o : crownProgram.Op) : ∃ k n, o = op k n := ⟨(ofLex o).1, (ofLex o).2, rfl⟩

theorem before_op {k k' : Fin 3} {n m : Fin 5} : crownProgram.Before (op k n) (op k' m) ↔ k = k' ∧ n < m := by
  refine and_congr_right fun h => ?_
  obtain rfl : k = k' := h
  exact (Prod.Lex.toLex_lt_toLex (x := (k, n)) (y := (k, m))).trans (by simp)

theorem write_x {o : crownProgram.Op} {j : Fin 3} {a : ℕ} (h : crownProgram.act o = .write (.inl j) a) :
    (o = op j 0 ∧ a = 1) ∨ ∃ k, k + 1 = j ∧ o = op k 3 ∧ a = 0 := by
  obtain ⟨k, n, rfl⟩ := exists_op o
  fin_cases n
  · have h : Action.write (Sum.inl k : Fin 3 ⊕ Fin 3) 1 = .write (.inl j) a := h
    simp only [Action.write.injEq, Sum.inl.injEq] at h
    exact .inl ⟨by rw [h.1]; rfl, h.2.symm⟩
  · have h : Action.write (Sum.inr k : Fin 3 ⊕ Fin 3) 1 = .write (.inl j) a := h
    simp at h
  · have h : Action.read (Sum.inr (k - 1) : Fin 3 ⊕ Fin 3) = .write (.inl j) a := h
    simp at h
  · have h : Action.write (Sum.inl (k + 1) : Fin 3 ⊕ Fin 3) 0 = .write (.inl j) a := h
    simp only [Action.write.injEq, Sum.inl.injEq] at h
    exact .inr ⟨k, h.1, rfl, h.2.symm⟩
  · have h : Action.read (Sum.inl (k + 1) : Fin 3 ⊕ Fin 3) = .write (.inl j) a := h
    simp at h

theorem write_y {o : crownProgram.Op} {j : Fin 3} {a : ℕ} (h : crownProgram.act o = .write (.inr j) a) :
    o = op j 1 := by
  obtain ⟨k, n, rfl⟩ := exists_op o
  fin_cases n
  · have h : Action.write (Sum.inl k : Fin 3 ⊕ Fin 3) 1 = .write (.inr j) a := h
    simp at h
  · have h : Action.write (Sum.inr k : Fin 3 ⊕ Fin 3) 1 = .write (.inr j) a := h
    simp only [Action.write.injEq, Sum.inr.injEq] at h
    rw [h.1]; rfl
  · have h : Action.read (Sum.inr (k - 1) : Fin 3 ⊕ Fin 3) = .write (.inr j) a := h
    simp at h
  · have h : Action.write (Sum.inl (k + 1) : Fin 3 ⊕ Fin 3) 0 = .write (.inr j) a := h
    simp at h
  · have h : Action.read (Sum.inl (k + 1) : Fin 3 ⊕ Fin 3) = .write (.inr j) a := h
    simp at h

/-! ### From the program to the order -/

/-- Let all reads return `1`, in any world. Let `A k` be a moment of the thread `k` between its first two writes, and
`B k` one between its first read and its last write. A signal from `A k` reaches `B k` and `B (k + 1)`, and not `B (k
- 1)`. The indices of the last two are shifted by one. -/
theorem events {M : World} {E : Execution crownProgram M} (hE : E.Produces fun _ => 1)
    {A B : ∀ k, M.clock (E.line k)} (hA : ∀ k, E.time (op k 0) < A k ∧ A k < E.time (op k 1))
    (hB : ∀ k, E.time (op k 2) < B k ∧ B k < E.time (op k 3)) (k : Fin 3) :
    A k < B k ∧ M.arr (E.line (k - 1)) (E.line k) (A (k - 1)) < B k ∧
      B k < M.arr (E.line (k + 1)) (E.line k) (A (k + 1)) := by
  let T (k : Fin 3) (n : Fin 5) : M.clock (E.line k) := E.time (op k n)
  have h12 : T k 1 < T k 2 := E.time_lt _ _ (before_op.2 ⟨rfl, by decide⟩)
  refine ⟨((hA k).2.trans h12).trans (hB k).1, ?_, lt_of_not_ge fun h => ?_⟩
  · have hne : ∀ k : Fin 3, k - 1 ≠ k := by decide
    obtain ⟨w, hw, h⟩ := (hE (op k 2) (.inr (k - 1)) rfl).exists_write one_ne_zero
    obtain rfl := write_y hw
    obtain ⟨ℓ, h1, h2⟩ := h.resolve_left fun h => hne k (before_op.1 h).1
    have h3 : M.arr (E.line (k - 1)) (E.line k) (T (k - 1) 1) ≤ T k 2 :=
      (M.arr_le_of_arr_le (le_of_eq h1) _).trans h2
    exact ((M.arr_mono (hA (k - 1)).2.le).trans h3).trans_lt (WithTop.coe_lt_coe.2 (hB k).1)
  · have hne : ∀ k : Fin 3, k + 1 ≠ k := by decide
    rcases hE (op k 4) (.inl (k + 1)) rfl with ⟨w, hw, hb, -⟩ | ⟨hown, ⟨w, hw, -, hmax⟩ | ⟨h0, -⟩⟩
    · obtain ⟨rfl, -⟩ | ⟨_, -, -, h0⟩ := write_x hw
      · exact hne k (before_op.1 hb).1
      · exact one_ne_zero h0
    · obtain ⟨rfl, -⟩ | ⟨_, -, -, h0⟩ := write_x hw
      · have h3 : crownProgram.IsWrite (op k 3) (.inl (k + 1)) := ⟨0, rfl⟩
        have h4 := hown _ h3 (before_op.2 ⟨rfl, by decide⟩)
        have h5 : M.arr (E.line k) (E.regLine (.inl (k + 1))) (T k 3) ≤
            M.arr (E.line (k + 1)) (E.regLine (.inl (k + 1))) (T (k + 1) 0) := hmax _ h3 h4
        have h6 : M.arr (E.line (k + 1)) (E.regLine (.inl (k + 1))) (T (k + 1) 0) ≤
            M.arr (E.line k) (E.regLine (.inl (k + 1))) (B k) :=
          M.arr_le_of_arr_le ((M.arr_mono (hA (k + 1)).1.le).trans h) _
        obtain ⟨ℓ, h7, -⟩ := h4
        have h7 : M.arr (E.line k) (E.regLine (.inl (k + 1))) (T k 3) = ℓ := h7
        have h8 : M.arr (E.line k) (E.regLine (.inl (k + 1))) (B k) ≠ ⊤ :=
          ne_top_of_le_ne_top (h7 ▸ WithTop.coe_ne_top) (M.arr_mono (hB k).2.le)
        exact (M.arr_lt (hB k).2 h8).not_ge (h5.trans h6)
      · exact one_ne_zero h0
    · exact one_ne_zero h0

variable {X : Type} [MetricSpace X]

/-- We take `a k` at the second write of the thread `k`, and `b k` at the first read of the thread `k - 1`. -/
theorem occursOver_of_possible [Nonempty X] (h : Possible (World.moving X) crownProgram fun _ => 1) :
    OccursOver X crown := by
  obtain ⟨E, hS, hE⟩ := exists_strict h
  have hthread : ∀ {k n m}, n < m → ReachEarly (E.opAt (op k n)) (E.opAt (op k m)) := fun h =>
    Body.reachEarly_at _ (E.time_lt _ _ (before_op.2 ⟨rfl, h⟩))
  -- the first read of the thread `k` returns `1`
  have h1 : ∀ k, ReachEarly (E.opAt (op (k - 1) 1)) (E.opAt (op k 2)) := by
    intro k
    obtain ⟨w, hw, h⟩ := (hE (op k 2) (.inr (k - 1)) rfl).exists_write one_ne_zero
    obtain rfl := write_y hw
    have hne : ∀ k : Fin 3, k - 1 ≠ k := by decide
    exact (E.reach_landAt _ _).trans_early
      (hS.reachEarly ⟨_, hw⟩ rfl (h.resolve_left fun h => hne k (before_op.1 h).1))
  -- the second read returns `1`
  have h2 : ∀ k, ¬ Reach (E.opAt (op (k + 1) 1)) (E.opAt (op k 2)) := by
    intro k h
    have hne : ∀ k : Fin 3, k + 1 ≠ k := by decide
    rcases hE (op k 4) (.inl (k + 1)) rfl with ⟨w, hw, hb, -⟩ | ⟨hown, ⟨w, hw, -, hmax⟩ | ⟨h0, -⟩⟩
    · obtain ⟨rfl, -⟩ | ⟨_, -, -, h0⟩ := write_x hw
      · exact hne k (before_op.1 hb).1
      · exact one_ne_zero h0
    · obtain ⟨rfl, -⟩ | ⟨_, -, -, h0⟩ := write_x hw
      · have h3 : crownProgram.IsWrite (op k 3) (.inl (k + 1)) := ⟨0, rfl⟩
        have h4 : ReachEarly (E.opAt (op (k + 1) 0)) (E.landAt (.inl (k + 1)) (op k 3)) :=
          (((hthread (n := 0) (m := 1) (by decide)).trans h).trans
            (hthread (n := 2) (m := 3) (by decide)).reach).trans (E.reach_landAt _ _)
        exact (coe_lt_coe'.2 ((Body.arrive_lt_iff _ _).2 h4)).not_ge
          (hmax _ h3 (hown _ h3 (before_op.2 ⟨rfl, by decide⟩)))
      · exact one_ne_zero h0
    · exact one_ne_zero h0
  let A (i : Fin 3) : ℝ × X := E.opAt (op i 1)
  let B (j : Fin 3) : ℝ × X := E.opAt (op (j - 1) 2)
  have hAB : ∀ i j, i ≠ j → ReachEarly (A i) (B j) := by
    have : ∀ i j : Fin 3, i ≠ j → j - 1 = i ∨ i = j - 1 - 1 := by decide
    intro i j hij
    rcases this i j hij with rfl | rfl
    exacts [hthread (by decide), h1 _]
  have hn : ∀ i, ¬ Reach (A i) (B i) := fun i h => by
    have hi : ∀ i : Fin 3, i - 1 + 1 = i := by decide
    have := h2 (i - 1)
    rw [hi] at this
    exact this h
  have hAA : ∀ i j, i ≠ j → ¬ Reach (A i) (A j) := fun i j hij h => hn i (h.trans_early (hAB j i hij.symm)).reach
  have hBB : ∀ i j, i ≠ j → ¬ Reach (B i) (B j) := fun i j hij h => hn j ((hAB j i hij.symm).trans h).reach
  have hBA : ∀ i j, ¬ Reach (B j) (A i) := fun i j h => by
    have : ∀ i j : Fin 3, ∃ m, m ≠ i ∧ m ≠ j := by decide
    obtain ⟨m, hi, hj⟩ := this i j
    exact hn m (((hAB m j hj).trans h).trans (hAB i m hi.symm).reach).reach
  have key : ∀ {e f : ℝ × X}, ¬ Reach e f → ¬ Reach f e → |f.1 - e.1| < dist e.2 f.2 := by
    intro e f h h'
    unfold Reach at h h'
    rw [dist_comm f.2] at h'
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨fun e => (Sum.elim A B e).1, fun e => (Sum.elim A B e).2, ?_, ?_⟩
  · rintro (i | i) (j | j) h
    exacts [h.elim, hAB i j h, h.elim, h.elim]
  · rintro (i | i) (j | j) hne h h'
    · have hne : i ≠ j := fun h => hne (congrArg _ h)
      exact key (hAA i j hne) (hAA j i hne.symm)
    · obtain rfl : i = j := not_not.1 h
      exact key (hn i) (hBA i i)
    · obtain rfl : j = i := not_not.1 h'
      exact key (hBA j j) (hn j)
    · have hne : i ≠ j := fun h => hne (congrArg _ h)
      exact key (hBB i j hne) (hBB j i hne.symm)

/-! ### From the order to the program -/

theorem arrive_rest {c : Body X} {s : ℝ} {p q : X} (h : c.pos s = p) :
    c.arrive (Body.atRest q) s = s + dist p q :=
  (c.arrive_eq_iff _).2 (by rw [h, add_sub_cancel_left]; rfl)

/-- The register `x j` is at rest at the place of `b j`, and `y j` at the place of `a j`. The thread `k` goes from the
event `a k` to the event `b (k + 1)` and remains there. -/
theorem possible_of_occursOver [Nonempty X] (hX : ShortestPaths X) (h : OccursOver X crown) :
    Possible (World.moving X) crownProgram fun _ => 1 := by
  obtain ⟨t, x, h1, h2⟩ := h
  let a (i : Fin 3) : X := x (.inl i)
  let b (i : Fin 3) : X := x (.inr i)
  let s (i : Fin 3) : ℝ := t (.inl i)
  let u (i : Fin 3) : ℝ := t (.inr i)
  have hab : ∀ i j, i ≠ j → dist (a i) (b j) < u j - s i := fun i j h => h1 (.inl i) (.inr j) h
  have haa : ∀ i, u i < s i + dist (a i) (b i) := fun i => by
    have := (abs_lt.1 (h2 (.inl i) (.inr i) Sum.inl_ne_inr (fun h => h rfl) id)).2
    change u i - s i < dist (a i) (b i) at this
    linarith
  -- the two writes to `x j` land in this order
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ i, u i + 2 * ε < s i + dist (a i) (b i) := by
    obtain ⟨m, hm⟩ := Finite.exists_min fun i => s i + dist (a i) (b i) - u i
    have := haa m
    exact ⟨(s m + dist (a m) (b m) - u m) / 3, by linarith, fun i => by linarith [hm i]⟩
  let D (i : Fin 3) : ℝ := s i + dist (a i) (b i)
  have hne : ∀ k : Fin 3, k ≠ k + 1 := by decide
  let T (k : Fin 3) : Fin 5 → ℝ := ![s k - ε, s k, u (k + 1), u (k + 1) + ε, D (k + 1)]
  have hsu : ∀ k, dist (a k) (b (k + 1)) < u (k + 1) - s k := fun k => hab _ _ (hne k)
  have hT : ∀ k, StrictMono (T k) := fun k => Fin.strictMono_iff_lt_succ.2 fun n => by
    have h3 := (dist_nonneg (x := a k) (y := b (k + 1))).trans_lt (hsu k)
    have h4 : u (k + 1) + 2 * ε < D (k + 1) := hε' (k + 1)
    fin_cases n
    · change s k - ε < s k; linarith
    · change s k < u (k + 1); linarith
    · change u (k + 1) < u (k + 1) + ε; linarith
    · change u (k + 1) + ε < D (k + 1); linarith
  let Z (k : Fin 3) : Fin 5 → X := ![a k, a k, b (k + 1), b (k + 1), b (k + 1)]
  have hbody : ∀ k, ∃ c : Body X, ∀ n, c.pos (T k n) = Z k n := by
    refine fun k => exists_body_through hX (T k) (Z k) (fun n m hnm => ?_) fun n m h => by rw [(hT k).injective h]
    have h3 : 0 < T k m - T k n := sub_pos.2 hnm
    have h4 : ∀ {n m : Fin 5}, n ≤ 1 → 2 ≤ m → dist (a k) (b (k + 1)) < T k m - T k n := fun {n m} hn hm => by
      have h5 : T k n ≤ s k := (hT k).monotone hn
      have h6 : u (k + 1) ≤ T k m := (hT k).monotone hm
      linarith [hsu k]
    have h7 : n < m := (hT k).lt_iff_lt.1 hnm
    have h8 : ∀ n m : Fin 5, n < m → (n ≤ 1 ∧ 2 ≤ m) ∨ (n = 0 ∧ m = 1) ∨ (2 ≤ n ∧ 2 ≤ m) := by decide
    have ha : ∀ n : Fin 5, n ≤ 1 → Z k n = a k := fun n hn => by
      fin_cases n
      exacts [rfl, rfl, absurd hn (by decide), absurd hn (by decide), absurd hn (by decide)]
    have hb : ∀ n : Fin 5, 2 ≤ n → Z k n = b (k + 1) := fun n hn => by
      fin_cases n
      exacts [absurd hn (by decide), absurd hn (by decide), rfl, rfl, rfl]
    rcases h8 n m h7 with ⟨h, h'⟩ | ⟨rfl, rfl⟩ | ⟨h, h'⟩
    · rw [ha n h, hb m h']; exact h4 h h'
    · rw [ha 0 (by decide), ha 1 le_rfl, dist_self]; exact h3
    · rw [hb n h, hb m h', dist_self]; exact h3
  choose c hc using hbody
  let reg : crownProgram.Reg → Body X := Sum.elim (fun j => Body.atRest (b j)) fun j => Body.atRest (a j)
  -- when the writes land
  have l1 : ∀ j, (c j).arrive (reg (.inl j)) (T j 0) = D j - ε := fun j => by
    refine (arrive_rest (hc j 0)).trans ?_
    change s j - ε + dist (a j) (b j) = s j + dist (a j) (b j) - ε
    ring
  have l0 : ∀ k, (c k).arrive (reg (.inl (k + 1))) (T k 3) = u (k + 1) + ε := fun k => by
    refine (arrive_rest (hc k 3)).trans ?_
    change u (k + 1) + ε + dist (b (k + 1)) (b (k + 1)) = _
    rw [dist_self, add_zero]
  have l2 : ∀ j, (c j).arrive (reg (.inr j)) (T j 1) = s j := fun j => by
    refine (arrive_rest (hc j 1)).trans ?_
    change s j + dist (a j) (a j) = _
    rw [dist_self, add_zero]
  have hD : ∀ j, u j + ε < D j - ε := fun j => by have : u j + 2 * ε < D j := hε' j; linarith
  let E : Execution crownProgram (World.moving X) :=
    { line := c
      regLine := reg
      time := fun o => ⟨T (ofLex o).1 (ofLex o).2, trivial⟩
      time_lt := fun o o' h => by
        obtain ⟨k, n, rfl⟩ := exists_op o
        obtain ⟨k', m, rfl⟩ := exists_op o'
        obtain ⟨hk, h3⟩ := before_op.1 h
        subst hk
        exact hT k h3
      land_ne := by
        intro r w w' hw hw' hne ℓ hℓ hℓ'
        have h3 : (c (ofLex w).1).arrive (reg r) (T (ofLex w).1 (ofLex w).2) =
            (c (ofLex w').1).arrive (reg r) (T (ofLex w').1 (ofLex w').2) :=
          congrArg Subtype.val (WithTop.coe_injective (hℓ.trans hℓ'.symm))
        obtain ⟨v, hw⟩ := hw
        obtain ⟨v', hw'⟩ := hw'
        obtain j | j : Fin 3 ⊕ Fin 3 := r
        · obtain ⟨rfl, -⟩ | ⟨k, rfl, rfl, -⟩ := write_x hw <;> obtain ⟨rfl, -⟩ | ⟨k', hk, rfl, -⟩ := write_x hw'
          · exact hne rfl
          · subst hk
            exact (hD (k' + 1)).ne ((l0 k').symm.trans (h3.symm.trans (l1 _)))
          · exact (hD (k + 1)).ne ((l0 k).symm.trans (h3.trans (l1 _)))
          · exact hne (by rw [add_right_cancel hk])
        · exact hne ((write_y hw).trans (write_y hw').symm) }
  have hknown : ∀ r k n k' m, E.Known r (op k n) (op k' m) ↔
      dist ((reg r).pos ((c k).arrive (reg r) (T k n))) (Z k' m) ≤ T k' m - (c k).arrive (reg r) (T k n) :=
    fun r k n k' m => by rw [← hc k' m]; exact Execution.known_iff_reach
  refine ⟨E, fun o r ho => ?_⟩
  obtain ⟨k, n, rfl⟩ := exists_op o
  have hw : ∀ {r v}, crownProgram.act (op k n) = .write r v → False := fun h => by
    rw [h] at ho; cases ho
  fin_cases n
  · exact (hw rfl).elim
  · exact (hw rfl).elim
  · obtain rfl : Sum.inr (k - 1) = r := Action.read.inj ho
    refine Execution.returns_of_unique (w := op (k - 1) 1) rfl (fun _ ⟨_, h⟩ => write_y h) ((hknown _ _ _ _ _).2 ?_)
    rw [l2]
    change dist (a (k - 1)) (b (k + 1)) ≤ u (k + 1) - s (k - 1)
    exact (hab _ _ ((by decide : ∀ k : Fin 3, k - 1 ≠ k + 1) k)).le
  · exact (hw rfl).elim
  · obtain rfl : Sum.inl (k + 1) = r := Action.read.inj ho
    have k1 : E.Known (.inl (k + 1)) (op (k + 1) 0) (op k 4) := (hknown _ _ _ _ _).2 (by
      rw [l1]
      change dist (b (k + 1)) (b (k + 1)) ≤ D (k + 1) - (D (k + 1) - ε)
      rw [dist_self]; linarith)
    have k0 : E.Known (.inl (k + 1)) (op k 3) (op k 4) := (hknown _ _ _ _ _).2 (by
      rw [l0]
      change dist (b (k + 1)) (b (k + 1)) ≤ D (k + 1) - (u (k + 1) + ε)
      rw [dist_self]; linarith [hD (k + 1)])
    refine .inr ⟨fun w ⟨v, hw⟩ _ => ?_, .inl ⟨op (k + 1) 0, rfl, k1, fun w ⟨v, hw⟩ _ => ?_⟩⟩
    · obtain ⟨rfl, -⟩ | ⟨k', hk, rfl, -⟩ := write_x hw
      · exact k1
      · obtain rfl := add_right_cancel hk; exact k0
    · obtain ⟨rfl, -⟩ | ⟨k', hk, rfl, -⟩ := write_x hw
      · exact le_rfl
      · obtain rfl := add_right_cancel hk
        refine coe_le_coe'.2 ?_
        change (c k').arrive (reg (.inl (k' + 1))) (T k' 3) ≤ (c (k' + 1)).arrive (reg (.inl (k' + 1))) (T (k' + 1) 0)
        rw [l0, l1]; exact (hD _).le

/-- The program tests the order. -/
theorem possible_iff [Nonempty X] (hX : ShortestPaths X) :
    Possible (World.moving X) crownProgram (fun _ => 1) ↔ OccursOver X crown :=
  ⟨occursOver_of_possible, possible_of_occursOver hX⟩

/-! ### The line, the plane and the circle -/

/-- On a line a signal can go from one event to another if both `t - x` and `t + x` do not decrease. For two of the
three pairs `a i, b i` the same one of these numbers decreases. -/
theorem not_occursOver_line : ¬ OccursOver ℝ crown := by
  rintro ⟨t, x, h1, h2⟩
  let p (e : Fin 3 ⊕ Fin 3) : Bool → ℝ := fun c => if c then t e - x e else t e + x e
  have hlt : ∀ i j, i ≠ j → ∀ c, p (.inl i) c < p (.inr j) c := fun i j h c => by
    have := abs_lt.1 ((Real.dist_eq _ _).symm.trans_lt (h1 (.inl i) (.inr j) h))
    cases c <;> simp only [p, Bool.false_eq_true, ite_true, ite_false] <;> linarith
  have hgt : ∀ i, ∃ c, p (.inr i) c < p (.inl i) c := fun i => by
    have h := (abs_lt.1 (h2 (.inl i) (.inr i) Sum.inl_ne_inr (fun h => h rfl) id)).2
    rw [Real.dist_eq] at h
    rcases lt_abs.1 h with h | h
    · exact ⟨false, by simp only [p, Bool.false_eq_true, ite_false]; linarith⟩
    · exact ⟨true, by simp only [p, ite_true]; linarith⟩
  choose c hc using hgt
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have h3 := hc j
  rw [← h] at h3
  linarith [hc i, hlt i j hij (c i), hlt j i hij.symm (c i)]

/-- The events `a i` at one time and the events `b i` at a later time. -/
theorem occursOver_of_dist (a b : Fin 3 → X) (T : ℝ) (h : ∀ i j, i ≠ j → dist (a i) (b j) < T)
    (h' : ∀ i, T < dist (a i) (b i)) : OccursOver X crown := by
  have hT : 0 < T := dist_nonneg.trans_lt (h 0 1 (by decide))
  refine ⟨Sum.elim (fun _ => 0) fun _ => T, Sum.elim a b, ?_, ?_⟩
  · rintro (i | i) (j | j) hij
    · exact hij.elim
    · simpa using h i j hij
    · exact hij.elim
    · exact hij.elim
  · rintro (i | i) (j | j) hne h3 h4
    · have hne : i ≠ j := fun h => hne (congrArg _ h)
      simpa using fun h5 : a i = a j => (h' i).not_gt (h5 ▸ h j i hne.symm)
    · obtain rfl : i = j := not_not.1 h3
      simpa [abs_of_pos hT] using h' i
    · obtain rfl : j = i := not_not.1 h4
      simpa [abs_of_pos hT, dist_comm] using h' j
    · have hne : i ≠ j := fun h => hne (congrArg _ h)
      simpa using fun h5 : b i = b j => (h' i).not_gt (h5 ▸ h i j hne)

/-- The corners of a triangle with equal sides on the unit circle. -/
noncomputable def corner (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  !₂[![0, -(√3 / 2), √3 / 2] i, ![1, -(1 / 2), -(1 / 2)] i]

theorem inner_corner (i j : Fin 3) : inner ℝ (corner i) (corner j) = if i = j then 1 else -(1 / 2 : ℝ) := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [corner, PiLp.inner_apply, Fin.sum_univ_two,
    EuclideanSpace.norm_sq_eq] <;> nlinarith

theorem norm_corner (i : Fin 3) : ‖corner i‖ = 1 := by
  have h := inner_corner i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem norm_corner_add (i j : Fin 3) : ‖corner i + corner j‖ = if i = j then 2 else 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by split_ifs <;> norm_num)).1 ?_
  rw [norm_add_sq_real, norm_corner, norm_corner, inner_corner]
  split_ifs <;> norm_num

/-- The figure in the introduction: `b i` is opposite to `a i`. -/
theorem occursOver_plane : OccursOver (EuclideanSpace ℝ (Fin 2)) crown := by
  refine occursOver_of_dist corner (fun i => -corner i) (3 / 2) (fun i j h => ?_) fun i => ?_ <;>
    rw [dist_eq_norm, sub_neg_eq_add, norm_corner_add]
  · rw [ite_eq_right h]; norm_num
  · rw [ite_eq_left rfl]; norm_num

/-- The same events on the circle, with the length of the shortest arc as distance. -/
theorem occursOver_circle : OccursOver (UnitSphere (EuclideanSpace ℝ (Fin 2))) crown := by
  have hd : ∀ i j, dist (⟨corner i, norm_corner i⟩ : UnitSphere (EuclideanSpace ℝ (Fin 2)))
      ⟨-corner j, by rw [norm_neg, norm_corner]⟩ = Real.arccos (if i = j then -1 else 1 / 2) := fun i j => by
    change InnerProductGeometry.angle (corner i) (-corner j) = _
    rw [InnerProductGeometry.angle, norm_neg, norm_corner, norm_corner, mul_one, div_one, inner_neg_right, inner_corner]
    split_ifs <;> norm_num
  refine occursOver_of_dist (fun i => ⟨corner i, norm_corner i⟩)
    (fun i => ⟨-corner i, by rw [norm_neg, norm_corner]⟩) (3 / 2) (fun i j h => ?_) fun i => ?_ <;> rw [hd]
  · rw [ite_eq_right h, ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    linarith [Real.pi_lt_d2]
  · rw [ite_eq_left rfl, Real.arccos_neg_one]
    linarith [Real.pi_gt_three]

theorem possible_plane : Possible (World.moving (EuclideanSpace ℝ (Fin 2))) crownProgram fun _ => 1 :=
  possible_of_occursOver shortestPaths_of_normedSpace occursOver_plane

theorem not_possible_line : ¬ Possible (World.moving ℝ) crownProgram fun _ => 1 := fun h =>
  not_occursOver_line (occursOver_of_possible h)

theorem possible_circle : Possible (World.moving (UnitSphere (EuclideanSpace ℝ (Fin 2)))) crownProgram fun _ => 1 :=
  possible_of_occursOver (UnitSphere.shortestPaths fun v => UnitSphere.exists_orthogonal (by simp) v) occursOver_circle

end Crown

end PhysicalMemory
