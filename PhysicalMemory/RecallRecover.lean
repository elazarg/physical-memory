module

public import PhysicalMemory.RecallFinal
public import PhysicalMemory.RecallProgram

/-!
# Recovering a pattern from its register tests

Each event occurs at the landing of its write. A helper that reads a tag
before writing a zero tests a strict miss. The later landing of the one
is certified by a final value or by the helper's second read.
-/

namespace PhysicalMemory.Recall

variable {P : Program} {M : World} {E : Execution P M}

private noncomputable def moment (ha : Arrives M) (E : Execution P M) (r : P.Reg) (w : P.Op) :
    M.clock (E.regLine r) :=
  (WithTop.ne_top_iff_exists.mp (show E.land r w ≠ ⊤ from ha _ _ _)).choose

private theorem land_moment (ha : Arrives M) (r : P.Reg) (w : P.Op) :
    E.land r w = moment ha E r w :=
  (WithTop.ne_top_iff_exists.mp (show E.land r w ≠ ⊤ from ha _ _ _)).choose_spec.symm

/-- A nonzero tag with a unique writer on another thread cannot be forwarded. -/
private theorem remote {i w : P.Op} {r : P.Reg} {v : ℕ} (h : E.Returns r i v)
    (hv : v ≠ 0) (hu : ∀ j, P.act j = .write r v → j = w) (ht : P.thread w ≠ P.thread i) :
    E.Known r w i ∧ ∀ j, P.IsWrite j r → P.Before j i → E.land r j ≤ E.land r w := by
  rcases h with ⟨j, hj, hb, -⟩ | ⟨ho, ⟨j, hj, hk, hm⟩ | ⟨he, -⟩⟩
  · obtain rfl := hu j hj
    exact (ht hb.1).elim
  · obtain rfl := hu j hj
    exact ⟨hk, fun j hw hb => hm j hw (ho j hw hb)⟩
  · exact (hv he).elim

private theorem before_land {i j : P.Op} (hb : P.Before i j) (r : P.Reg) :
    E.land r i ≤ E.land r j := by
  have h (p q : M.Line) (s : M.clock p) (t : M.clock q) (hp : p = q) (ht : (s : ℝ) < t) :
      M.arr p (E.regLine r) s ≤ M.arr q (E.regLine r) t := by
    subst q
    exact M.arr_mono ht.le
  exact h _ _ _ _ (congrArg E.line hb.1) (E.time_lt _ _ hb)

/-- The relay through a reader cannot beat the direct signal. -/
private theorem via_read (ha : Arrives M) {r : P.Reg} {w i j : P.Op}
    (hk : E.Known r w i) (hb : P.Before i j) (s : P.Reg) :
    M.arr _ (E.regLine s) (moment ha E r w) ≤ E.land s j := by
  obtain ⟨t, ht, hk⟩ := hk
  obtain rfl := WithTop.coe_injective (ht.symm.trans (land_moment ha r w))
  exact (M.arr_le_of_arr_le hk _).trans (before_land hb s)

/-- Suppose a signal from `a` arrives by `b`. A signal carrying the one
could follow that route and then the route through the reader of `b`.
It would arrive by the time the zero lands. -/
private theorem forced_miss (ha : Arrives M) {r s y : P.Reg} {a b i u v : P.Op}
    (h₁ : P.Before u a) (hk : E.Known s b i) (h₀ : P.Before i v)
    (hlt : E.land y v < E.land y u) :
    moment ha E s b < M.arr _ (E.regLine s) (moment ha E r a) := by
  apply lt_of_not_ge
  intro h
  apply hlt.not_ge
  exact (before_land h₁ y).trans
    ((M.arr_le_of_arr_le (land_moment (E := E) ha r a).le _).trans
      ((M.arr_le_of_arr_le h _).trans (via_read ha hk h₀ y)))

private theorem same_line_lt {p q : M.Line} {s : M.clock p} {t : M.clock q}
    (h : p = q) (hlt : s < M.arr q p t) : (s : ℝ) < t := by
  subst q
  rw [M.arr_self] at hlt
  exact (WithTop.coe_lt_coe (α := M.clock p)).mp hlt

variable {Q : Pattern} {b : Bool}

private theorem tag_unique (n : Node Q) (i : Op Q b)
    (h : act i = .write (.inl (chain n)) (tag n)) : i = writer n := by
  cases i with
  | event e => exact congrArg writer (tag_inj (Action.write.inj h).2)
  | send m => exact congrArg writer (tag_inj (Action.write.inj h).2)
  | _ => simp [act] at h

private theorem hi_unique (y : Edge Q) (i : Op Q b)
    (h : act i = .write (.inr y) 1) : i = .hi y := by
  cases i <;> simp [act] at h
  rw [h]

private theorem other_thread (n : Node Q) (y : Edge Q) :
    thread (writer (b := b) n) ≠ thread (Op.get (b := b) y) := by
  cases n <;> simp [writer, thread]

/-- If one is final or the helper reads back one, the write of one
landed strictly after the helper's zero. -/
private theorem land_lo_hi (ha : Arrives M) (E : Execution (program Q b) M)
    (hv : E.Produces outcome) (hf : b = false → ∀ y : Edge Q, E.Final (.inr y) 1)
    (y : Edge Q) : E.land (.inr y) (.lo y) < E.land (.inr y) (.hi y) := by
  have hw : (program Q b).IsWrite (.lo y) (.inr y) := ⟨0, rfl⟩
  apply lt_of_le_of_ne
  · by_cases hb : b = true
    · have h := remote (P := program Q b) (w := .hi y) (hv (.check y hb) (.inr y) rfl)
        Nat.one_ne_zero (hi_unique y) (by intro e; cases e)
      exact h.2 _ hw (before_check y hb)
    · rcases hf (Bool.eq_false_iff.mpr hb) y with ⟨i, hi, _, hm⟩ | ⟨h, _⟩
      · obtain rfl := hi_unique y i hi
        exact hm _ hw
      · exact (Nat.one_ne_zero h).elim
  · intro he
    exact E.land_ne _ _ _ hw ⟨1, rfl⟩ (by intro h; cases h) _
      (land_moment ha _ _) (he.symm.trans (land_moment ha _ _))

/-- Recover the original pattern from either version of its test. All
placements in the execution may be chosen freely. -/
public theorem recover (ha : Arrives M) (E : Execution (program Q b) M) (hv : E.Produces outcome)
    (hf : b = false → ∀ y : Edge Q, E.Final (.inr y) 1) : Occurs Q M := by
  have compared (y : Edge Q) :
      moment ha E (.inl (chain y.val.2)) (writer y.val.2) <
        M.arr _ (E.regLine (.inl (chain y.val.2)))
          (moment ha E (.inl (Q.chain y.val.1)) (.event y.val.1)) := by
    have h := remote (P := program Q b) (w := writer y.val.2)
      (hv (.get y) (.inl (chain y.val.2)) rfl)
      (tag_pos y.val.2).ne' (tag_unique y.val.2) (other_thread y.val.2 y)
    exact forced_miss ha (before_hi y) h.1 (before_lo y) (land_lo_hi ha E hv hf y)
  refine ⟨⟨fun c => E.regLine (.inl c), fun e => moment ha E (.inl (Q.chain e)) (.event e),
    ?_, ?_, ?_⟩⟩
  · intro e f hc hlt
    let y : Edge Q := ⟨(f, .inl e), Or.inr ⟨hc, hlt⟩⟩
    exact same_line_lt (congrArg (fun c => E.regLine (.inl c)) hc) (compared y)
  · intro e f h
    -- The mark lands no earlier than a direct signal from e. Missing the
    -- mark on f's own register makes the comparison strict.
    let m : Mark Q := ⟨(e, f), h⟩
    let y : Edge Q := ⟨(f, .inr m), rfl⟩
    have hk := remote (P := program Q b) (w := .event e) (hv (.recv m) (.inl (Q.chain e)) rfl)
      (tag_pos (Q := Q) (.inl e)).ne' (tag_unique (Q := Q) (.inl e)) (by intro he; cases he)
    have h₁ := via_read ha hk.1 (before_send m) (.inl (Q.chain f))
    have h₂ : moment ha E (.inl (Q.chain f)) (.send m) <
        M.arr _ (E.regLine (.inl (Q.chain f))) (moment ha E (.inl (Q.chain f)) (.event f)) :=
      compared y
    rw [M.arr_self] at h₂
    exact (h₁.trans_eq (land_moment ha _ _)).trans_lt h₂
  · intro e f h
    exact compared ⟨(e, .inl f), Or.inl h⟩

end PhysicalMemory.Recall
