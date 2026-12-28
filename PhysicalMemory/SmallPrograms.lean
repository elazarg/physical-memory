module

public import PhysicalMemory.Examples
public import PhysicalMemory.NoBound
public import PhysicalMemory.StoreBuffering
public import PhysicalMemory.Sphere
public import PhysicalMemory.TSO
public import PhysicalMemory.ReleaseAcquire

/-!
# Two small programs

The program with five operations after Proposition 4.2 of the memory paper, in which one register is read twice, and
message passing from Section 6.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-! ### Two reads of one register -/

/-- One thread runs `x := 1; y := 1` and another `read y; read x; read x`. The registers `x` and `y` are `false` and
`true`. -/
def twoReads : Program where
  Thread := Bool
  Reg := Bool
  Op := Fin 5
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := inferInstance
  thread := ![false, false, true, true, true]
  act := ![.write false 1, .write true 1, .read true, .read false, .read false]

/-- The reads return `1`, `0`, `1`, in this order. -/
def twoReadsOutcome : twoReads.Op → ℕ := ![1, 1, 1, 0, 1]

namespace TwoReads

theorem card_op : Nat.card twoReads.Op = 5 := by
  change Nat.card (Fin 5) = 5
  simp

theorem write_x {w : twoReads.Op} {a : ℕ} (h : twoReads.act w = .write false a) : w = (0 : Fin 5) := by
  change Fin 5 at w
  fin_cases w <;> first | rfl | cases h

theorem write_y {w : twoReads.Op} {a : ℕ} (h : twoReads.act w = .write true a) : w = (1 : Fin 5) := by
  change Fin 5 at w
  fin_cases w <;> first | rfl | cases h

/-- The places of two bodies at distance one. -/
abbrev TwoPlaces : Type := ({0, 1} : Set ℝ)

instance : Nonempty TwoPlaces := ⟨⟨0, .inl rfl⟩⟩

def zero : TwoPlaces := ⟨0, .inl rfl⟩
def one : TwoPlaces := ⟨1, .inr rfl⟩

theorem dist_zero_one : dist zero one = 1 := by
  change |(0 : ℝ) - 1| = 1; norm_num

theorem dist_one_zero : dist one zero = 1 := (dist_comm _ _).trans dist_zero_one

/-- The register `x` is at `one`, and everything else is at `zero`. The write to `x` is known at `zero` at the time
`2`. -/
theorem possible_rest : Possible (World.rest TwoPlaces) twoReads twoReadsOutcome := by
  let t : Fin 5 → ℝ := ![0, 1 / 4, 1 / 2, 1, 3]
  have ht : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun n => by
    fin_cases n
    · change (0 : ℝ) < 1 / 4; norm_num
    · change (1 / 4 : ℝ) < 1 / 2; norm_num
    · change (1 / 2 : ℝ) < 1; norm_num
    · change (1 : ℝ) < 3; norm_num
  let reg : Bool → TwoPlaces := fun r => if r then zero else one
  let E : Execution twoReads (World.rest TwoPlaces) :=
    { line := fun _ => zero
      regLine := reg
      time := fun o => ⟨t o, trivial⟩
      time_lt := fun o o' h => ht h.2
      land_ne := by
        rintro (_ | _) w w' ⟨_, h⟩ ⟨_, h'⟩ hne
        · exact absurd ((write_x h).trans (write_x h').symm) hne
        · exact absurd ((write_y h).trans (write_y h').symm) hne }
  have hk : ∀ (r : Bool) (w i : Fin 5), E.Known r w i ↔ t w + dist zero (reg r) + dist (reg r) zero ≤ t i := by
    intro r w i
    constructor
    · rintro ⟨ℓ, h1, h2⟩
      obtain rfl := WithTop.coe_injective h1
      exact (coe_le_coe' (s := t w + dist zero (reg r) + dist (reg r) zero) (t := t i)).1 h2
    · exact fun h => ⟨_, rfl, (coe_le_coe' (s := t w + dist zero (reg r) + dist (reg r) zero) (t := t i)).2 h⟩
  have hkx : ∀ i : Fin 5, E.Known false (0 : Fin 5) i ↔ 2 ≤ t i := fun i => by
    refine (hk false 0 i).trans ?_
    change (0 : ℝ) + dist zero one + dist one zero ≤ t i ↔ _
    rw [dist_zero_one, dist_one_zero]; norm_num
  refine ⟨E, fun (i : Fin 5) r hi => ?_⟩
  fin_cases i
  · cases hi
  · cases hi
  · obtain rfl : true = r := Action.read.inj hi
    refine Execution.returns_of_unique (w := (1 : Fin 5)) rfl (fun _ ⟨_, h⟩ => write_y h) ((hk true 1 2).2 ?_)
    change (1 / 4 : ℝ) + dist zero zero + dist zero zero ≤ 1 / 2
    rw [dist_self]; norm_num
  · obtain rfl : false = r := Action.read.inj hi
    refine .inr ⟨fun w ⟨_, h⟩ hb => ?_, .inr ⟨rfl, fun w ⟨_, h⟩ => ?_⟩⟩ <;> obtain rfl := write_x h
    · exact Bool.noConfusion hb.1
    · refine (hkx 3).not.2 ?_
      change ¬ (2 : ℝ) ≤ 1; norm_num
  · obtain rfl : false = r := Action.read.inj hi
    refine Execution.returns_of_unique (w := (0 : Fin 5)) rfl (fun _ ⟨_, h⟩ => write_x h) ((hkx 4).2 ?_)
    change (2 : ℝ) ≤ 3; norm_num

theorem line_eq_of_isolatedArr {L : Type} {p q : L} {s : (univ : Set ℝ)} (h : isolatedArr p q s ≠ ⊤) : p = q := by
  by_contra hne; exact h (isolatedArr_ne hne s)

/-- Without signals between lines the reads of `1` require that everything is on one line. Then the write to `x` is
known to the first read of `x`. -/
theorem not_possible_isolated {L : Type} [Nonempty L] : ¬ Possible (World.isolated L) twoReads twoReadsOutcome := by
  rintro ⟨E, hE⟩
  let p : L := E.line false
  let q : L := E.line true
  let reg : Bool → L := E.regLine
  let t : Fin 5 → (univ : Set ℝ) := E.time
  have key : ∀ (r : Bool) (w i : Fin 5), twoReads.thread w = false → twoReads.thread i = true → E.Known r w i →
      p = reg r ∧ reg r = q := by
    rintro r w i hw hi ⟨(ℓ : (univ : Set ℝ)), h1, h2⟩
    have h3 : isolatedArr (E.line (twoReads.thread w) : L) (reg r) (t w) = ℓ := h1
    have h4 : isolatedArr (reg r) (E.line (twoReads.thread i) : L) ℓ ≤ t i := h2
    rw [hw] at h3
    rw [hi] at h4
    exact ⟨line_eq_of_isolatedArr (h3 ▸ WithTop.coe_ne_top),
      line_eq_of_isolatedArr (ne_top_of_le_ne_top WithTop.coe_ne_top h4)⟩
  have hy : E.Known true (1 : Fin 5) (2 : Fin 5) := by
    obtain ⟨w, hw, h⟩ := (hE (2 : Fin 5) true rfl).exists_write one_ne_zero
    obtain rfl := write_y hw
    exact h.resolve_left fun h => Bool.noConfusion h.1
  have hx : E.Known false (0 : Fin 5) (4 : Fin 5) := by
    obtain ⟨w, hw, h⟩ := (hE (4 : Fin 5) false rfl).exists_write one_ne_zero
    obtain rfl := write_x hw
    exact h.resolve_left fun h => Bool.noConfusion h.1
  obtain ⟨y1, y2⟩ := key true 1 2 rfl rfl hy
  obtain ⟨x1, x2⟩ := key false 0 4 rfl rfl hx
  have h01 : t 0 < t 1 := E.time_lt (0 : Fin 5) (1 : Fin 5) ⟨rfl, show (0 : Fin 5) < 1 by decide⟩
  have h23 : t 2 < t 3 := E.time_lt (2 : Fin 5) (3 : Fin 5) ⟨rfl, show (2 : Fin 5) < 3 by decide⟩
  have h12 : t 1 ≤ t 2 := by
    obtain ⟨(ℓ : (univ : Set ℝ)), h1, h2⟩ := hy
    have h3 : isolatedArr p (reg true) (t 1) = ℓ := h1
    have h4 : isolatedArr (reg true) q ℓ ≤ t 2 := h2
    rw [isolatedArr_eq y1] at h3
    rw [isolatedArr_eq y2, ← h3] at h4
    exact WithTop.coe_le_coe.1 h4
  have h0 : E.Known false (0 : Fin 5) (3 : Fin 5) := by
    refine ⟨t 0, isolatedArr_eq x1 (t 0), ?_⟩
    refine (isolatedArr_eq x2 (t 0)).trans_le (WithTop.coe_le_coe.2 ?_)
    exact (h01.le.trans h12).trans h23.le
  rcases hE (3 : Fin 5) false rfl with ⟨w, hw, -⟩ | ⟨-, ⟨w, hw, -⟩ | ⟨-, hn⟩⟩
  · obtain rfl := write_x hw
    exact absurd (Action.write.inj hw).2 one_ne_zero
  · obtain rfl := write_x hw
    exact absurd (Action.write.inj hw).2 one_ne_zero
  · exact hn _ ⟨1, rfl⟩ h0

theorem not_onePlace_rest : ¬ (World.rest TwoPlaces).OnePlace := by
  intro h
  obtain ⟨t, h1, h2⟩ := h zero one (⟨0, trivial⟩ : (univ : Set ℝ))
  have h1 : (0 : ℝ) + dist zero one = t := congrArg Subtype.val (WithTop.coe_injective h1)
  have h2 : (t : ℝ) + dist one zero = 0 := congrArg Subtype.val (WithTop.coe_injective h2)
  rw [dist_zero_one] at h1
  rw [dist_one_zero] at h2
  linarith

theorem not_onePlace_isolated : ¬ (World.isolated Bool).OnePlace := by
  intro h
  obtain ⟨t, h1, -⟩ := h false true (⟨0, trivial⟩ : (univ : Set ℝ))
  exact WithTop.top_ne_coe ((isolatedArr_ne (L := Bool) Bool.false_ne_true _).symm.trans h1)

end TwoReads

/-! ### Message passing -/

/-- One thread runs `x := 1; y := 1` and another `read y; read x`. The registers `x` and `y` are `false` and `true`. -/
def messagePassing : Program where
  Thread := Bool
  Reg := Bool
  Op := Fin 4
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := inferInstance
  thread := ![false, false, true, true]
  act := ![.write false 1, .write true 1, .read true, .read false]

namespace MessagePassing

theorem write_x {w : messagePassing.Op} {a : ℕ} (h : messagePassing.act w = .write false a) : w = (0 : Fin 4) := by
  change Fin 4 at w
  fin_cases w <;> first | rfl | cases h

theorem write_y {w : messagePassing.Op} {a : ℕ} (h : messagePassing.act w = .write true a) : w = (1 : Fin 4) := by
  change Fin 4 at w
  fin_cases w <;> first | rfl | cases h

theorem singleWriter : messagePassing.SingleWriter := by
  rintro (_ | _) w w' ⟨_, h⟩ ⟨_, h'⟩
  · rw [write_x h, write_x h']
  · rw [write_y h, write_y h']

/-- If the registers are on one line, the writes land in their order, and they become known in this order. -/
theorem eq_one {M : World} {v : Fin 4 → ℕ} {E : Execution messagePassing M} (hr : E.regLine false = E.regLine true)
    (hE : E.Produces v) (h : v 2 = 1) : v 3 = 1 := by
  have hy : E.Known true (1 : Fin 4) (2 : Fin 4) := by
    obtain ⟨w, hw, h⟩ := (hE (2 : Fin 4) true rfl).exists_write (by rw [h]; exact one_ne_zero)
    obtain rfl := write_y hw
    exact h.resolve_left fun h => Bool.noConfusion h.1
  have key : ∀ {p q z z' : M.Line} {s s' : M.clock p} {t t' : M.clock q}, z = z' → s < s' → t < t' →
      (∃ ℓ : M.clock z', M.arr p z' s' = ℓ ∧ M.arr z' q ℓ ≤ t) →
        ∃ ℓ : M.clock z, M.arr p z s = ℓ ∧ M.arr z q ℓ ≤ t' := by
    rintro p q z _ s s' t t' rfl hs ht ⟨ℓ, h1, h2⟩
    have h3 : M.arr p z s ≤ ℓ := h1 ▸ M.arr_mono hs.le
    obtain ⟨ℓ', h4⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h3)
    rw [← h4] at h3
    exact ⟨ℓ', h4.symm, (M.arr_mono (WithTop.coe_le_coe.1 h3)).trans (h2.trans (WithTop.coe_le_coe.2 ht.le))⟩
  have hx : E.Known false (0 : Fin 4) (3 : Fin 4) :=
    key (p := E.line false) (q := E.line true) (s := E.time (0 : Fin 4)) (s' := E.time (1 : Fin 4))
      (t := E.time (2 : Fin 4)) (t' := E.time (3 : Fin 4)) hr
      (E.time_lt (0 : Fin 4) (1 : Fin 4) ⟨rfl, show (0 : Fin 4) < 1 by decide⟩)
      (E.time_lt (2 : Fin 4) (3 : Fin 4) ⟨rfl, show (2 : Fin 4) < 3 by decide⟩) hy
  exact (E.existsUnique_returns false (3 : Fin 4)).unique (hE (3 : Fin 4) false rfl)
    (Execution.returns_of_unique (w := (0 : Fin 4)) rfl (fun _ ⟨_, h⟩ => write_x h) hx)

theorem eq_one_of_possibleTSO {v : Fin 4 → ℕ} (h : PossibleTSO messagePassing v) (h2 : v 2 = 1) : v 3 = 1 := by
  obtain ⟨M, x, E, hr, hE⟩ := (possibleTSO_iff _ _).1.1 h
  exact eq_one ((hr false).trans (hr true).symm) hE h2

theorem eq_one_of_raConsistent {v : Fin 4 → ℕ} (h : RAConsistent messagePassing v) (h2 : v 2 = 1) : v 3 = 1 := by
  obtain ⟨M, E, hA, hE⟩ := (raConsistent_iff singleWriter).1.1 h
  exact eq_one ((hA false (0 : Fin 4) ⟨1, rfl⟩).trans (hA true (1 : Fin 4) ⟨1, rfl⟩).symm) hE h2

/-- On a straight line, with the threads at `0` and `1`, the register `y` at `1`, and `x` far away at `10`. -/
theorem possible_line : ∃ E : Execution messagePassing (World.moving ℝ), (∀ k, ∃ x, E.line k = Body.atRest x) ∧
    (∀ r, ∃ x, E.regLine r = Body.atRest x) ∧ E.Produces (![1, 1, 1, 0] : Fin 4 → ℕ) := by
  let t : Fin 4 → ℝ := ![0, 1 / 10, 2, 21 / 10]
  have ht : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun n => by
    fin_cases n
    · change (0 : ℝ) < 1 / 10; norm_num
    · change (1 / 10 : ℝ) < 2; norm_num
    · change (2 : ℝ) < 21 / 10; norm_num
  let a : Bool → ℝ := fun k => if k then 1 else 0
  let b : Bool → ℝ := fun r => if r then 1 else 10
  refine ⟨Execution.atRest (P := messagePassing) a b t (fun _ _ h => ht h.2) ?_, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩,
    fun (i : Fin 4) r hi => ?_⟩
  · rintro (_ | _) w w' ⟨_, h⟩ ⟨_, h'⟩
    exacts [(write_x h).trans (write_x h').symm, (write_y h).trans (write_y h').symm]
  fin_cases i
  · cases hi
  · cases hi
  · obtain rfl : true = r := Action.read.inj hi
    refine Execution.returns_of_unique (w := (1 : Fin 4)) rfl (fun _ ⟨_, h⟩ => write_y h)
      (Execution.known_atRest.2 ?_)
    change (1 / 10 : ℝ) + |(0 : ℝ) - 1| + |(1 : ℝ) - 1| ≤ 2
    norm_num
  · obtain rfl : false = r := Action.read.inj hi
    refine .inr ⟨fun w ⟨_, h⟩ hb => ?_, .inr ⟨rfl, fun w ⟨_, h⟩ hk => ?_⟩⟩ <;> obtain rfl := write_x h
    · exact Bool.noConfusion hb.1
    · have h1 := Execution.known_atRest.1 hk
      change (0 : ℝ) + |(0 : ℝ) - 10| + |(10 : ℝ) - 1| ≤ 21 / 10 at h1
      norm_num [abs_of_pos] at h1

end MessagePassing

end PhysicalMemory
