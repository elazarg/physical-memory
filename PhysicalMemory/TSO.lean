module

public import PhysicalMemory.Machine
public import PhysicalMemory.Moving

/-!
# TSO

Theorem 6.1 of the memory paper: the outcomes under x86-TSO are those that are possible with all registers on
one line, and already those that are possible with all registers at rest at one point of any space in which some
shortest path begins at this point.
-/

@[expose] public section

namespace PhysicalMemory

open Set Classical

variable {P : Program} {M : World} {v : P.Op → ℕ}

/-- The outcome `v` is possible in `M` with all registers on the line `x`. -/
def PossibleOnLine (M : World) (x : M.Line) (P : Program) (v : P.Op → ℕ) : Prop :=
  ∃ E : Execution P M, (∀ r, E.regLine r = x) ∧ E.Produces v

theorem World.arr_lt_of_lt {p q q' : M.Line} (hq : q = q') {ℓ : M.clock p} {s : M.clock q} {s' : M.clock q'}
    (h : M.arr p q ℓ < s) (hs : (s : ℝ) < s') : M.arr p q' ℓ < s' := by
  subst hq; exact h.trans (WithTop.coe_lt_coe.2 hs)

theorem World.arr_le_arr_of_lt {p p' : M.Line} (hp : p = p') {s : M.clock p} {s' : M.clock p'}
    (hs : (s : ℝ) < s') (q : M.Line) : M.arr p q s ≤ M.arr p' q s' := by
  subst hp; exact M.arr_mono (show s ≤ s' from hs.le)

/-- From a world to a schedule. We compare a write, which stands for the moments up to its landing, with an
operation, which stands for the moments of `x` from which a signal has arrived. -/
theorem PossibleOnLine.exists_schedule {x : M.Line} (h : PossibleOnLine M x P v) :
    ∃ S : Schedule P, S.Produces v := by
  obtain ⟨E₀, hx₀, hE₀⟩ := h
  obtain ⟨E, hS, hE, -, hr⟩ := E₀.exists_strict hE₀
  have hx : ∀ r, E.regLine r = x := fun r => (congrFun hr r).trans (hx₀ r)
  clear hr hx₀ hE₀ E₀
  obtain ⟨line, reg, time, time_lt, land_ne⟩ := E
  obtain rfl : reg = fun _ => x := funext hx
  let E : Execution P M := ⟨line, fun _ => x, time, time_lt, land_ne⟩
  -- when a write lands on `x`, for all registers at once
  let land : P.Op → WithTop (M.clock x) := fun w => M.arr (line (P.thread w)) x (time w)
  let a : P.Op → LowerSet (M.clock x) := fun i =>
    ⟨{ℓ | M.arr x (line (P.thread i)) ℓ < time i}, fun _ _ h h' => (M.arr_mono h).trans_lt h'⟩
  let b : P.Op → LowerSet (M.clock x) := fun w => ⟨{ℓ | ℓ ≤ land w}, fun _ _ h h' =>
    (WithTop.coe_le_coe.2 h).trans h'⟩
  have hba : ∀ w i, b w ≤ a i ↔ ∃ ℓ : M.clock x, land w = ℓ ∧ M.arr x (line (P.thread i)) ℓ < time i := by
    intro w i
    constructor
    · intro h
      by_cases hw : land w = ⊤
      · obtain ⟨s, hs⟩ := M.exists_lt_arr x (time i)
        exact absurd (h (show (s : WithTop (M.clock x)) ≤ land w from hw ▸ le_top)) hs.not_gt
      · obtain ⟨ℓ, hℓ⟩ := WithTop.ne_top_iff_exists.1 hw
        exact ⟨ℓ, hℓ.symm, h (show (ℓ : WithTop (M.clock x)) ≤ land w from hℓ.le)⟩
    · rintro ⟨ℓ, h1, h2⟩ m (hm : (m : WithTop (M.clock x)) ≤ land w)
      exact (M.arr_mono (WithTop.coe_le_coe.1 (hm.trans h1.le))).trans_lt h2
  have hbb : ∀ w w', land w ≤ land w' ↔ b w ≤ b w' := by
    intro w w'
    constructor
    · exact fun h m hm => le_trans (show (m : WithTop (M.clock x)) ≤ land w from hm) h
    · intro h
      by_cases hw : land w' = ⊤
      · rw [hw]; exact le_top
      · obtain ⟨ℓ, hℓ⟩ := WithTop.ne_top_iff_exists.1 hw
        refine le_of_not_gt fun h' => ?_
        rw [← hℓ] at h'
        obtain ⟨m, hm⟩ : ∃ m : M.clock x, ℓ < m ∧ (m : WithTop (M.clock x)) ≤ land w := by
          by_cases hw' : land w = ⊤
          · obtain ⟨m, hm⟩ := exists_gt ℓ; exact ⟨m, hm, hw' ▸ le_top⟩
          · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hw'
            exact ⟨m, WithTop.coe_lt_coe.1 (hm ▸ h'), hm.le⟩
        have h2 : (m : WithTop (M.clock x)) ≤ land w' := h hm.2
        rw [← hℓ] at h2
        exact (WithTop.coe_le_coe.1 h2).not_gt hm.1
  obtain ⟨S, hS1, hS2⟩ := PhysicalMemory.exists_schedule a b
    (fun o o' h ℓ hℓ => by
      have hl : line (P.thread o) = line (P.thread o') := congrArg line h.1
      have h1 : M.arr x (line (P.thread o)) ℓ < time o := hℓ
      exact M.arr_lt_of_lt hl h1 (time_lt o o' h))
    (fun w r _ => by
      refine lt_of_not_ge fun h => ?_
      obtain ⟨ℓ, h1, h2⟩ := (hba w w).1 h
      -- the landing would be known to the writer before it writes
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 h2.ne_top
      have h3 : u < time w := WithTop.coe_lt_coe.1 (hu ▸ h2)
      have h4 := M.relay _ _ x _ _ hu.symm
      rw [M.arr_self, ← h1] at h4
      have h5 : land w ≠ ⊤ := h1 ▸ WithTop.coe_ne_top
      exact (M.arr_lt h3 (ne_top_of_le_ne_top h5 (M.arr_mono h3.le))).not_ge h4)
    (fun w w' r r' _ _ h => (hbb _ _).1 (M.arr_le_arr_of_lt (congrArg line h.1) (time_lt w w' h) x))
  refine ⟨S, fun i r hi => ?_⟩
  have hk : ∀ w, P.IsWrite w r → (E.Known r w i ↔ S.flush w < S.issue i) := fun w hw => by
    rw [hS1, hba]
    exact ⟨hS r w i hw hi, fun ⟨ℓ, h1, h2⟩ => ⟨ℓ, h1, h2.le⟩⟩
  have h1 : ReadsValue P i r (v i) (fun w => E.Known r w i) (fun w w' => E.land r w ≤ E.land r w') := hE i r hi
  refine h1.congr hk fun w w' hw hw' hkw hkw' hle => ?_
  rcases hle.lt_or_eq with h' | h'
  · refine (hS2 w w' (lt_of_not_ge fun h => ?_)).le
    exact h'.not_ge ((hbb w' w).2 h)
  · rw [Execution.land_inj hw hw' hkw hkw' h']

/-- From a schedule to moving bodies. A thread is at such a distance from the registers that a signal to it and
back takes the time that its writes spend in the buffer. -/
theorem Schedule.possibleOnLine (S : Schedule P) (hS : S.Produces v) {X : Type} [MetricSpace X] [Nonempty X]
    {L : ℝ} (hL : 0 < L) {γ : ℝ → X} (hγ : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |t - s|) :
    PossibleOnLine (World.moving X) (Body.atRest (γ 0)) P v := by
  obtain ⟨N, hN⟩ := (Set.finite_range S.flush).bddAbove
  have hN : ∀ w, (S.flush w : ℝ) ≤ N := fun w => Nat.cast_le.2 (hN ⟨w, rfl⟩)
  -- all times are multiplied by a small number, so that the distances are at most `L`
  let ε : ℝ := L / (N + 1)
  have hε : 0 < ε := by positivity
  have hεN : ε * N ≤ L := by
    have : ε * (N + 1) = L := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let W (k : P.Thread) := {w : P.Op // P.thread w = k ∧ ∃ r, P.IsWrite w r}
  have hbody : ∀ k, ∃ c : Body X, ∀ w : W k,
      c.pos (ε * (S.issue w.1 + S.flush w.1) / 2) = γ (ε * (S.flush w.1 - S.issue w.1) / 2) := by
    intro k
    refine exists_body hL.le hγ _ _ (fun w => ?_) fun w w' hne => ?_
    · obtain ⟨w, -, r, hw⟩ := w
      have h1 : (S.issue w : ℝ) < S.flush w := Nat.cast_lt.2 (S.lt_flush w r hw)
      have h2 : (0 : ℝ) ≤ S.issue w := Nat.cast_nonneg _
      have h3 := mul_le_mul_of_nonneg_left (hN w) hε.le
      have h4 := mul_pos hε (sub_pos.2 h1)
      have h5 := mul_nonneg hε.le h2
      constructor <;> dsimp only <;> linarith
    · have key : ∀ w w' : W k, w.1 < w'.1 →
          |ε * (S.flush w.1 - S.issue w.1) / 2 - ε * (S.flush w'.1 - S.issue w'.1) / 2| <
          |ε * (S.issue w.1 + S.flush w.1) / 2 - ε * (S.issue w'.1 + S.flush w'.1) / 2| := by
        rintro ⟨w, hk, r, hw⟩ ⟨w', hk', r', hw'⟩ h
        have hb : P.Before w w' := ⟨hk.trans hk'.symm, h⟩
        have h1 := mul_pos hε (sub_pos.2 (Nat.cast_lt (α := ℝ).2 (S.issue_lt w w' hb)))
        have h2 := mul_pos hε (sub_pos.2 (Nat.cast_lt (α := ℝ).2 (S.flush_lt w w' r r' hw hw' hb)))
        rw [abs_sub_comm (ε * (S.issue w + S.flush w) / 2)]
        refine (abs_lt.2 ⟨?_, ?_⟩).trans_le (le_abs_self _) <;> dsimp only <;> linarith
      rcases lt_trichotomy w.1 w'.1 with h | h | h
      · exact key w w' h
      · exact absurd (Subtype.ext h) hne
      · have := key w' w h
        rwa [abs_sub_comm, abs_sub_comm (ε * (S.issue w'.1 + S.flush w'.1) / 2)] at this
  choose c hc using hbody
  let o : Body X := Body.atRest (γ 0)
  let t : P.Op → ℝ := fun i => o.arrive (c (P.thread i)) (ε * S.issue i)
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hland : ∀ w r, P.IsWrite w r → (c (P.thread w)).arrive o (t w) = ε * S.flush w := by
    intro w r hw
    have h1 : (S.issue w : ℝ) < S.flush w := Nat.cast_lt.2 (S.lt_flush w r hw)
    have h2 : 0 ≤ ε * (S.flush w - S.issue w) / 2 := by
      have := mul_pos hε (sub_pos.2 h1); linarith
    have h3 : ε * (S.flush w - S.issue w) / 2 ≤ L := by
      have := mul_le_mul_of_nonneg_left (hN w) hε.le
      have := mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (S.issue w))
      linarith
    have h4 : dist (γ 0) ((c (P.thread w)).pos (ε * (S.issue w + S.flush w) / 2)) =
        ε * (S.flush w - S.issue w) / 2 := by
      rw [hc (P.thread w) ⟨w, rfl, r, hw⟩, hγ 0 h0 _ ⟨h2, h3⟩, sub_zero, abs_of_nonneg h2]
    have h5 : t w = ε * (S.issue w + S.flush w) / 2 := (o.arrive_eq_iff _).2 (by
      change _ = dist (γ 0) _
      rw [h4]; ring)
    rw [h5]
    refine ((c (P.thread w)).arrive_eq_iff o).2 ?_
    change _ = dist _ (γ 0)
    rw [dist_comm, h4]; ring
  let E : Execution P (World.moving X) :=
    { line := fun k => c k
      regLine := fun _ => o
      time := fun i => ⟨t i, trivial⟩
      time_lt := fun i j h => by
        change o.arrive (c (P.thread i)) _ < o.arrive (c (P.thread j)) _
        rw [h.1]
        exact o.arrive_strictMono _ (mul_lt_mul_of_pos_left (Nat.cast_lt.2 (S.issue_lt i j h)) hε)
      land_ne := fun r w w' hw hw' hne ℓ h h' => by
        have h1 : (c (P.thread w)).arrive o (t w) = ℓ := congrArg Subtype.val (WithTop.coe_injective h)
        have h2 : (c (P.thread w')).arrive o (t w') = ℓ := congrArg Subtype.val (WithTop.coe_injective h')
        rw [hland w r hw] at h1
        rw [hland w' r hw'] at h2
        exact hne (S.flush_inj (Nat.cast_injective (mul_left_cancel₀ hε.ne' (h1.trans h2.symm)))) }
  have hl : ∀ r w, P.IsWrite w r →
      E.land r w = ((⟨ε * S.flush w, trivial⟩ : (univ : Set ℝ)) : WithTop (univ : Set ℝ)) := fun r w hw =>
    congrArg (fun s : (univ : Set ℝ) => (s : WithTop (univ : Set ℝ))) (Subtype.ext (hland w r hw))
  refine ⟨E, fun _ => rfl, fun i r hi => ?_⟩
  have h1 := (hS i r hi).congr (K' := fun w => E.Known r w i) (le' := fun w w' => E.land r w ≤ E.land r w')
    (fun w hw => ?_) fun w w' hw hw' _ _ h => ?_
  · exact h1
  · have h2 : E.Known r w i ↔ o.arrive (c (P.thread i)) (ε * S.flush w) ≤ t i := by
      constructor
      · rintro ⟨ℓ, h3, h4⟩
        rw [hl r w hw] at h3
        rw [← WithTop.coe_injective h3] at h4
        have h5 : ((⟨o.arrive (c (P.thread i)) (ε * S.flush w), trivial⟩ : (univ : Set ℝ)) :
          WithTop (univ : Set ℝ)) ≤ (⟨t i, trivial⟩ : (univ : Set ℝ)) := h4
        have h6 := WithTop.coe_le_coe.1 h5
        exact h6
      · exact fun h => ⟨_, hl r w hw, WithTop.coe_le_coe.2 h⟩
    rw [h2, (o.arrive_strictMono _).le_iff_le, mul_le_mul_iff_right₀ hε, Nat.cast_le]
    exact ⟨le_of_lt, fun h => h.lt_of_ne (S.flush_ne w i)⟩
  · rw [hl r w hw, hl r w' hw']
    exact WithTop.coe_le_coe.2 (show ε * (S.flush w : ℝ) ≤ ε * S.flush w' from
      mul_le_mul_of_nonneg_left (Nat.cast_le.2 h) hε.le)

/-- Theorem 6.1. The space `X` can be any in which some shortest path of positive length begins at the point where
the registers are. -/
theorem possibleTSO_iff (P : Program) (v : P.Op → ℕ) :
    (PossibleTSO P v ↔ ∃ (M : World) (x : M.Line), PossibleOnLine M x P v) ∧
      ∀ (X : Type) [MetricSpace X] [Nonempty X] (L : ℝ) (γ : ℝ → X), 0 < L →
        (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |t - s|) →
        (PossibleTSO P v ↔ PossibleOnLine (World.moving X) (Body.atRest (γ 0)) P v) := by
  have h1 : ∀ (M : World) (x : M.Line), PossibleOnLine M x P v → PossibleTSO P v := fun M x h =>
    let ⟨S, hS⟩ := h.exists_schedule; S.possibleTSO hS
  have h2 : PossibleTSO P v → ∀ (X : Type) [MetricSpace X] [Nonempty X] (L : ℝ) (γ : ℝ → X), 0 < L →
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |t - s|) →
      PossibleOnLine (World.moving X) (Body.atRest (γ 0)) P v := fun h X _ _ L γ hL hγ =>
    let ⟨S, hS⟩ := h.exists_schedule; S.possibleOnLine hS hL hγ
  refine ⟨⟨fun h => ⟨_, _, h2 h ℝ 1 id one_pos fun s _ t _ => ?_⟩, fun ⟨M, x, h⟩ => h1 M x h⟩,
    fun X _ _ L γ hL hγ => ⟨fun h => h2 h X L γ hL hγ, h1 _ _⟩⟩
  rw [Real.dist_eq, abs_sub_comm]; rfl

end PhysicalMemory
