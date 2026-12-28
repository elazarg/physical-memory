module

public import PhysicalMemory.TwoTableBase

/-!
# Difference constraints for the two-by-two family

At a register, writes land in issue order. For a read, compare its view
only with external writes that land after every prior own write. Earlier
external writes cannot affect the answer, even if some writes are still
pending. The resulting edges have the shape needed in `notes/TWOBYTWO.md`.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two

variable {q r : ℝ} {hq : q ∈ Set.Ioc (3:ℝ) 6}
  {C : Code Bool Bool} {t u : C.Op → ℝ}

private def Above (C : Code Bool Bool) (t : C.Op → ℝ) (w i : C.Op) : Prop :=
  ∀ k, C.program.IsWrite k (C.reg i) → C.program.Before k i → t k < t w

private def Edge (C : Code Bool Bool) (q : ℝ) (t : C.Op → ℝ) (i j : C.Op) : Prop :=
  (C.thread i = C.thread j ∧ i < j) ∨
  (C.thread i ≠ C.thread j ∧ C.reg i = C.reg j ∧
    ((C.write i = true ∧ C.write j = true ∧ t i < t j) ∨
    (C.write i = true ∧ C.write j = false ∧ Above C t i j ∧ t i + duration C q j ≤ t j) ∨
    (C.write i = false ∧ C.write j = true ∧ Above C t j i ∧ t i < t j + duration C q i)))

private theorem shape (C : Code Bool Bool) (q : ℝ) (t : C.Op → ℝ) : Shape C (Edge C q t) := by
  constructor
  · intro i j h
    simp [Edge, h]
  · intro i j he h
    obtain ⟨_, hr, hm⟩ := he.resolve_left (fun e => h e.1)
    refine ⟨hr, ?_⟩
    rcases hm with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨_, hj, _⟩
    exacts [.inl hi, .inl hi, .inr hj]
  · intro w i hw hi hn he k hk hk' hkw hkr
    have prior : Above C t w i ∧ C.reg i = C.reg w := by
      rcases he with he | he
      · obtain ⟨_, hr, hm⟩ := he.resolve_left (fun e => hn e.1)
        simp only [hw, hi, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
          or_false, false_or] at hm
        exact ⟨hm.1, hr.symm⟩
      · obtain ⟨_, hr, hm⟩ := he.resolve_left (fun e => hn e.1.symm)
        simp only [hw, hi, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
          false_or] at hm
        exact ⟨hm.1, hr⟩
    exact .inr ⟨fun e => hn (e.symm.trans hk), hkr.trans prior.2,
      .inl ⟨hkw, hw, prior.1 k (C.isWrite.mpr ⟨hkw, hkr⟩) ⟨hk, hk'⟩⟩⟩

private theorem bound (ht : C.Valid (table q hq) t) {i j : C.Op} (e : Edge C q t i j) :
    t i + weight C q i j < t j ∨
    (C.write i = true ∧ C.write j = false ∧ t i + weight C q i j ≤ t j) := by
  rcases e with ⟨hs, hlt⟩ | ⟨hs, _, ⟨hi, hj, hlt⟩ | ⟨hi, hj, _, hle⟩ | ⟨hi, hj, _, hlt⟩⟩
  · exact .inl (by simpa [weight, hs] using ht.ordered i j hs hlt)
  · exact .inl (by simpa [weight, hs, hi, hj] using hlt)
  · exact .inr ⟨hi, hj, by simpa [weight, hs, hi, hj] using hle⟩
  · left
    simp [weight, hs, hi]
    linarith

/-- Move all reads slightly later, turning hits at exact equality into
strict bounds. Finiteness leaves room in every existing strict comparison. -/
private theorem strict (ht : C.Valid (table q hq) t) :
    ∃ z : C.Op → ℝ, ∀ i j, Edge C q t i j → z i + weight C q i j < z j := by
  let gap (p : C.Op × C.Op) := t p.2 - (t p.1 + weight C q p.1 p.2)
  let S := {p | 0 < gap p}
  have margin : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ S, ε < gap p := by
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp, hm⟩ := Set.exists_min_image S gap (Set.toFinite _) hS
      obtain ⟨ε, he, he'⟩ := exists_between (show 0 < gap p from hp)
      exact ⟨ε, he, fun p' hp' => he'.trans_le (hm _ hp')⟩
    · exact ⟨1, one_pos, fun p hp => False.elim (hS ⟨p, hp⟩)⟩
  obtain ⟨ε, he, he'⟩ := margin
  refine ⟨fun i => t i + if C.write i then 0 else ε, fun i j e => ?_⟩
  rcases bound ht e with h | ⟨hi,hj,h⟩
  · have m : ε < t j - (t i + weight C q i j) := he' (i,j) (sub_pos.mpr h)
    dsimp only; split_ifs <;> linarith
  · simp only [hi, hj, ite_true, Bool.false_eq_true, ite_false]
    linarith

private theorem landing (i j : C.Op) (hi : C.write i = true) (hj : C.write j = true) :
    C.mark (table q hq) t i ≤ C.mark (table q hq) t j ↔ t i ≤ t j := by
  simp [Code.mark, table, hi, hj]

private theorem unique (ht : C.Valid (table q hq) t) {i j : C.Op} (hi : C.write i = true)
    (hj : C.write j = true) (hreg : C.reg i = C.reg j) (hne : i ≠ j) : t i ≠ t j := by
  intro h
  apply ht.distinct i j hi hj hreg hne
  simp [Code.mark, table, hi, hj, h]

private theorem view (w i : C.Op) (hw : C.write w = true) (hi : C.write i = false) :
    C.mark (table q hq) t w ≤ C.mark (table q hq) t i ↔ t w + duration C q i ≤ t i := by
  simp [Code.mark, table, duration, hw, hi]
  split <;> constructor <;> intro h <;> linarith

/-- The only candidates for a read are earlier own writes and known
external writes later than all of them. -/
private def Candidate (C : Code Bool Bool) (q : ℝ) (t : C.Op → ℝ) (i w : C.Op) : Prop :=
  C.program.Before w i ∨ (C.thread w ≠ C.thread i ∧ Above C t w i ∧ t w + duration C q i ≤ t i)

private def Latest (C : Code Bool Bool) (q : ℝ) (t : C.Op → ℝ) (i : C.Op) (v : ℕ) : Prop :=
  (∃ w, C.program.act w = .write (C.reg i) v ∧ Candidate C q t i w ∧
    ∀ k, C.program.IsWrite k (C.reg i) → Candidate C q t i k → t k ≤ t w) ∨
    (v = 0 ∧ ∀ k, C.program.IsWrite k (C.reg i) → ¬ Candidate C q t i k)

/-- For a read to return a tag it suffices to choose the latest candidate.
If that write is still pending, it is the write forwarded by the thread. -/
private theorem returns_iff (ht : C.Valid (table q hq) t) (i : C.Op) (hi : C.write i = false)
    (v : ℕ) : C.Returns (table q hq) t i v ↔ Latest C q t i v := by
  let known (w : C.Op) := C.mark (table q hq) t w ≤ C.mark (table q hq) t i
  have can {w : C.Op} (hw : C.program.IsWrite w (C.reg i)) (hk : known w)
      (ha : Above C t w i) : Candidate C q t i w := by
    have h := (view w i (C.isWrite.mp hw).1 hi).1 hk
    by_cases hth : C.thread w = C.thread i
    · have pos : 0 < duration C q i := by unfold duration; split <;> linarith [hq.1]
      left
      refine ⟨hth, lt_of_not_ge fun hle => ?_⟩
      rcases hle.eq_or_lt with e | e
      · rw [e] at h pos
        linarith
      · linarith [ht.ordered i w hth.symm e]
    · exact .inr ⟨hth, ha, h⟩
  have mark {k w : C.Op} (hk : C.program.IsWrite k (C.reg i)) (hw : C.program.IsWrite w (C.reg i)) :
      C.mark (table q hq) t k ≤ C.mark (table q hq) t w ↔ t k ≤ t w :=
    landing k w (C.isWrite.mp hk).1 (C.isWrite.mp hw).1
  have seen {k : C.Op} (hk : C.program.IsWrite k (C.reg i)) :
      Candidate C q t i k → C.program.Before k i ∨ known k := by
    rintro (hb | ⟨_, _, h⟩)
    exacts [.inl hb, .inr ((view k i (C.isWrite.mp hk).1 hi).2 h)]
  constructor
  · rintro (⟨w, hw, hb, hn, hm⟩ | ⟨ho, ⟨w, hw, hkw, hm⟩ | ⟨h0, hn⟩⟩)
    · refine .inl ⟨w, hw, .inl hb, fun k hk he => ?_⟩
      by_cases h : known k
      · exact (mark hk ⟨_, hw⟩).mp (h.trans (le_of_not_ge hn))
      · have hb' := (seen hk he).resolve_right h
        rcases (hm _ hk hb' h).eq_or_lt with e | e
        · rw [e]
        · exact (ht.ordered _ _ (hb'.1.trans hb.1.symm) e).le
    · have hmax (k : C.Op) (hk : C.program.IsWrite k (C.reg i)) (h : known k) : t k ≤ t w :=
        (mark hk ⟨_,hw⟩).mp (hm k hk h)
      refine .inl ⟨w, hw, ?_, fun k hk he => hmax _ hk ((seen hk he).elim (ho k hk) id)⟩
      by_cases hb : C.program.Before w i
      · exact .inl hb
      · apply can ⟨_,hw⟩ hkw
        intro k hk hbefore
        have ne : k ≠ w := fun e => hb (e ▸ hbefore)
        have lt := unique ht (C.isWrite.mp hk).1 (C.write_iff.mp hw).1
          ((C.isWrite.mp hk).2.trans (C.write_iff.mp hw).2.1.symm) ne
        exact lt_of_le_of_ne (hmax _ hk (ho _ hk hbefore)) lt
    · exact .inr ⟨h0, fun k hk he => hn k hk ((seen hk he).elim (ho k hk) id)⟩
  · rintro (⟨w, hw, he, hm⟩ | ⟨h0, hn⟩)
    · by_cases hkw : known w
      · refine .inr ⟨fun k hk hb => ((mark hk ⟨_,hw⟩).mpr (hm _ hk (.inl hb))).trans hkw,
          .inl ⟨w, hw, hkw, fun k hk hkk => (mark hk ⟨_,hw⟩).mpr ?_⟩⟩
        by_contra! hlt
        have he' := can hk hkk (fun j hj hb => (hm _ hj (.inl hb)).trans_lt hlt)
        exact hlt.not_ge (hm _ hk he')
      · have hb := (seen (k := w) ⟨_,hw⟩ he).resolve_right hkw
        refine .inl ⟨w, hw, hb, hkw, fun k hk hb' _ => ?_⟩
        exact le_of_not_gt fun hlt =>
          (ht.ordered _ _ (hb.1.trans hb'.1.symm) hlt).not_ge (hm _ hk (.inl hb'))
    · exact .inr ⟨fun k hk hb => False.elim (hn k hk (.inl hb)), .inr ⟨h0, fun k hk hkk =>
        hn k hk (can hk hkk (fun j hj hb => False.elim (hn j hj (.inl hb))))⟩⟩

private theorem earlier (ht : C.Valid (table q hq) t)
    (hu : ∀ i j, Edge C q t i j → u i + weight C r i j < u j)
    {i j : C.Op} (hi : C.write i = true) (hj : C.write j = true) (hreg : C.reg i = C.reg j) :
    t i < t j → u i < u j := by
  intro h
  by_cases hs : C.thread i = C.thread j
  · have lt : i < j := by
      apply lt_of_not_ge
      intro e
      rcases e.eq_or_lt with e | e
      · rw [e] at h; exact lt_irrefl _ h
      · exact h.asymm (ht.ordered _ _ hs.symm e)
    simpa [weight, hs] using hu i j (.inl ⟨hs, lt⟩)
  · simpa [weight, hs, hi, hj] using hu i j (.inr ⟨hs, hreg, .inl ⟨hi,hj,h⟩⟩)

/-- A later external write competes precisely when its hit edge is present.
Strict feasibility preserves both the landing test and the hit or miss. -/
private theorem candidates (ht : C.Valid (table q hq) t)
    (hu : ∀ i j, Edge C q t i j → u i + weight C r i j < u j)
    {i w : C.Op} (hi : C.write i = false) (hw : C.program.IsWrite w (C.reg i)) :
    Candidate C q t i w ↔ Candidate C r u i w := by
  obtain ⟨hw', hx⟩ := C.isWrite.mp hw
  have ha : Above C t w i ↔ Above C u w i := by
    constructor <;> intro h k hk hb
    · exact earlier ht hu (C.isWrite.mp hk).1 hw' ((C.isWrite.mp hk).2.trans hx.symm) (h _ hk hb)
    · have hn : k ≠ w := by intro he; exact (h _ hk hb).ne (congrArg u he)
      refine lt_of_not_ge fun hwk => ?_
      have hreg := hx.trans (C.isWrite.mp hk).2.symm
      have hlt := lt_of_le_of_ne hwk (unique ht hw' (C.isWrite.mp hk).1 hreg hn.symm)
      exact (h _ hk hb).asymm (earlier ht hu hw' (C.isWrite.mp hk).1 hreg hlt)
  constructor
  · rintro (hb | ⟨hs, hab, h⟩)
    · exact .inl hb
    · have hit := hu w i (.inr ⟨hs, hx, .inr (.inl ⟨hw',hi,hab,h⟩)⟩)
      simp [weight, hs, hw', hi] at hit
      exact .inr ⟨hs, ha.mp hab, hit.le⟩
  · rintro (hb | ⟨hs, hab, h⟩)
    · exact .inl hb
    · refine .inr ⟨hs, ha.mpr hab, le_of_not_gt fun hm => ?_⟩
      have miss := hu i w (.inr ⟨hs.symm, hx.symm, .inr (.inr ⟨hi, hw', ha.mpr hab, hm⟩)⟩)
      simp [weight, hs.symm, hi] at miss
      linarith

/-- Extract a strict system with the same-thread, cross-thread and
prior-write conditions of the tight-cycle argument. Any solution at a
new delay replays the read values and the entire landing order. -/
theorem constraints {q : ℝ} {hq : q ∈ Set.Ioc (3:ℝ) 6} (C : Code Bool Bool)
    (t : C.Op → ℝ) (v : C.Op → ℕ) (ht : C.Valid (table q hq) t) (hv : C.Produces (table q hq) t v) :
    ∃ G : C.Op → C.Op → Prop, Shape C G ∧
      (∃ z : C.Op → ℝ, ∀ i j, G i j → z i + weight C q i j < z j) ∧
      ∀ r (hr : r ∈ Set.Ioc (3:ℝ) 6) (u : C.Op → ℝ), (∀ i j, G i j → u i + weight C r i j < u j) →
        C.Valid (table r hr) u ∧ C.Produces (table r hr) u v ∧
        C.SameLandings (table q hq) (table r hr) t u := by
  refine ⟨Edge C q t, shape C q t, strict ht, ?_⟩
  intro r hr u hu
  have order {i j : C.Op} (hi : C.write i = true) (hj : C.write j = true)
      (hreg : C.reg i = C.reg j) : t i ≤ t j ↔ u i ≤ u j := by
    constructor
    · intro h
      by_cases e : i = j
      · rw [e]
      · exact (earlier ht hu hi hj hreg (lt_of_le_of_ne h (unique ht hi hj hreg e))).le
    · exact fun h => le_of_not_gt fun hlt => h.not_gt (earlier ht hu hj hi hreg.symm hlt)
  have valid : C.Valid (table r hr) u := by
    constructor
    · intro i j hs hlt
      simpa [weight, hs] using hu i j (.inl ⟨hs, hlt⟩)
    · intro i j hi hj hreg hn heq
      have h := (landing i j hi hj).mp heq.le
      have h' := (landing j i hj hi).mp heq.ge
      exact unique ht hi hj hreg hn (le_antisymm ((order hi hj hreg).mpr h)
        ((order hj hi hreg.symm).mpr h'))
  refine ⟨valid, ?_, ?_⟩
  · intro i hi
    apply (returns_iff valid i hi _).mpr
    rcases (returns_iff ht i hi _).mp (hv _ hi) with ⟨w, hw, hc, hm⟩ | ⟨h0, hn⟩
    · refine .inl ⟨w, hw, (candidates ht hu hi ⟨_, hw⟩).mp hc, fun k hk he => ?_⟩
      exact (order (C.isWrite.mp hk).1 (C.write_iff.mp hw).1
        ((C.isWrite.mp hk).2.trans (C.write_iff.mp hw).2.1.symm)).mp
          (hm _ hk ((candidates ht hu hi hk).mpr he))
    · exact .inr ⟨h0, fun k hk he => hn k hk ((candidates ht hu hi hk).mpr he)⟩
  · intro i j hi hj hreg
    rw [landing _ _ hi hj, landing _ _ hi hj]
    exact order hi hj hreg

end PhysicalMemory.Fixed.Two
