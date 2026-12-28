module

public import PhysicalMemory.TwoTableIntervals

/-!
# Cancellation of the signed starts in a tight cycle

For the two round trips 3 and u with 3 < u ≤ 6, partition the nonzero
signed counts into groups as in `notes/TWOBYTWO.md`. For u < 6 each group
has one short start of each sign and as many positive long starts as
negative. At u = 6 a group may instead contribute two positive short
starts and a net negative long start.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two

namespace Grouping

variable {u t : ℝ} {P Q : ℝ → ℝ}

/-- At the start t of a step there is a negative long interval.
At t + 3 one positive interval ends. It is short for the first step
of a group, and long for later steps. No other signed endings from
previous steps are outstanding before t + u. -/
private structure Entry (u : ℝ) (P Q : ℝ → ℝ) (t : ℝ) : Prop where
  neg : Q t = -1
  incoming : (P t = 1 ∧ Q (t+3-u) = 0) ∨ (P t = 0 ∧ Q (t+3-u) = 1)
  early : ∀ s, t < s → s < t+3 → P (s-3) + Q (s-u) = 0
  late : ∀ s, t+3 < s → s < t+u → Q (s-u) = 0

/-- The first signed starts after a finished group must be opposite.
The short interval ends inside the long one, so its sign is positive. -/
private theorem first (hu : u ∈ Set.Ioc (3:ℝ) 6) (H : Laws u P Q)
    (h : P t ≠ 0 ∨ Q t ≠ 0)
    (early : ∀ s, t ≤ s → s < t+3 → P (s-3) + Q (s-u) = 0)
    (late : ∀ s, t+3 ≤ s → s < t+u → Q (s-u) = 0) :
    Entry u P Q t ∧ P t = 1 := by
  have hz := (H.balance t).trans (early t le_rfl (by linarith))
  have hp : P t ≠ 0 := by intro e; rcases h with h | h <;> exact h (by linarith)
  have hq : Q t ≠ 0 := by intro e; exact hp (by linarith)
  have h₀ := late (t+3) le_rfl (by linarith [hu.1])
  have h₁ := (H.short t t hp h₀ hq (by linarith) (by linarith [hu.1])).1
  exact ⟨⟨by linarith, .inl ⟨h₁, h₀⟩, fun s a => early s a.le, fun s a => late s a.le⟩, h₁⟩

/-- A short interval crossing t + 3 would contradict the endpoint
constraint, whichever of the two lengths ends there. -/
private theorem Entry.quiet (e : Entry u P Q t) (hu : u ∈ Set.Ioc (3:ℝ) 6)
    (H : Laws u P Q) (b : ℝ) (h₁ : t < b) (h₂ : b < t+3) : P b = 0 ∧ Q b = 0 := by
  have hn : Q t ≠ 0 := by linarith [e.neg]
  have hp : P b = 0 := by
    rcases e.incoming with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · exact (H.short t t (by linarith) hq hn (by linarith) (by linarith [hu.1])).2 b h₁ h₂
    · by_contra h
      have hz : P (t+3-u+u-3) = 0 := by rw [show t+3-u+u-3 = t by ring, hp]
      have hb := H.long (t+3-u) b (by linarith) hz h (by linarith) (by linarith)
      exact hn (hb.2 t (by linarith [hu.1]) (by linarith))
  exact ⟨hp, by linarith only [hp, H.balance b, e.early b h₁ h₂]⟩

private theorem Entry.middle (e : Entry u P Q t) (H : Laws u P Q) :
    P (t+3) + Q (t+3) = 1 := by
  rw [H.balance, add_sub_cancel_right]
  rcases e.incoming with h | h <;> linarith

/-- The last two intervals of a completed group end simultaneously
with cancelling signs. All other intervals from the group have ended. -/
private structure Finished (u : ℝ) (P Q : ℝ → ℝ) (b : ℝ) : Prop where
  short : ∀ x, b-3 < x → x < b → P x = 0
  long : ∀ x, b-u < x → x ≤ b → x ≠ b+3-u → Q x = 0
  cancel : P b + Q (b+3-u) = 0

/-- A short start at t + 3 can occur only when u = 6, when it
closes the group. Otherwise it crosses the negative long ending. -/
private theorem Entry.exception (e : Entry u P Q t) (hu : u ∈ Set.Ioc (3:ℝ) 6)
    (H : Laws u P Q) (hp : P (t+3) ≠ 0) :
    u = 6 ∧ P (t+3) = 1 ∧ Q (t+3) = 0 ∧ Finished u P Q (t+3) := by
  have he : u = 6 := by
    by_contra h
    have h₆ := lt_of_le_of_ne hu.2 h
    have hz := (e.quiet hu H (t+u-3) (by linarith [hu.1]) (by linarith [hu.2])).1
    have h₁ := (H.long t (t+3) (by linarith [e.neg]) hz hp (by linarith [hu.1])
      (by linarith [hu.2])).1
    linarith [e.neg]
  have hm := e.middle H
  have hq : Q (t+3) = 0 := by
    by_contra h
    rcases H.both _ hp h with ⟨h₁ | h₁, h₂ | h₂⟩ <;> linarith
  refine ⟨he, by linarith, hq, ?_, ?_, ?_⟩
  · exact fun x hx hx' => (e.quiet hu H x (by linarith) hx').1
  · intro x hx hx' hn
    rcases lt_trichotomy x t with h | h | h
    · have hz := e.late (x+u) (by linarith) (by linarith)
      simpa using hz
    · exact False.elim (hn (by linarith))
    · rcases hx'.eq_or_lt with h' | h'
      · exact h' ▸ hq
      · exact (e.quiet hu H x h h').2
  · rw [show t+3+3-u = t by linarith, e.neg]
    linarith

/-- The only signed start in the open interval is a positive long one
at t + 3. The total signed count at t + u is −1. -/
private structure Step (u : ℝ) (P Q : ℝ → ℝ) (t : ℝ) : Prop where
  short : ∀ b, t < b → b < t+u → P b = 0
  middle : Q (t+3) = 1
  early : ∀ b, t < b → b < t+3 → Q b = 0
  late : ∀ b, t+3 < b → b < t+u → Q b = 0
  last : (P (t+u) = 0 ∧ Q (t+u) = -1) ∨ (P (t+u) = -1 ∧ Q (t+u) = 0)

private theorem Entry.step (e : Entry u P Q t) (hu : u ∈ Set.Ioc (3:ℝ) 6)
    (H : Laws u P Q) (hm : P (t+3) = 0) : Step u P Q t := by
  have hz : P (t+u-3) = 0 := by
    rcases hu.2.eq_or_lt with h | h
    · rwa [show t+u-3 = t+3 by linarith]
    · exact (e.quiet hu H _ (by linarith [hu.1]) (by linarith)).1
  have hp : ∀ b, t < b → b < t+u → P b = 0 := by
    intro b h₁ h₂
    rcases lt_trichotomy b (t+3) with hb | hb | hb
    · exact (e.quiet hu H b h₁ hb).1
    · rwa [hb]
    · by_contra h
      have he := (H.long t b (by linarith [e.neg]) hz h h₂ (by linarith [hu.2])).1
      linarith [e.neg]
  refine ⟨hp, by linarith [e.middle H], fun b h₁ h₂ => (e.quiet hu H b h₁ h₂).2, ?_, ?_⟩
  · intro b h₁ h₂
    linarith only [H.balance b, hp b (by linarith) h₂,
      hp (b-3) (by linarith) (by linarith), e.late b h₁ h₂]
  · have hb := H.balance (t+u)
    rw [add_sub_cancel_right, e.neg, hz] at hb
    by_cases h₁ : P (t+u) = 0
    · exact .inl ⟨h₁, by linarith⟩
    by_cases h₂ : Q (t+u) = 0
    · exact .inr ⟨by linarith, h₂⟩
    rcases H.both _ h₁ h₂ with ⟨h | h, g | g⟩ <;> linarith

private theorem Step.resume (s : Step u P Q t) (hu : u ∈ Set.Ioc (3:ℝ) 6)
    (hp : P (t+u) = 0) (hq : Q (t+u) = -1) : Entry u P Q (t+u) := by
  refine ⟨hq, .inr ⟨hp, ?_⟩, ?_, ?_⟩
  · rw [show t+u+3-u = t+3 by ring, s.middle]
  · intro b h₁ h₂
    rw [s.short (b-3) (by linarith [hu.1]) (by linarith),
      s.early (b-u) (by linarith) (by linarith), add_zero]
  · exact fun b h₁ h₂ => s.late _ (by linarith) (by linarith)

private theorem Step.finish (s : Step u P Q t) (hu : u ∈ Set.Ioc (3:ℝ) 6)
    (hp : P (t+u) = -1) (hq : Q (t+u) = 0) : Finished u P Q (t+u) := by
  refine ⟨fun x h₁ h₂ => s.short x (by linarith [hu.1]) h₂, ?_, ?_⟩
  · intro x h₁ h₂ hn
    rcases h₂.eq_or_lt with h | h
    · rwa [h]
    rcases lt_trichotomy x (t+3) with hx | hx | hx
    · exact s.early _ (by linarith) hx
    · exact False.elim (hn (by linarith))
    · exact s.late _ hx h
  · rw [show t+u+3-u = t+3 by ring, s.middle, hp]; norm_num

private def Active (P Q : ℝ → ℝ) (v : ℝ) : Prop := P v ≠ 0 ∨ Q v ≠ 0

/-- The cancelling pair from the previous group cannot affect the
start of the next group. Its end precedes the next first short end. -/
private theorem Finished.restart {b : ℝ} (f : Finished u P Q b)
    (hu : u ∈ Set.Ioc (3:ℝ) 6) (H : Laws u P Q)
    (ht : b < t) (ha : Active P Q t) (gap : ∀ v, b < v → v < t → ¬ Active P Q v) :
    Entry u P Q t ∧ P t = 1 := by
  have hq : ∀ v, b+3-u < v → v < t → Q v = 0 := by
    intro v hv hv'
    rcases le_or_gt v b with h | h
    · exact f.long v (by linarith) h hv.ne'
    · exact Classical.byContradiction (fun hq => gap _ h hv' (Or.inr hq))
  apply first hu H ha
  · intro s h₁ h₂
    rcases lt_trichotomy s (b+3) with he | he | he
    · rw [f.short (s-3) (by linarith) (by linarith),
        f.long (s-u) (by linarith) (by linarith [hu.1]) (by intro eq; linarith), add_zero]
    · rw [he, add_sub_cancel_right, f.cancel]
    · have hp : P (s-3) = 0 := by
        by_contra h
        exact gap (s-3) (by linarith) (by linarith) (Or.inl h)
      rw [hp, hq _ (by linarith) (by linarith [hu.1]), add_zero]
  · exact fun s h₁ h₂ => hq (s-u) (by linarith) (by linarith)

/-- A tail starts at t and retains exactly the active times at or after t. -/
private def Tail (P Q : ℝ → ℝ) (S : Finset ℝ) (t : ℝ) : Prop :=
  ∀ s, s ∈ S ↔ t ≤ s ∧ Active P Q s

private theorem Finished.sum {a c b : ℝ} {S : Finset ℝ}
    (f : Finished u P Q b) (hu : u ∈ Set.Ioc (3:ℝ) 6) (H : Laws u P Q)
    (hm : ∀ s, s ∈ S ↔ b < s ∧ Active P Q s)
    (ih : ∀ t, Entry u P Q t → Tail P Q S t → a * (P t - 1) ≤ ∑ s ∈ S, (a*P s + c*Q s)) :
    0 ≤ ∑ s ∈ S, (a*P s + c*Q s) := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  let t := S.min' h
  have hl (s) (hs : s ∈ S) : t ≤ s := S.min'_le _ hs
  obtain ⟨ht, ha⟩ := (hm t).1 (S.min'_mem h)
  obtain ⟨e, hp⟩ := f.restart hu H ht ha (fun v hv hv' hh =>
    hv'.not_ge (hl v ((hm v).2 ⟨hv, hh⟩)))
  have ht' : Tail P Q S t := fun s => ⟨fun hs => ⟨hl s hs, ((hm s).1 hs).2⟩,
    fun hs => (hm s).2 ⟨ht.trans_le hs.1, hs.2⟩⟩
  simpa [hp] using ih t e ht'

/-- Splitting off t and t + 3 leaves a strictly smaller tail. -/
private theorem Entry.split {S : Finset ℝ} (e : Entry u P Q t)
    (hu : u ∈ Set.Ioc (3:ℝ) 6) (H : Laws u P Q) (hS : Tail P Q S t) (a c : ℝ) :
    ∃ T ⊂ S, (∀ s, s ∈ T ↔ t+3 < s ∧ Active P Q s) ∧
      (∑ s ∈ S, (a*P s + c*Q s)) = a*P t + c*Q t + (a*P (t+3) + c*Q (t+3) +
        ∑ s ∈ T, (a*P s + c*Q s)) := by
  let T := S.filter (fun s => t+3 < s)
  have hm (s) : s ∈ T ↔ t+3 < s ∧ Active P Q s := by
    simp only [T, Finset.mem_filter, hS s]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩
  have ht : t ∈ S := (hS t).2 ⟨le_rfl, .inr (by linarith [e.neg])⟩
  have h₃ : t+3 ∈ S := by
    refine (hS _).2 ⟨by linarith, ?_⟩
    by_cases h : P (t+3) = 0
    · exact .inr (by linarith [e.middle H])
    · exact .inl h
  have eq : S = insert t (insert (t+3) T) := by
    ext s
    rw [Finset.mem_insert, Finset.mem_insert]
    constructor
    · intro hs
      obtain ⟨hl, ha⟩ := (hS s).1 hs
      rcases hl.eq_or_lt with h | h
      · exact .inl h.symm
      rcases lt_trichotomy s (t+3) with h' | h' | h'
      · obtain ⟨hp, hq⟩ := e.quiet hu H s h h'
        exact False.elim (ha.elim (· hp) (· hq))
      · exact .inr (.inl h')
      · exact .inr (.inr ((hm _).2 ⟨h', ha⟩))
    · rintro (rfl | rfl | h)
      exacts [ht, h₃, (Finset.mem_filter.mp h).1]
  have ht' : t ∉ insert (t+3) T := by
    rw [Finset.mem_insert, hm]
    rintro (h | ⟨h, _⟩) <;> linarith
  have h₃' : t+3 ∉ T := fun h => (lt_irrefl _ (((hm _).1 h).1))
  refine ⟨T, Finset.filter_ssubset.mpr ⟨t, ht, by linarith⟩, hm, ?_⟩
  rw [eq, Finset.sum_insert ht', Finset.sum_insert h₃']

/-- An unfinished group may still owe a negative short start. The term on
the left is zero for the first step, and −a for each continuation. -/
private theorem tail_sum (hu : u ∈ Set.Ioc (3:ℝ) 6) (H : Laws u P Q)
    (a c : ℝ) (hw : u = 6 → c ≤ 2*a) (S : Finset ℝ) :
    ∀ t, Entry u P Q t → Tail P Q S t → a * (P t - 1) ≤ ∑ s ∈ S, (a*P s + c*Q s) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro t e hS
    obtain ⟨T, hT, hm, eq⟩ := e.split hu H hS a c
    rw [eq, e.neg]
    by_cases hp : P (t+3) = 0
    · have st := e.step hu H hp
      rw [hp, st.middle]
      have ht : Tail P Q T (t+u) := by
        intro s
        rw [hm]
        constructor
        · rintro ⟨h, ha⟩
          refine ⟨le_of_not_gt (fun h' => ?_), ha⟩
          exact ha.elim (fun hn => hn (st.short s (by linarith) h')) (fun hn => hn (st.late s h h'))
        · exact fun h => ⟨by linarith [h.1, hu.1], h.2⟩
      rcases st.last with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · have h := ih T hT _ (st.resume hu h₁ h₂) ht
        rw [h₁] at h
        linarith
      · have hmem : t+u ∈ T := (ht _).2 ⟨le_rfl, .inl (by linarith)⟩
        have hf := st.finish hu h₁ h₂
        have hsub : T.erase (t+u) ⊂ S := (Finset.erase_ssubset hmem).trans hT
        have hm' (s) : s ∈ T.erase (t+u) ↔ t+u < s ∧ Active P Q s := by
          rw [Finset.mem_erase, ht]
          exact ⟨fun h => ⟨lt_of_le_of_ne h.2.1 (Ne.symm h.1), h.2.2⟩,
            fun h => ⟨h.1.ne', h.1.le, h.2⟩⟩
        have h := hf.sum hu H hm' (ih _ hsub)
        rw [← Finset.add_sum_erase _ _ hmem, h₁, h₂]
        linarith
    · obtain ⟨he,h₁,h₂,hf⟩ := e.exception hu H hp
      have h := hf.sum hu H hm (ih T hT)
      rw [h₁, h₂]
      linarith [hw he]

private theorem nonneg (hu : u ∈ Set.Ioc (3:ℝ) 6) (S : Finset ℝ)
    (hs : ∀ s, s ∉ S → P s = 0 ∧ Q s = 0) (H : Laws u P Q)
    (a c : ℝ) (hw : u = 6 → c ≤ 2*a) :
    0 ≤ ∑ s ∈ S, (a*P s + c*Q s) := by
  classical
  let T := S.filter (Active P Q)
  have hm (s) : s ∈ T ↔ Active P Q s := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    by_contra hn
    exact h.elim (· (hs s hn).1) (· (hs s hn).2)
  have eq : (∑ s ∈ T, (a*P s + c*Q s)) = ∑ s ∈ S, (a*P s + c*Q s) := by
    apply Finset.sum_filter_of_ne
    intro s _ hn
    by_cases hp : P s = 0
    · exact .inr (fun hq => hn (by rw [hp, hq]; ring))
    · exact .inl hp
  rw [← eq]
  rcases T.eq_empty_or_nonempty with h | h
  · simp [h]
  let t := T.min' h
  have hl (s) (hs : s ∈ T) : t ≤ s := T.min'_le _ hs
  have hz (s) (h : s < t) : P s = 0 ∧ Q s = 0 := by
    have hn : ¬ Active P Q s := fun ha => h.not_ge (hl _ ((hm _).2 ha))
    exact ⟨Classical.byContradiction (fun h => hn (.inl h)), Classical.byContradiction (fun h => hn (.inr h))⟩
  have ht : Tail P Q T t := fun s =>
    ⟨fun hs' => ⟨hl s hs', (hm _).1 hs'⟩, fun h' => (hm _).2 h'.2⟩
  have early (s) (_ : t ≤ s) (h' : s < t+3) : P (s-3) + Q (s-u) = 0 := by
    rw [(hz _ (by linarith : s-3 < t)).1, (hz _ (by linarith [hu.1] : s-u < t)).2, add_zero]
  have late (s) (_ : t+3 ≤ s) (h' : s < t+u) : Q (s-u) = 0 := (hz _ (by linarith)).2
  obtain ⟨e, hp⟩ := first hu H ((hm t).1 (T.min'_mem h)) early late
  simpa [hp] using tail_sum hu H a c hw T t e ht

end Grouping

/-- At u = 6 the exceptional groups contribute 6 − q each. The ordinary
groups contribute zero, even for a changed long weight q. -/
theorem groups {u : ℝ} (hu : u ∈ Set.Ioc (3:ℝ) 6) (S : Finset ℝ)
    (P Q : ℝ → ℝ) (hs : ∀ s, s ∉ S → P s = 0 ∧ Q s = 0) (H : Laws u P Q)
    (q : ℝ) (hq : q ≤ 6) : 0 ≤ ∑ s ∈ S, (3*P s + q*Q s) :=
  Grouping.nonneg hu S hs H 3 q (fun _ => by linarith)

/-- Away from the endpoint both signed counts cancel separately. -/
theorem groups_eq {u : ℝ} (hu : u ∈ Set.Ioo (3:ℝ) 6) (S : Finset ℝ)
    (P Q : ℝ → ℝ) (hs : ∀ s, s ∉ S → P s = 0 ∧ Q s = 0) (H : Laws u P Q)
    (a c : ℝ) : (∑ s ∈ S, (a*P s + c*Q s)) = 0 := by
  have h : u ∈ Set.Ioc (3:ℝ) 6 := ⟨hu.1, hu.2.le⟩
  have h₁ := Grouping.nonneg h S hs H a c (fun he => False.elim (hu.2.ne he))
  have h₂ := Grouping.nonneg h S hs H (-a) (-c) (fun he => False.elim (hu.2.ne he))
  simp only [neg_mul, ← neg_add, Finset.sum_neg_distrib] at h₂
  linarith

end PhysicalMemory.Fixed.Two
