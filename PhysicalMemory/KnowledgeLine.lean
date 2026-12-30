module

public import PhysicalMemory.World
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic

/-!
# A fixed release on a line

The sender is at p, its register at m. Checkpoint i is at b i after
elapsed time t i. Only the register reply is visible. Deadlines include
ties. Positions and times in the tests are given, except for m.
-/

@[expose] public section

namespace PhysicalMemory.Knowledge

variable {I : Type}

def Hears (p b t m : ℝ) : Prop := |p - m| + |m - b| ≤ t

/-- Every nonempty interval of placements contains the sender. -/
theorem hears_iff (p b t m : ℝ) :
    Hears p b t m ↔ |p - b| ≤ t ∧ p + b - t ≤ 2*m ∧ 2*m ≤ p + b + t := by
  unfold Hears
  rw [abs_le]
  rcases le_total 0 (p-m) with h | h <;>
    rcases le_total 0 (m-b) with k | k <;>
    first | rw [abs_of_nonneg h, abs_of_nonneg k]
          | rw [abs_of_nonneg h, abs_of_nonpos k]
          | rw [abs_of_nonpos h, abs_of_nonneg k]
          | rw [abs_of_nonpos h, abs_of_nonpos k]
  all_goals
    constructor
    · intro; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨hl, hr⟩, hx, hy⟩; linarith

theorem between_readers {p x y z t m : ℝ} (hx : |p-x| ≤ t) (hz : |p-z| ≤ t)
    (hxy : x ≤ y) (hyz : y ≤ z) (h : Hears p y t m) :
    Hears p x t m ∨ Hears p z t m := by
  obtain ⟨_, hl, hu⟩ := (hears_iff ..).mp h
  rcases le_total m p with hm | hm
  · exact .inl ((hears_iff ..).mpr ⟨hx, by linarith, by linarith [(abs_le.mp hx).2]⟩)
  · exact .inr ((hears_iff ..).mpr ⟨hz, by linarith [(abs_le.mp hz).1], by linarith⟩)

variable (p : ℝ) (b t : I → ℝ)

/-- The records pooled by finitely many checkpoints are already held by at most two.
The choice of two works simultaneously for all register placements. -/
theorem two_cover (S : Finset I) (hne : S.Nonempty) :
    ∃ l ∈ S, ∃ r ∈ S, ∀ i ∈ S, ∀ m, Hears p (b i) (t i) m →
      Hears p (b l) (t l) m ∨ Hears p (b r) (t r) m := by
  classical
  let U := S.filter fun i => |p - b i| ≤ t i
  by_cases hr : U.Nonempty
  · obtain ⟨l, hl, hm⟩ := U.exists_min_image (fun i => b i - t i) hr
    obtain ⟨r, hu, hM⟩ := U.exists_max_image (fun i => b i + t i) hr
    obtain ⟨hls, hlt⟩ := Finset.mem_filter.mp hl
    obtain ⟨hrs, hrt⟩ := Finset.mem_filter.mp hu
    refine ⟨l, hls, r, hrs, ?_⟩
    intro i hi m h
    obtain ⟨ha, hlo, hhi⟩ := (hears_iff ..).mp h
    have hU : i ∈ U := Finset.mem_filter.mpr ⟨hi, ha⟩
    rcases le_total m p with hmp | hmp
    · exact .inl ((hears_iff ..).mpr
        ⟨hlt, by linarith [hm i hU], by linarith [(abs_le.mp hlt).2]⟩)
    · exact .inr ((hears_iff ..).mpr
        ⟨hrt, by linarith [(abs_le.mp hrt).1], by linarith [hM i hU]⟩)
  · obtain ⟨l, hl⟩ := hne
    refine ⟨l, hl, l, hl, fun i hi m h => ?_⟩
    exact (hr ⟨i, Finset.mem_filter.mpr ⟨hi, ((hears_iff ..).mp h).1⟩⟩).elim

/-- Two appointments also suffice to enforce every required receipt. -/
private theorem two_required (S : Finset I) (hne : S.Nonempty) :
    ∃ l ∈ S, ∃ r ∈ S, ∀ m, Hears p (b l) (t l) m → Hears p (b r) (t r) m →
      ∀ i ∈ S, Hears p (b i) (t i) m := by
  by_cases ha : ∀ i ∈ S, |p - b i| ≤ t i
  · obtain ⟨l, hl, hm⟩ := S.exists_max_image (fun i => b i - t i) hne
    obtain ⟨r, hu, hM⟩ := S.exists_min_image (fun i => b i + t i) hne
    refine ⟨l, hl, r, hu, ?_⟩
    intro m hlm hrm i hi
    obtain ⟨_, hlo, _⟩ := (hears_iff ..).mp hlm
    obtain ⟨_, _, hhi⟩ := (hears_iff ..).mp hrm
    exact (hears_iff ..).mpr ⟨ha i hi, by linarith [hm i hi], by linarith [hM i hi]⟩
  · push Not at ha
    obtain ⟨i, hi, hn⟩ := ha
    exact ⟨i, hi, i, hi, fun _ h => (hn.not_ge ((hears_iff ..).mp h).1).elim⟩

/-- For one release, every inconsistent list of receipts and absences contains
an inconsistent sublist of size at most four. -/
theorem four_suffice [Finite I] (want : I → Prop) :
    (∃ m, ∀ i, want i ↔ Hears p (b i) (t i) m) ↔
      ∀ S : Finset I, S.card ≤ 4 → ∃ m, ∀ i ∈ S, want i ↔ Hears p (b i) (t i) m := by
  classical
  let := Fintype.ofFinite I
  refine ⟨fun ⟨m,h⟩ _ _ => ⟨m, fun i _ => h i⟩, ?_⟩
  intro h
  let yes := Finset.univ.filter want
  let no := Finset.univ.filter (fun i => ¬ want i)
  have hy : ∃ Y : Finset I, Y.card ≤ 2 ∧ ∀ m, (∀ i ∈ Y, want i ↔ Hears p (b i) (t i) m) →
      ∀ i, want i → Hears p (b i) (t i) m := by
    by_cases hs : yes.Nonempty
    · obtain ⟨l, hl, r, hr, hh⟩ := two_required p b t yes hs
      refine ⟨{l,r}, by simpa using Finset.card_insert_le l ({r} : Finset I), ?_⟩
      exact fun m hm i hi => hh m ((hm l (by simp)).mp (Finset.mem_filter.mp hl).2)
        ((hm r (by simp)).mp (Finset.mem_filter.mp hr).2) i (by simp [yes, hi])
    · exact ⟨∅, by simp, fun _ _ i hi => (hs ⟨i, by simp [yes, hi]⟩).elim⟩
  have hn : ∃ N : Finset I, N.card ≤ 2 ∧ ∀ m, (∀ i ∈ N, want i ↔ Hears p (b i) (t i) m) →
      ∀ i, Hears p (b i) (t i) m → want i := by
    by_cases hs : no.Nonempty
    · obtain ⟨l, hl, r, hr, hh⟩ := two_cover p b t no hs
      refine ⟨{l,r}, by simpa using Finset.card_insert_le l ({r} : Finset I), ?_⟩
      intro m hm i hi
      by_contra hno
      rcases hh i (by simp [no, hno]) m hi with hlm | hrm
      · exact (Finset.mem_filter.mp hl).2 ((hm l (by simp)).mpr hlm)
      · exact (Finset.mem_filter.mp hr).2 ((hm r (by simp)).mpr hrm)
    · exact ⟨∅, by simp, fun _ _ i _ => by_contra fun hno => hs ⟨i, by simp [no, hno]⟩⟩
  obtain ⟨Y, hY, hy⟩ := hy
  obtain ⟨N, hN, hn⟩ := hn
  obtain ⟨m, hm⟩ := h (Y ∪ N) ((Finset.card_union_le _ _).trans (Nat.add_le_add hY hN))
  exact ⟨m, fun i => ⟨hy m (fun j hj => hm j (Finset.mem_union_left _ hj)) i,
    hn m (fun j hj => hm j (Finset.mem_union_right _ hj)) i⟩⟩

end PhysicalMemory.Knowledge
