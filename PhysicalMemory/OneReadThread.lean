module

public import PhysicalMemory.Delays
public import PhysicalMemory.StoreBuffering

/-!
# One read per thread

Theorem 1 of `notes/RECALL.md`. Replay reads at the location of the register
they consult. Issue all writes up to the first read in one short interval.
The writes after reads are spaced by their causal rank. The original world
may have signals that never arrive. We preserve only returned values.
-/

namespace PhysicalMemory.OneReadThread

open Set

variable {P : Program} {M : World} {X : Type} [MetricSpace X]

/-- Order even writes that never land, breaking ties at infinity by program order. -/
private noncomputable def key (E : Execution P M) (r : P.Reg) (w : P.Op) :
    WithTop (M.clock (E.regLine r)) ×ₗ P.Op := toLex (E.land r w, w)

private theorem key_mono (E : Execution P M) (r : P.Reg) {i j : P.Op}
    (ht : P.thread i = P.thread j) (hle : i ≤ j) : key E r i ≤ key E r j := by
  rcases hle.eq_or_lt with he | hl
  · rw [he]
  exact Prod.Lex.toLex_le_toLex'.mpr ⟨M.arr_le_of_arr_le (E.precedes_of_before ⟨ht, hl⟩).le _,
    fun _ => hl.le⟩

/-- In the original execution, every earlier write by the reading thread is
at most the selected write in landing order. This includes forwarded reads. -/
private theorem source {E : Execution P M} (hs : E.Strict) {i : P.Op} {r : P.Reg} {v : ℕ}
    (hi : P.act i = .read r) (h : E.Returns r i v) :
    (∃ w, P.act w = .write r v ∧ E.Precedes w i ∧
      ∀ u, P.IsWrite u r → P.Before u i → key E r u ≤ key E r w) ∨
    (v = 0 ∧ ∀ u, P.IsWrite u r → ¬ P.Before u i) := by
  rcases h with ⟨w, hw, hb, hn, hm⟩ | ⟨ho, ⟨w, hw, hk, hm⟩ | ⟨h₀, hn⟩⟩
  · refine .inl ⟨w, hw, E.precedes_of_before hb, fun u hu hbu => ?_⟩
    have ht := hbu.1.trans hb.1.symm
    apply key_mono E r ht
    by_contra! hl
    have hle : E.land r w ≤ E.land r u :=
      M.arr_le_of_arr_le (E.precedes_of_before ⟨ht.symm, hl⟩).le _
    apply hl.not_ge (hm u hu hbu ?_)
    rintro ⟨ℓ, hℓ, hreach⟩
    rw [hℓ] at hle
    obtain ⟨t, ht'⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    rw [← ht'] at hle
    exact hn ⟨t, ht'.symm, (M.arr_mono (WithTop.coe_le_coe.mp hle)).trans hreach⟩
  · refine .inl ⟨w, hw, hs.precedes ⟨_, hw⟩ hi hk, fun u hu hb => ?_⟩
    have hu' := ho u hu hb
    exact Prod.Lex.toLex_le_toLex'.mpr ⟨hm _ hu hu', fun he =>
      (Execution.land_inj hu ⟨_, hw⟩ hu' hk he).le⟩
  · exact .inr ⟨h₀, fun u hu hb => hn u hu (ho u hu hb)⟩

/-- Use the most recent write to the local register by this thread up to
and including operation `i`. Take the initial segment of landing keys ending
there. Its size gives a rank that also works for intervening operations. -/
private def cut (E : Execution P M) (r : P.Reg) (i : P.Op) : Set P.Op :=
  {u | ∃ v, P.IsWrite v r ∧ P.thread v = P.thread i ∧ v ≤ i ∧ key E r u ≤ key E r v}

private theorem cut_mem {E : Execution P M} {r : P.Reg} {i : P.Op} (hi : P.IsWrite i r) :
    i ∈ cut E r i := ⟨i, hi, rfl, le_rfl, le_rfl⟩

private theorem cut_lt {E : Execution P M} {r : P.Reg} {i j : P.Op} (hj : P.IsWrite j r)
    (h : j ∉ cut E r i) : (cut E r i).ncard < (cut E r j).ncard := by
  refine ncard_lt_ncard ⟨?_, fun hs => h (hs (cut_mem hj))⟩ (toFinite _)
  rintro u ⟨v, hw, ht, hv, hu⟩
  have hl : key E r v < key E r j := lt_of_not_ge (fun he => h ⟨v, hw, ht, hv, he⟩)
  exact ⟨j, hj, rfl, le_rfl, hu.trans hl.le⟩

private def late (P : Program) (j : P.Op) : Prop :=
  ∃ i r, P.act i = .read r ∧ P.Before i j

private noncomputable def stage (E : Execution P M) (i : P.Op) : ℕ := by
  classical
  exact if late P i then {x | E.Precedes x i}.ncard + 1 else 0

private theorem stage_lt (E : Execution P M) {i j : P.Op} (h : E.Precedes i j) (hj : late P j) :
    stage E i < stage E j := by
  classical
  unfold stage
  rw [ite_eq_left hj]
  split
  · exact Nat.succ_lt_succ (ncard_lt_ncard
      ⟨fun x hx => hx.trans h, fun hs => E.not_precedes_self i (hs h)⟩ (toFinite _))
  · exact Nat.succ_pos _

/-- Separate stages by more than the largest delay. Within a stage issue
operations in rank order, breaking ties by operation index. Keep that whole
interval shorter than any positive difference of delays. The arrivals are
then in lexicographic order by stage, delay, rank and index. -/
private theorem spacing {A Y : Type} [LinearOrder A] [Finite A] [Finite Y]
    (s R : A → ℕ) (d : Y → ℝ) (hd : ∀ x, 0 ≤ d x) :
    ∃ t : A → ℝ, ∀ i j x y,
      (s i < s j ∨ s i = s j ∧ (d x < d y ∨ d x = d y ∧
          (R i < R j ∨ R i = R j ∧ i < j))) →
      t i + d x < t j + d y := by
  classical
  obtain ⟨B, hB⟩ := (Set.finite_range d).bddAbove
  let := Fintype.ofFinite Y
  let G := (insert (1:ℝ) (Finset.univ.image fun p : Y × Y => d p.2 - d p.1)).filter (0 < ·)
  have h1 : (1:ℝ) ∈ G := by simp [G]
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image G id ⟨_, h1⟩
  have : Countable (ℕ ×ₗ A) := ofLex.injective.countable
  obtain ⟨g, hg, hg'⟩ := exists_strictMono_between (A := ℕ ×ₗ A) (Finset.mem_filter.mp hm).2
  let k (i : A) := toLex (R i, i)
  refine ⟨fun i => s i * (B+1) + g (k i), ?_⟩
  intro i j x y h
  dsimp only
  obtain ⟨hi, hi'⟩ := hg' (k i)
  obtain ⟨hj, hj'⟩ := hg' (k j)
  rcases h with h | ⟨h, h'⟩
  · have hle : (s i : ℝ) + 1 ≤ s j := by exact_mod_cast Nat.succ_le_of_lt h
    have hb : d x ≤ B := hB (mem_range_self x)
    have hh := mul_le_mul_of_nonneg_right hle (show 0 ≤ B+1 by linarith [hd x])
    have hle' : m ≤ 1 := hmin _ h1
    linarith [hd y]
  · rw [h]
    rcases h' with h' | ⟨he, hl⟩
    · have hle : m ≤ d y - d x :=
        hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(x, y), Finset.mem_univ _, rfl⟩), sub_pos.mpr h'⟩)
      linarith
    · rw [he]
      have hh : k i < k j := Prod.Lex.toLex_lt_toLex.mpr hl
      linarith [hg hh]

private theorem stage_mono (E : Execution P M) {i j : P.Op} (h : P.Before i j) :
    stage E i ≤ stage E j := by
  classical
  by_cases hj : late P j
  · exact (stage_lt E (E.precedes_of_before h) hj).le
  have hi : ¬ late P i := by
    rintro ⟨k, r, hk, hb⟩
    exact hj ⟨k, r, hk, hb.1.trans h.1, hb.2.trans h.2⟩
  simp [stage, hi]

/-- Prepare issue times for writes and lower bounds for reads. Whatever
already landed at a read's lower bound is covered by a local prior write. -/
private theorem prepare (E : Execution P M)
    (h : ∀ i j r s, P.act i = .read r → P.act j = .read s → P.thread i = P.thread j → i = j)
    (places : Option P.Reg ↪ X) :
    ∃ (a : P.Thread → X) (b : P.Reg → X) (t : P.Op → ℝ) (L : P.Reg → P.Op → ℝ),
      (∀ i r, P.act i = .read r → a (P.thread i) = b r) ∧
      (∀ r i, L r i = t i + dist (a (P.thread i)) (b r)) ∧
      (∀ i j, P.Before i j → t i < t j) ∧
      (∀ r, Function.Injective (L r)) ∧
      (∀ w i j r, E.Precedes w i → P.act i = .read r → P.Before i j → L r w < t j) ∧
      ∀ i r u, P.act i = .read r → P.IsWrite u r → L r u ≤ t i →
        ∃ z, P.IsWrite z r ∧ P.Before z i ∧
          ∀ w, P.IsWrite w r → key E r z ≤ key E r w → L r u ≤ L r w := by
  classical
  have loc (p : P.Thread) : ∃ a : Option P.Reg, ∀ i r, P.act i = .read r →
      P.thread i = p → a = some r := by
    by_cases he : ∃ i r, P.act i = .read r ∧ P.thread i = p
    · obtain ⟨j, s, hj, ht⟩ := he
      refine ⟨some s, fun i r hi hi' => ?_⟩
      obtain rfl := h i j r s hi hj (hi'.trans ht.symm)
      rw [Action.read.inj (hj.symm.trans hi)]
    · exact ⟨none, fun i r hi ht => (he ⟨i, r, hi, ht⟩).elim⟩
  choose l hl using loc
  let R (i : P.Op) := (l (P.thread i)).elim 0 (fun r => (cut E r i).ncard)
  have rank (i r) (hi : l (P.thread i) = some r) : R i = (cut E r i).ncard := by simp [R, hi]
  have mono {i j} (hb : P.Before i j) : R i ≤ R j := by
    unfold R
    rw [hb.1]
    cases l (P.thread j) with
    | none => exact le_rfl
    | some r =>
      refine ncard_le_ncard ?_ (toFinite _)
      rintro u ⟨z, hz, ht, hle, hu⟩
      exact ⟨z, hz, ht.trans hb.1, hle.trans hb.2.le, hu⟩
  let d (p : Option P.Reg × Option P.Reg) := dist (places p.1) (places p.2)
  let p (r : P.Reg) (i : P.Op) := (l (P.thread i), some r)
  let o : Option P.Reg × Option P.Reg := (none, none)
  have zero : d o = 0 := dist_self _
  obtain ⟨t, ord⟩ := spacing (stage E) R d (fun _ => dist_nonneg)
  let L (r : P.Reg) (i : P.Op) := t i + d (p r i)
  refine ⟨fun i => places (l i), fun r => places (some r), t, L,
    fun i r hi => congrArg places (hl _ i r hi rfl), fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i j hb
    have e := ord i j o o ((stage_mono E hb).lt_or_eq.imp_right fun he =>
      ⟨he, .inr ⟨rfl, (mono hb).lt_or_eq.imp_right fun h' => ⟨h', hb.2⟩⟩⟩)
    simpa [zero] using e
  · intro r i j he
    by_contra hn
    have lo := (ord i j (p r i) (p r j)).mt he.not_lt
    have hi := (ord j i (p r j) (p r i)).mt he.not_gt
    have es := le_antisymm (le_of_not_gt (fun h' => hi (.inl h')))
      (le_of_not_gt (fun h' => lo (.inl h')))
    have ed := le_antisymm (le_of_not_gt (fun h' => hi (.inr ⟨es.symm, .inl h'⟩)))
      (le_of_not_gt (fun h' => lo (.inr ⟨es, .inl h'⟩)))
    have hs : toLex (R i, i) = toLex (R j, j) :=
      le_antisymm (le_of_not_gt fun hh =>
        hi (.inr ⟨es.symm, .inr ⟨ed.symm, Prod.Lex.toLex_lt_toLex.mp hh⟩⟩))
        (le_of_not_gt fun hh =>
        lo (.inr ⟨es, .inr ⟨ed, Prod.Lex.toLex_lt_toLex.mp hh⟩⟩))
    exact hn (Prod.mk.inj (toLex.injective hs)).2
  · intro w i j r hp hi hb
    have e := ord w j (p r w) o (.inl
      (stage_lt E (hp.trans (E.precedes_of_before hb)) ⟨i, r, hi, hb⟩))
    simpa [zero] using e
  · intro i r u hi hu hle
    -- A write already landed by the read's lower bound must be early and
    -- local. Its rank cannot exceed the rank of the read.
    have si : stage E i = 0 := by
      have hno : ¬ late P i := by
        rintro ⟨j, s, hj, hb⟩
        exact hb.2.ne (h j i s r hj hi hb.1)
      simp [stage, hno]
    have hn : ¬ t i + d o < t u + d (p r u) := by rw [zero, add_zero]; exact hle.not_gt
    have su : stage E i = stage E u := le_antisymm (by rw [si]; exact Nat.zero_le _)
      (le_of_not_gt fun hh => hn (ord _ _ _ _ (.inl hh)))
    have du : d (p r u) = d o := le_antisymm (le_of_not_gt fun hh =>
      hn (ord _ _ _ _ (.inr ⟨su, .inl hh⟩))) (by rw [zero]; exact dist_nonneg)
    have lu : l (P.thread u) = some r := places.injective (dist_eq_zero.mp (du.trans zero))
    have ru : R u ≤ R i := le_of_not_gt fun hh =>
      hn (ord _ _ _ _ (.inr ⟨su, .inr ⟨du.symm, .inl hh⟩⟩))
    rw [rank u r lu, rank i r (hl _ i r hi rfl)] at ru
    have hm : u ∈ cut E r i := by_contra fun he => ru.not_gt (cut_lt hu he)
    -- The read's cut therefore contains u. The witness z is an earlier
    -- write by the reading thread with key at least that of u.
    obtain ⟨z, hz, ht, hzi, huz⟩ := hm
    refine ⟨z, hz, ⟨ht, hzi.lt_of_ne (fun he => hz.not_read (he ▸ hi))⟩, ?_⟩
    intro w hw hzw
    by_cases he : u = w
    · rw [he]
    -- A different source w with key at least that of z lands after u.
    -- Only another early local write needs the comparison of ranks.
    apply le_of_lt
    apply ord
    rcases (show stage E u ≤ stage E w by rw [← su, si]; exact Nat.zero_le _).lt_or_eq with h'|h'
    · exact .inl h'
    refine .inr ⟨h', ?_⟩
    rcases (show d (p r u) ≤ d (p r w) by rw [du, zero]; exact dist_nonneg).lt_or_eq with h'|h'
    · exact .inl h'
    have lw : l (P.thread w) = some r :=
      places.injective (dist_eq_zero.mp (h'.symm.trans (du.trans zero)))
    refine .inr ⟨h', .inl ?_⟩
    rw [rank u r lu, rank w r lw]
    apply cut_lt hw
    rintro ⟨a, _, ha, ha', hwa⟩
    have heq := le_antisymm (huz.trans hzw) (hwa.trans (key_mono E r ha ha'))
    exact he (Prod.mk.inj (toLex.injective heq)).2

/-- With at most one read per thread, every possible vector of read values
is possible at rest in any metric space containing one point per register
and one spare point. Positions may be freely chosen. -/
public theorem possible [Nonempty X] {v : P.Op → ℕ}
    (h : ∀ i j r s, P.act i = .read r → P.act j = .read s → P.thread i = P.thread j → i = j)
    (places : Option P.Reg ↪ X) (hv : Possible M P v) : Possible (World.rest X) P v := by
  classical
  obtain ⟨E, hs, hr⟩ := exists_strict hv
  obtain ⟨a, b, t, L, loc, land, ord, inj, after, snap⟩ := prepare E h places
  -- Read at the later of the scheduled lower bound and the source's
  -- landing. If the source arrived earlier, the cut argument ensures it is
  -- still the last landed write. An initial read needs no delay.
  have choose_time (i : P.Op) :
      ∃ s : ℝ, t i ≤ s ∧ (∀ r, P.IsWrite i r → s = t i) ∧
        (∀ j, P.Before i j → s < t j) ∧
        ∀ r, P.act i = .read r →
          (∃ w, P.act w = .write r (v i) ∧ L r w ≤ s ∧
            ∀ u, P.IsWrite u r → L r u ≤ s → L r u ≤ L r w) ∨
          (v i = 0 ∧ ∀ u, P.IsWrite u r → ¬ L r u ≤ s) := by
    cases hi : P.act i with
    | write r x =>
      exact ⟨t i, le_rfl, fun _ _ => rfl, ord i, fun _ he => by cases he⟩
    | read r =>
      rcases source hs hi (hr i r hi) with ⟨w, hw, hp, hm⟩ | ⟨h₀, hn⟩
      · refine ⟨max (t i) (L r w), le_max_left _ _, fun _ hw' => (hw'.not_read hi).elim,
          fun j hb => max_lt (ord _ _ hb) (after _ _ _ _ hp hi hb), ?_⟩
        intro s he
        obtain rfl := Action.read.inj he
        refine .inl ⟨w, hw, le_max_right _ _, ?_⟩
        intro u hu hle
        rcases le_max_iff.mp hle with hle|hle
        · obtain ⟨z, hz, hb, hz'⟩ := snap i r u hi hu hle
          exact hz' w ⟨_, hw⟩ (hm z hz hb)
        · exact hle
      · refine ⟨t i, le_rfl, fun _ _ => rfl, ord i, ?_⟩
        intro s he
        obtain rfl := Action.read.inj he
        refine .inr ⟨h₀, ?_⟩
        intro u hu hle
        obtain ⟨z, hz, hb, -⟩ := snap i r u hi hu hle
        exact hn z hz hb
  choose s hs' using choose_time
  have ht (i j : P.Op) (hb : P.Before i j) : s i < s j :=
    ((hs' i).2.2.1 j hb).trans_le (hs' j).1
  have hland (r w) (hw : P.IsWrite w r) :
      s w + dist (a (P.thread w)) (b r) = L r w := by
    rw [(hs' w).2.1 r hw, land]
  let F := Execution.ofTimes (P := P) (Delays.metric X) a b s ht
    (fun r i j hi hj hne he => hne (inj r ((hland r i hi).symm.trans (he.trans (hland r j hj)))))
  refine ⟨F, fun i r hi => ?_⟩
  have known (w) (hw : P.IsWrite w r) : F.Known r w i ↔ L r w ≤ s i := by
    rw [F.known_iff]
    change s w + dist (a (P.thread w)) (b r) + dist (b r) (a (P.thread i)) ≤ s i ↔ _
    rw [hland _ _ hw, loc _ _ hi, dist_self, add_zero]
  refine .inr ⟨?_, ?_⟩
  · intro w hw hb
    apply (known _ hw).mpr
    rw [← hland _ _ hw, hb.1, loc _ _ hi, dist_self, add_zero]
    exact (ht w i hb).le
  · rcases (hs' i).2.2.2 r hi with ⟨w, hw, hk, hm⟩|⟨h₀, hn⟩
    · refine .inl ⟨w, hw, (known _ ⟨_, hw⟩).mpr hk, ?_⟩
      intro u hu hu'
      apply (F.land_le r u w).mpr
      have hle := hm u hu ((known u hu).mp hu')
      rw [← hland _ _ hu, ← hland r w ⟨_, hw⟩] at hle
      exact hle
    · exact .inr ⟨h₀, fun u hu hk => hn u hu ((known _ hu).mp hk)⟩

/-- In particular every such outcome can be reproduced on a line. -/
public theorem line {v : P.Op → ℕ}
    (h : ∀ i j r s, P.act i = .read r → P.act j = .read s → P.thread i = P.thread j → i = j)
    (hv : Possible M P v) : Possible (World.rest ℝ) P v := by
  obtain ⟨n,hn⟩ := Countable.exists_injective_nat (Option P.Reg)
  exact possible h ⟨fun i => (n i : ℝ), fun _ _ e => hn (Nat.cast_injective e)⟩ hv

end PhysicalMemory.OneReadThread
