module

public import PhysicalMemory.PatternProgram
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.WellFounded
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Every outcome comes from a pattern

Lemmas 3.3 and 3.4 and Theorem 1.1 of the memory paper: two worlds allow the same outcomes if and only if
the same patterns occur in them.
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {P : Program} {M : World}

theorem Program.IsWrite.not_read {w : P.Op} {r r' : P.Reg} (h : P.IsWrite w r) :
    P.act w ≠ .read r' := by
  obtain ⟨v, h⟩ := h; rw [h]; exact nofun

theorem Program.IsWrite.reg_eq {w : P.Op} {r r' : P.Reg} (h : P.IsWrite w r) (h' : P.IsWrite w r') :
    r = r' := by
  obtain ⟨v, h⟩ := h
  obtain ⟨v', h'⟩ := h'
  exact (Action.write.inj (h.symm.trans h')).1

/-- No write becomes known at the exact moment of a read. -/
def Execution.Strict (E : Execution P M) : Prop :=
  ∀ r w i, P.IsWrite w r → P.act i = .read r → E.Known r w i →
    ∃ ℓ : M.clock (E.regLine r), E.land r w = ℓ ∧ M.arr _ (E.line (P.thread i)) ℓ < E.time i

/-- Lemma 3.3. Delay all reads a little. The placement stays the same. -/
theorem Execution.exists_strict {v : P.Op → ℕ} (E : Execution P M) (hE : E.Produces v) :
    ∃ E' : Execution P M, E'.Strict ∧ E'.Produces v ∧
      ∀ r k, E.regLine r = E.line k → E'.regLine r = E'.line k := by
  classical
  have := Fintype.ofFinite P.Op
  -- A later moment for the operation `i`, before the operation `o` and before `o` becomes known.
  have h1 : ∀ i o, ∃ u > E.time i, (P.Before i o → (u : ℝ) ≤ E.time o) ∧
      ∀ r, P.IsWrite o r → ¬ E.Known r o i → ∀ ℓ : M.clock (E.regLine r), E.land r o = ℓ →
        u < M.arr _ (E.line (P.thread i)) ℓ := by
    intro i o
    have ha : ∃ u > E.time i, P.Before i o → (u : ℝ) ≤ E.time o := by
      by_cases hb : P.Before i o
      · obtain ⟨m, h1, h2⟩ := exists_between (E.time_lt i o hb)
        exact ⟨⟨m, (M.clock_ordConnected _).out (E.time i).2 (by rw [hb.1]; exact (E.time o).2)
          ⟨h1.le, h2.le⟩⟩, h1, fun _ => h2.le⟩
      · obtain ⟨u, hu⟩ := exists_gt (E.time i)
        exact ⟨u, hu, fun h => absurd h hb⟩
    have hb : ∃ u > E.time i, ∀ r, P.IsWrite o r → ¬ E.Known r o i →
        ∀ ℓ : M.clock (E.regLine r), E.land r o = ℓ → u < M.arr _ (E.line (P.thread i)) ℓ := by
      by_cases h : ∃ r, P.IsWrite o r ∧ ¬ E.Known r o i ∧ ∃ ℓ : M.clock (E.regLine r), E.land r o = ℓ
      · obtain ⟨r, hr, hn, ℓ, hℓ⟩ := h
        obtain ⟨m, hm, u, hu, H⟩ := M.exists_lt_arr_window (lt_of_not_ge fun h => hn ⟨ℓ, hℓ, h⟩)
        refine ⟨u, hu, fun r' hr' _ ℓ' hℓ' => ?_⟩
        obtain rfl := hr.reg_eq hr'
        obtain rfl := WithTop.coe_injective (hℓ.symm.trans hℓ')
        exact H.trans_le (M.arr_mono hm.le)
      · obtain ⟨u, hu⟩ := exists_gt (E.time i)
        exact ⟨u, hu, fun r hr hn ℓ hℓ => absurd ⟨r, hr, hn, ℓ, hℓ⟩ h⟩
    obtain ⟨u, hu, Hu⟩ := ha
    obtain ⟨u', hu', Hu'⟩ := hb
    exact ⟨min u u', lt_min hu hu', fun h => (show ((min u u' : M.clock _) : ℝ) ≤ u from
      min_le_left u u').trans (Hu h), fun r hr hn ℓ hℓ =>
        lt_of_le_of_lt (WithTop.coe_le_coe.2 (min_le_right u u')) (Hu' r hr hn ℓ hℓ)⟩
  choose u hu hu1 hu2 using h1
  have h2 : ∀ i, ∃ t, E.time i < t ∧ ∀ o, t < u i o := by
    intro i
    obtain ⟨m, h1, h2⟩ := Order.exists_between_finsets {E.time i} (Finset.univ.image (u i)) (by
      simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ rfl _ ⟨o, rfl⟩
      exact hu i o)
    exact ⟨m, h1 _ (by simp), fun o => h2 _ (by simp)⟩
  choose t ht ht' using h2
  let time : ∀ o, M.clock (E.line (P.thread o)) := fun o =>
    if ∃ r, P.act o = .read r then t o else E.time o
  have hw : ∀ {o r}, P.IsWrite o r → time o = E.time o := fun h =>
    ite_eq_right fun ⟨_, h'⟩ => h.not_read h'
  have hr : ∀ {o r}, P.act o = .read r → time o = t o := fun h => ite_eq_left ⟨_, h⟩
  have hle : ∀ o, E.time o ≤ time o := fun o => by
    by_cases h : ∃ r, P.act o = .read r
    · obtain ⟨r, h⟩ := h; rw [hr h]; exact (ht o).le
    · exact (ite_eq_right h).ge
  let E' : Execution P M :=
    { line := E.line
      regLine := E.regLine
      time := time
      time_lt := by
        intro o o' hb
        refine lt_of_lt_of_le ?_ (show (E.time o' : ℝ) ≤ time o' from hle o')
        by_cases h : ∃ r, P.act o = .read r
        · obtain ⟨r, h⟩ := h
          rw [hr h]
          exact lt_of_lt_of_le (show (t o : ℝ) < u o o' from ht' o o') (hu1 o o' hb)
        · rw [show time o = E.time o from ite_eq_right h]
          exact E.time_lt o o' hb
      land_ne := by
        intro r w w' h h' hne
        rw [hw h, hw h']
        exact E.land_ne r w w' h h' hne }
  have hland : ∀ r w, P.IsWrite w r → E'.land r w = E.land r w := fun r w h =>
    congrArg (M.arr _ _) (hw h)
  have hknown : ∀ r w i, P.IsWrite w r → P.act i = .read r → (E.Known r w i ↔ E'.Known r w i) := by
    intro r w i h hi
    constructor
    · rintro ⟨ℓ, h1, h2⟩
      exact ⟨ℓ, (hland r w h).trans h1, h2.trans (WithTop.coe_le_coe.2 (hle i))⟩
    · rintro ⟨ℓ, h1, h2⟩
      by_contra hn
      have h3 := hu2 i w r h hn ℓ ((hland r w h).symm.trans h1)
      have h5 : M.arr _ (E.line (P.thread i)) ℓ ≤ t i := by rw [← hr hi]; exact h2
      exact absurd (lt_trans (WithTop.coe_lt_coe.2 (ht' i w)) h3) h5.not_gt
  refine ⟨E', ?_, ?_, fun _ _ h => h⟩
  · intro r w i h hi hk
    obtain ⟨ℓ, h1, h2⟩ := (hknown r w i h hi).2 hk
    refine ⟨ℓ, (hland r w h).trans h1, lt_of_le_of_lt h2 (WithTop.coe_lt_coe.2 ?_)⟩
    change E.time i < time i
    rw [hr hi]
    exact ht i
  · intro i r hi
    refine Execution.returns_congr (E := E) (fun w h => hknown r w i h hi) ?_ (hE i r hi)
    intro w w' h h' _ _ hl
    rw [hland r w h, hland r w' h']
    exact hl

theorem exists_strict {v : P.Op → ℕ} (h : Possible M P v) :
    ∃ E : Execution P M, E.Strict ∧ E.Produces v :=
  let ⟨E, hE⟩ := h; let ⟨E', h1, h2, _⟩ := E.exists_strict hE; ⟨E', h1, h2⟩

/-- Some order on the registers. It has no meaning, and serves to order all chains at once. -/
@[instance_reducible]
noncomputable def Program.regOrder (P : Program) : LinearOrder P.Reg := by
  classical exact linearOrderOfSTO WellOrderingRel

attribute [local instance] Program.regOrder

section TracePattern

variable (E : Execution P M) (T : Set (Σ r, M.clock (E.regLine r)))

/-- The pattern that records how the operations of an execution compare with finitely many moments on
the lines of the registers. -/
noncomputable def tracePattern (hT : T.Finite) : Pattern where
  Chain := P.Thread ⊕ P.Reg
  Event := P.Op ⊕ T
  finite_chain := inferInstance
  finite := have := hT.to_subtype; inferInstance
  order :=
    LinearOrder.lift'
      (fun x : P.Op ⊕ T => (toLex (x.map id fun a => (toLex (a.1.1, (a.1.2 : ℝ)) : P.Reg ×ₗ ℝ)) :
        P.Op ⊕ₗ P.Reg ×ₗ ℝ))
      (by
        refine toLex.injective.comp (Sum.map_injective.2 ⟨Function.injective_id, ?_⟩)
        rintro ⟨⟨r, s⟩, _⟩ ⟨⟨r', s'⟩, _⟩ h
        have h' : (r, (s : ℝ)) = (r', (s' : ℝ)) := toLex.injective h
        obtain ⟨rfl, h2⟩ := Prod.mk.inj h'
        obtain rfl := Subtype.ext h2
        rfl)
  chain := Sum.map P.thread fun a => a.1.1
  Reaches
    | .inl w, .inr a => P.IsWrite w a.1.1 ∧ E.land a.1.1 w < a.1.2
    | .inr a, .inl i => P.act i = .read a.1.1 ∧ M.arr _ (E.line (P.thread i)) a.1.2 < E.time i
    | _, _ => False
  Misses
    | .inl w, .inr a => P.IsWrite w a.1.1 ∧ a.1.2 < E.land a.1.1 w
    | .inr a, .inl i => P.act i = .read a.1.1 ∧ E.time i < M.arr _ (E.line (P.thread i)) a.1.2
    | _, _ => False
  reaches_ne := by rintro (w | a) (w' | a') h <;> first | exact h.elim | simp
  misses_ne := by rintro (w | a) (w' | a') h <;> first | exact h.elim | simp

theorem occurs_tracePattern (hT : T.Finite) : Occurs (tracePattern E T hT) M :=
  ⟨{ line := Sum.elim E.line E.regLine
     time := fun e => match e with
      | .inl o => E.time o
      | .inr a => a.1.2
     time_lt := by
      rintro (o | a) (o' | a') hc hlt
      · exact E.time_lt o o' ⟨Sum.inl_injective hc, Sum.Lex.inl_lt_inl_iff.1 hlt⟩
      · cases hc
      · cases hc
      · have hr : a.1.1 = a'.1.1 := Sum.inr_injective hc
        rcases Prod.Lex.toLex_lt_toLex.1 (Sum.Lex.inr_lt_inr_iff.1 hlt) with h | ⟨-, h⟩
        · dsimp only at h
          rw [hr] at h
          exact absurd h (lt_irrefl _)
        · exact h
     reaches := by
      rintro (w | a) (w' | a') h
      exacts [h.elim, h.2, h.2, h.elim]
     misses := by
      rintro (w | a) (w' | a') h
      exacts [h.elim, h.2, h.2, h.elim] }⟩

end TracePattern

/-- Times in given windows, such that no two writes land on a register together. -/
theorem exists_time_land_ne {line : P.Thread → M.Line} {regLine : P.Reg → M.Line}
    {l u : ∀ o, M.clock (line (P.thread o))} (hlu : ∀ o, l o < u o) :
    ∃ t : ∀ o, M.clock (line (P.thread o)), (∀ o, l o < t o ∧ t o < u o) ∧
      ∀ r w w', P.IsWrite w r → P.IsWrite w' r → w ≠ w' → ∀ ℓ : M.clock (regLine r),
        M.arr _ (regLine r) (t w) = ℓ → M.arr _ (regLine r) (t w') ≠ ℓ := by
  classical
  have := Fintype.ofFinite P.Op
  suffices H : ∀ S : Finset P.Op, ∃ t : ∀ o, M.clock (line (P.thread o)), (∀ o, l o < t o ∧ t o < u o) ∧
      ∀ r, ∀ w ∈ S, ∀ w' ∈ S, P.IsWrite w r → P.IsWrite w' r → w ≠ w' → ∀ ℓ : M.clock (regLine r),
        M.arr _ (regLine r) (t w) = ℓ → M.arr _ (regLine r) (t w') ≠ ℓ by
    obtain ⟨t, h1, h2⟩ := H Finset.univ
    exact ⟨t, h1, fun r w w' => h2 r w (Finset.mem_univ _) w' (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    choose t ht using fun o => exists_between (hlu o)
    exact ⟨t, ht, by simp⟩
  | insert o S ho ih =>
    obtain ⟨t, h1, h2⟩ := ih
    let B (w : P.Op) : Set (M.clock (line (P.thread o))) :=
      {s | ∃ r, ∃ ℓ : M.clock (regLine r), P.IsWrite o r ∧ M.arr _ (regLine r) s = ℓ ∧
        M.arr _ (regLine r) (t w) = ℓ}
    have hB : ∀ w, (B w).Subsingleton := by
      rintro w s ⟨r, ℓ, hr, h3, h4⟩ s' ⟨r', ℓ', hr', h3', h4'⟩
      obtain rfl := hr.reg_eq hr'
      obtain rfl := WithTop.coe_injective (h4.symm.trans h4')
      rcases lt_trichotomy s s' with h | h | h
      · exact absurd (M.arr_lt h (h3 ▸ WithTop.coe_ne_top)) (h3.trans h3'.symm).not_lt
      · exact h
      · exact absurd (M.arr_lt h (h3' ▸ WithTop.coe_ne_top)) (h3'.trans h3.symm).not_lt
    obtain ⟨s, hs, hsB⟩ := (Ioo_infinite (hlu o)).exists_notMem_finite
      (S.finite_toSet.biUnion fun w _ => (hB w).finite)
    have hsB' : ∀ w ∈ S, s ∉ B w := fun w hw h => hsB (mem_biUnion (by exact hw) h)
    have hne : ∀ w ∈ S, w ≠ o := fun w hw h => ho (h ▸ hw)
    refine ⟨Function.update t o s, fun o' => ?_, fun r w hw w' hw' hr hr' hww ℓ => ?_⟩
    · by_cases h : o' = o
      · subst h; simpa using hs
      · simpa [Function.update_of_ne h] using h1 o'
    · rcases Finset.mem_insert.1 hw with rfl | hw1 <;> rcases Finset.mem_insert.1 hw' with rfl | hw1'
      · exact absurd rfl hww
      · rw [Function.update_self, Function.update_of_ne (hne w' hw1')]
        exact fun h h' => hsB' w' hw1' ⟨r, ℓ, hr, h, h'⟩
      · rw [Function.update_self, Function.update_of_ne (hne w hw1)]
        exact fun h h' => hsB' w hw1 ⟨r, ℓ, hr', h', h⟩
      · rw [Function.update_of_ne (hne w hw1), Function.update_of_ne (hne w' hw1')]
        exact h2 r w hw1 w' hw1' hr hr' hww ℓ

/-- Lemma 3.4. -/
theorem exists_pattern {v : P.Op → ℕ} (h : Possible M P v) :
    ∃ Q : Pattern, Occurs Q M ∧ ∀ M' : World, Occurs Q M' → Possible M' P v := by
  classical
  obtain ⟨E, hstrict, hE⟩ := exists_strict h
  let A := Σ r, M.clock (E.regLine r)
  -- moments that separate the landings, that show a write to a read, and that hide one
  let C1 (x : P.Op × P.Op) (a : A) : Prop := P.IsWrite x.1 a.1 ∧ P.IsWrite x.2 a.1 ∧
    E.land a.1 x.1 < a.2 ∧ a.2 < E.land a.1 x.2
  let C2 (x : P.Op × P.Op) (a : A) : Prop := P.IsWrite x.1 a.1 ∧ P.act x.2 = .read a.1 ∧
    E.land a.1 x.1 < a.2 ∧ M.arr _ (E.line (P.thread x.2)) a.2 < E.time x.2
  let C3 (x : P.Op × P.Op) (a : A) : Prop := P.IsWrite x.1 a.1 ∧ P.act x.2 = .read a.1 ∧
    a.2 < E.land a.1 x.1 ∧ E.time x.2 < M.arr _ (E.line (P.thread x.2)) a.2
  have hfin : ∀ C : P.Op × P.Op → A → Prop, ∃ T : Set A, T.Finite ∧ ∀ x, (∃ a, C x a) → ∃ a ∈ T, C x a :=
    fun C => ⟨range fun x : {x // ∃ a, C x a} => x.2.choose, finite_range _,
      fun x hx => ⟨_, ⟨⟨x, hx⟩, rfl⟩, hx.choose_spec⟩⟩
  obtain ⟨T1, hT1, h1⟩ := hfin C1
  obtain ⟨T2, hT2, h2⟩ := hfin C2
  obtain ⟨T3, hT3, h3⟩ := hfin C3
  have hT : (T1 ∪ T2 ∪ T3).Finite := (hT1.union hT2).union hT3
  refine ⟨tracePattern E _ hT, occurs_tracePattern E _ hT, ?_⟩
  rintro M' ⟨O⟩
  obtain ⟨l, u, hlu, hchain, hreach, hmiss⟩ := Pattern.exists_window O
  obtain ⟨t, ht, htne⟩ := exists_time_land_ne (P := P) (M := M') (line := fun k => O.line (.inl k))
    (regLine := fun r => O.line (.inr r)) (l := fun o => l (.inl o)) (u := fun o => u (.inl o))
    (fun o => (hlu (.inl o)).1.trans (hlu (.inl o)).2)
  let E' : Execution P M' :=
    { line := fun k => O.line (.inl k)
      regLine := fun r => O.line (.inr r)
      time := t
      time_lt := fun o o' hb => by
        have h1 : (t o : ℝ) < u (.inl o) := (ht o).2
        have h2 : (l (.inl o') : ℝ) < t o' := (ht o').1
        exact h1.trans_le ((hchain (.inl o) (.inl o') (congrArg Sum.inl hb.1)
          (Sum.Lex.inl_lt_inl_iff.2 hb.2)).trans h2.le)
      land_ne := htne }
  let τ : ∀ a ∈ T1 ∪ T2 ∪ T3, M'.clock (O.line (.inr a.1)) := fun a ha => O.time (.inr ⟨a, ha⟩)
  -- a recorded moment compares in the same way in `M'`
  have r1 : ∀ w (a : A) (ha : a ∈ T1 ∪ T2 ∪ T3), P.IsWrite w a.1 → E.land a.1 w < a.2 →
      M'.arr _ (O.line (.inr a.1)) (t w) < τ a ha := fun w a ha hw hl =>
    (M'.arr_mono (ht w).2.le).trans_lt ((hreach (.inl w) (.inr ⟨a, ha⟩) ⟨hw, hl⟩).trans
      (WithTop.coe_lt_coe.2 (hlu _).1))
  have m1 : ∀ w (a : A) (ha : a ∈ T1 ∪ T2 ∪ T3), P.IsWrite w a.1 → a.2 < E.land a.1 w →
      τ a ha < M'.arr _ (O.line (.inr a.1)) (t w) := fun w a ha hw hl =>
    (WithTop.coe_lt_coe.2 (hlu _).2).trans
      ((hmiss (.inl w) (.inr ⟨a, ha⟩) ⟨hw, hl⟩).trans_le (M'.arr_mono (ht w).1.le))
  have r2 : ∀ i (a : A) (ha : a ∈ T1 ∪ T2 ∪ T3), P.act i = .read a.1 →
      M.arr _ (E.line (P.thread i)) a.2 < E.time i →
      M'.arr _ (O.line (.inl (P.thread i))) (τ a ha) < t i := fun i a ha hi hl =>
    (M'.arr_mono (hlu (.inr ⟨a, ha⟩)).2.le).trans_lt ((hreach (.inr ⟨a, ha⟩) (.inl i) ⟨hi, hl⟩).trans
      (WithTop.coe_lt_coe.2 (ht i).1))
  have m2 : ∀ i (a : A) (ha : a ∈ T1 ∪ T2 ∪ T3), P.act i = .read a.1 →
      E.time i < M.arr _ (E.line (P.thread i)) a.2 →
      t i < M'.arr _ (O.line (.inl (P.thread i))) (τ a ha) := fun i a ha hi hl =>
    (WithTop.coe_lt_coe.2 (ht i).2).trans ((hmiss (.inr ⟨a, ha⟩) (.inl i) ⟨hi, hl⟩).trans_le
      (M'.arr_mono (hlu (.inr ⟨a, ha⟩)).1.le))
  refine ⟨E', fun i r hi => Execution.returns_congr (E := E) (fun w hw => ⟨fun hk => ?_, ?_⟩)
    (fun w w' hw hw' hk hk' hle => ?_) (hE i r hi)⟩
  · obtain ⟨ℓ, hℓ, hlt⟩ := hstrict r w i hw hi hk
    obtain ⟨s, hs, hs'⟩ := M.exists_gt_arr_lt hlt
    obtain ⟨a, ha, haw, hai, h4, h5⟩ :=
      h2 (w, i) ⟨⟨r, s⟩, hw, hi, hℓ ▸ WithTop.coe_lt_coe.2 hs, hs'⟩
    obtain rfl := hw.reg_eq haw
    have hmem : a ∈ T1 ∪ T2 ∪ T3 := .inl (.inr ha)
    have h6 := r1 w a hmem hw h4
    obtain ⟨ℓ', hℓ'⟩ := WithTop.ne_top_iff_exists.1 h6.ne_top
    rw [← hℓ'] at h6
    exact ⟨ℓ', hℓ'.symm, (M'.arr_mono (WithTop.coe_lt_coe.1 h6).le).trans (r2 i a hmem hi h5).le⟩
  · rintro ⟨ℓ', hℓ', hle⟩
    by_contra hn
    have : ∃ s : M.clock (E.regLine r), s < E.land r w ∧
        E.time i < M.arr _ (E.line (P.thread i)) s := by
      by_cases hl : E.land r w = ⊤
      · obtain ⟨s, hs⟩ := M.exists_lt_arr (E.regLine r) (E.time i)
        exact ⟨s, hl ▸ WithTop.coe_lt_top s, hs⟩
      · obtain ⟨ℓ, hℓ⟩ := WithTop.ne_top_iff_exists.1 hl
        obtain ⟨s, hs, hs'⟩ := M.exists_lt_lt_arr (lt_of_not_ge fun h => hn ⟨ℓ, hℓ.symm, h⟩)
        exact ⟨s, hℓ ▸ WithTop.coe_lt_coe.2 hs, hs'⟩
    obtain ⟨s, hs, hs'⟩ := this
    obtain ⟨a, ha, haw, hai, h4, h5⟩ := h3 (w, i) ⟨⟨r, s⟩, hw, hi, hs, hs'⟩
    obtain rfl := hw.reg_eq haw
    have hmem : a ∈ T1 ∪ T2 ∪ T3 := .inr ha
    have h6 := (m1 w a hmem hw h4).trans_eq hℓ'
    exact absurd ((M'.arr_mono (WithTop.coe_lt_coe.1 h6).le).trans hle) (m2 i a hmem hi h5).not_ge
  · by_cases hww : w = w'
    · rw [hww]
    obtain ⟨ℓ, hℓ, -⟩ := hk
    obtain ⟨ℓ', hℓ', -⟩ := hk'
    have hlt : ℓ < ℓ' := by
      refine lt_of_le_of_ne (WithTop.coe_le_coe.1 (hℓ ▸ hℓ' ▸ hle)) ?_
      rintro rfl
      exact E.land_ne r w w' hw hw' hww ℓ hℓ hℓ'
    obtain ⟨s, hs, hs'⟩ := exists_between hlt
    obtain ⟨a, ha, haw, -, h4, h5⟩ := h1 (w, w')
      ⟨⟨r, s⟩, hw, hw', hℓ ▸ WithTop.coe_lt_coe.2 hs, hℓ' ▸ WithTop.coe_lt_coe.2 hs'⟩
    obtain rfl := hw.reg_eq haw
    have hmem : a ∈ T1 ∪ T2 ∪ T3 := .inl (.inl ha)
    exact ((r1 w a hmem hw h4).trans (m1 w' a hmem hw' h5)).le

/-- Theorem 1.1, one direction at a time: every outcome possible in `M` is possible in `M'` if and only
if every pattern that occurs in `M` occurs in `M'`. -/
theorem possible_imp_iff_occurs_imp {M M' : World} :
    (∀ (P : Program) (v : P.Op → ℕ), Possible M P v → Possible M' P v) ↔
      ∀ Q : Pattern, Occurs Q M → Occurs Q M' := by
  constructor
  · exact fun h Q hQ => Pattern.possible_iff_occurs.1 (h _ _ (Pattern.possible_iff_occurs.2 hQ))
  · intro h P v hv
    obtain ⟨Q, hQ, H⟩ := exists_pattern hv
    exact H M' (h Q hQ)

/-- Theorem 1.1. -/
theorem possible_iff_iff_occurs_iff {M M' : World} :
    (∀ (P : Program) (v : P.Op → ℕ), Possible M P v ↔ Possible M' P v) ↔
      ∀ Q : Pattern, Occurs Q M ↔ Occurs Q M' := by
  simp only [iff_iff_implies_and_implies, forall_and, possible_imp_iff_occurs_imp]

/-- Corollary 4.1. Bits in registers that are written once and read at most twice are enough. -/
theorem exists_bit_program {M M' : World} {P : Program} {v : P.Op → ℕ} (h : Possible M P v)
    (h' : ¬ Possible M' P v) : ∃ (P : Program) (v : P.Op → ℕ), Possible M P v ∧ ¬ Possible M' P v ∧
      (∀ w r a, P.act w = .write r a → a = 1) ∧
      (∀ r, ∃! w, P.IsWrite w r) ∧
      ∀ r, {i | P.act i = .read r}.ncard ≤ 2 := by
  obtain ⟨Q, hQ, H⟩ := exists_pattern h
  exact ⟨Q.program, Q.intended, Pattern.possible_of_occurs hQ,
    fun hp => h' (H M' (Pattern.occurs_of_possible hp)), fun _ _ _ => Pattern.value_eq_one,
    Pattern.written_once, Pattern.read_at_most_twice⟩

end PhysicalMemory
