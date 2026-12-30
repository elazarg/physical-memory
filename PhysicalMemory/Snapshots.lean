module

public import PhysicalMemory.Knowledge
public import PhysicalMemory.StoreBuffering

/-!
# A single apparatus for all inputs

Use the order of a program with one write per register as a schedule
template. Every read position marks a checkpoint observing *all* delivered
bits and the observer's own earlier choices. The address at that position
is immaterial. The same schedule must work for every assignment of bits.
-/

@[expose] public section

namespace PhysicalMemory.Knowledge

open Set

variable {P : Program} {M N : World}

def Fresh (P : Program) : Prop := ∀ r, ∃! w, P.IsWrite w r

def Checkpoint (P : Program) (i : P.Op) : Prop := ∃ r, P.act i = .read r

/-- Immediate memory of one's own choices, plus every reply in view. -/
def Seen (E : Execution P M) (i : P.Op) : Set P.Reg :=
  {r | ∃ w, P.IsWrite w r ∧ (P.Before w i ∨ E.Known r w i)}

/-- All finite input tables are covered by agreement on the full cube of bits. -/
def Replays (M N : World) : Prop :=
  ∀ (P : Program), Fresh P → ∀ E : Execution P M, ∃ F : Execution P N,
    ∀ i, Checkpoint P i → ∀ x y : P.Reg → Bool,
      Agree (Seen E i) x y ↔ Agree (Seen F i) x y

/- Move a checkpoint a little to the right. This makes every receipt strict,
including the ones on addresses other than the address of the read. -/
private theorem room (E : Execution P M) (i : P.Op) :
    ∃ t > E.time i, (∀ j, P.Before i j → (t : ℝ) < E.time j) ∧
    ∀ r w, P.IsWrite w r → ¬ E.Known r w i →
      ∀ ℓ : M.clock (E.regLine r), E.land r w = ℓ → t < M.arr _ (E.line (P.thread i)) ℓ := by
  classical
  let := Fintype.ofFinite P.Op
  have bounds (j : P.Op) : ∃ u > E.time i, (P.Before i j → (u : ℝ) ≤ E.time j) ∧
      ∀ r, P.IsWrite j r → ¬ E.Known r j i → ∀ ℓ : M.clock (E.regLine r), E.land r j = ℓ →
        u < M.arr _ (E.line (P.thread i)) ℓ := by
    have later : ∃ u > E.time i, P.Before i j → (u : ℝ) ≤ E.time j := by
      by_cases h : P.Before i j
      · exact ⟨⟨E.time j, by rw [h.1]; exact (E.time j).2⟩, E.time_lt i j h, fun _ => le_rfl⟩
      · obtain ⟨u, hu⟩ := exists_gt (E.time i)
        exact ⟨u, hu, fun h' => (h h').elim⟩
    obtain ⟨u,hu,hj⟩ := later
    by_cases h : ∃ r, P.IsWrite j r ∧ ¬ E.Known r j i ∧ ∃ ℓ : M.clock (E.regLine r), E.land r j = ℓ
    · obtain ⟨r,hw,hn,ℓ,hℓ⟩ := h
      obtain ⟨a,ha,v,hv,hav⟩ := M.exists_lt_arr_window (lt_of_not_ge fun h => hn ⟨ℓ,hℓ,h⟩)
      refine ⟨min u v, lt_min hu hv, fun h => (show ((min u v : M.clock _) : ℝ) ≤ u from
        min_le_left _ _).trans (hj h), ?_⟩
      intro r' hw' _ ℓ' hℓ'
      obtain rfl := hw.reg_eq hw'
      obtain rfl := WithTop.coe_injective (hℓ.symm.trans hℓ')
      exact (WithTop.coe_le_coe.mpr (min_le_right u v)).trans_lt (hav.trans_le (M.arr_mono ha.le))
    · exact ⟨u, hu, hj, fun r hw hn ℓ hℓ => (h ⟨r,hw,hn,ℓ,hℓ⟩).elim⟩
  choose u hu hj hv using bounds
  obtain ⟨t,ht,ht'⟩ := Order.exists_between_finsets {E.time i} (Finset.univ.image u) (by
    simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ rfl _ ⟨j, rfl⟩
    exact hu j)
  have hlt (j) : t < u j := ht' _ (by simp)
  exact ⟨t, ht _ (by simp), fun j h => lt_of_lt_of_le (show (t : ℝ) < u j from hlt j) (hj j h),
    fun r w hw hn ℓ hℓ => (WithTop.coe_lt_coe.mpr (hlt w)).trans (hv w r hw hn ℓ hℓ)⟩

private theorem delay (E : Execution P M) : ∃ F : Execution P M,
    ∀ i, Checkpoint P i → ∀ r w, P.IsWrite w r →
      (E.Known r w i ↔ F.Known r w i) ∧
      (F.Known r w i → ∃ ℓ : M.clock (F.regLine r),
        F.land r w = ℓ ∧ M.arr _ (F.line (P.thread i)) ℓ < F.time i) := by
  classical
  choose t ht hnext hmiss using room E
  let τ (o : P.Op) := if Checkpoint P o then t o else E.time o
  have hw {o r} (h : P.IsWrite o r) : τ o = E.time o :=
    ite_eq_right (fun ⟨_,ho⟩ => h.not_read ho)
  have hle (o) : E.time o ≤ τ o := by
    unfold τ
    split
    · exact (ht o).le
    · exact le_rfl
  let F : Execution P M :=
    { line := E.line
      regLine := E.regLine
      time := τ
      time_lt := by
        intro o j h
        refine lt_of_lt_of_le ?_ (show (E.time j : ℝ) ≤ τ j from hle j)
        unfold τ
        split
        · exact hnext o j h
        · exact E.time_lt o j h
      land_ne := by
        intro r w w' h h' hne
        rw [hw h, hw h']
        exact E.land_ne r w w' h h' hne }
  refine ⟨F, ?_⟩
  intro i hi r w h
  have hl : F.land r w = E.land r w := congrArg (M.arr _ _) (hw h)
  have ht' : F.time i = t i := ite_eq_left hi
  have back : F.Known r w i → E.Known r w i := by
    rintro ⟨ℓ,he,ha⟩
    by_contra hn
    rw [ht'] at ha
    exact (hmiss i r w h hn ℓ (hl.symm.trans he)).not_ge ha
  have strict : E.Known r w i → ∃ ℓ : M.clock (F.regLine r),
      F.land r w = ℓ ∧ M.arr _ (F.line (P.thread i)) ℓ < F.time i := by
    rintro ⟨ℓ,he,ha⟩
    exact ⟨ℓ, hl.trans he, ha.trans_lt (WithTop.coe_lt_coe.mpr ((ht i).trans_eq ht'.symm))⟩
  exact ⟨⟨fun hk => let ⟨ℓ,he,ha⟩ := strict hk; ⟨ℓ,he,ha.le⟩, back⟩, strict ∘ back⟩

/-- If the copy may reveal more information, every target world suffices.
Put every player and register on the same arbitrarily chosen line. -/
theorem more_information (p : N.Line) (hf : Fresh P) (E : Execution P M) :
    ∃ F : Execution P N, (∀ t, F.line t = p) ∧ (∀ r, F.regLine r = p) ∧
      ∀ i, Checkpoint P i → Seen E i ⊆ Seen F i := by
  obtain ⟨D, hd⟩ := delay E
  let rank (i : P.Op) := {j | D.Precedes j i}.ncard
  have inc {i j} (h : D.Precedes i j) : rank i < rank j :=
    ncard_lt_ncard ⟨fun _ hx => hx.trans h, fun h' => D.not_precedes_self i (h' h)⟩
      (toFinite _)
  obtain ⟨a⟩ : Nonempty (N.clock p) := inferInstance
  obtain ⟨b, hab⟩ := exists_gt a
  obtain ⟨g, hg, -⟩ := exists_strictMono_between (A := ℕ) hab
  let F : Execution P N :=
    { line := fun _ => p
      regLine := fun _ => p
      time := fun i => g (rank i)
      time_lt := fun _ _ h => hg (inc (D.precedes_of_before h))
      land_ne := fun r _ _ hw hw' hne => absurd ((hf r).unique hw hw') hne }
  refine ⟨F, fun _ => rfl, fun _ => rfl, ?_⟩
  rintro i hi r ⟨w, hw, hb | hk⟩
  · exact ⟨w, hw, .inl hb⟩
  obtain ⟨h, hs⟩ := hd i hi r w hw
  obtain ⟨ℓ, hl, ha⟩ := hs (h.mp hk)
  have hwi : D.Precedes w i := (M.arr_le_of_arr_le hl.le _).trans_lt ha
  exact ⟨w, hw, .inr ⟨g (rank w), N.arr_self _ _, by
    rw [N.arr_self]
    exact WithTop.coe_le_coe.mpr (hg (inc hwi)).le⟩⟩

section Marks

attribute [local instance] Program.regOrder

variable (E : Execution P M)
variable (T : Set (Σ r, M.clock (E.regLine r))) (hT : T.Finite)

/-- Use the chains and order of the usual trace pattern. Compare every register
mark with every operation, independently of the operation's address. -/
private noncomputable def snapshotPattern : Pattern where
  Chain := P.Thread ⊕ P.Reg
  Event := P.Op ⊕ T
  finite_chain := inferInstance
  finite := have := hT.to_subtype; inferInstance
  order := (tracePattern E T hT).order
  chain := Sum.map P.thread fun a => a.1.1
  Reaches
    | .inl w, .inr a => E.land a.1.1 w < a.1.2
    | .inr a, .inl i => M.arr _ (E.line (P.thread i)) a.1.2 < E.time i
    | _, _ => False
  Misses
    | .inl w, .inr a => a.1.2 < E.land a.1.1 w
    | .inr a, .inl i => E.time i < M.arr _ (E.line (P.thread i)) a.1.2
    | _, _ => False
  reaches_ne := by rintro (w | a) (w' | a') h <;> first | exact h.elim | simp
  misses_ne := by rintro (w | a) (w' | a') h <;> first | exact h.elim | simp

private theorem occurs_snapshot : Occurs (snapshotPattern E T hT) M :=
  ⟨{ line := Sum.elim E.line E.regLine
     time := fun e => match e with
       | .inl o => E.time o
       | .inr a => a.1.2
     time_lt := by
       rintro (o | a) (o' | a') hc hlt
       · exact E.time_lt o o' ⟨Sum.inl_injective hc, Sum.Lex.inl_lt_inl_iff.mp hlt⟩
       · cases hc
       · cases hc
       · have hr : a.1.1 = a'.1.1 := Sum.inr_injective hc
         rcases Prod.Lex.toLex_lt_toLex.mp (Sum.Lex.inr_lt_inr_iff.mp hlt) with h | ⟨_, h⟩
         · dsimp only at h
           rw [hr] at h
           exact (lt_irrefl _ h).elim
         · exact h
     reaches := by rintro (w | a) (w' | a') h <;> first | exact h | exact h.elim
     misses := by rintro (w | a) (w' | a') h <;> first | exact h | exact h.elim }⟩

private theorem transfer (h : ∀ Q, Occurs Q M → Occurs Q N) (hf : Fresh P)
    (E : Execution P M) : ∃ F : Execution P N, ∀ i, Checkpoint P i → Seen E i = Seen F i := by
  classical
  obtain ⟨D, hd⟩ := delay E
  let Index := {x : P.Reg × P.Op × P.Op // P.IsWrite x.2.1 x.1 ∧ Checkpoint P x.2.2}
  have ex (x : Index) : ∃ a : M.clock (D.regLine x.1.1),
      (D.Known x.1.1 x.1.2.1 x.1.2.2 →
        D.land x.1.1 x.1.2.1 < a ∧ M.arr _ (D.line (P.thread x.1.2.2)) a < D.time x.1.2.2) ∧
      (¬ D.Known x.1.1 x.1.2.1 x.1.2.2 →
        a < D.land x.1.1 x.1.2.1 ∧ D.time x.1.2.2 < M.arr _ (D.line (P.thread x.1.2.2)) a) := by
    obtain ⟨⟨r,w,i⟩, hw, hi⟩ := x
    dsimp only
    by_cases hk : D.Known r w i
    · obtain ⟨ℓ,he,ha⟩ := (hd i hi r w hw).2 hk
      obtain ⟨s,hs,hs'⟩ := M.exists_gt_arr_lt ha
      exact ⟨s, fun _ => ⟨he ▸ WithTop.coe_lt_coe.mpr hs, hs'⟩, fun hn => (hn hk).elim⟩
    · by_cases hl : D.land r w = ⊤
      · obtain ⟨s,hs⟩ := M.exists_lt_arr (D.regLine r) (D.time i)
        exact ⟨s, fun h => (hk h).elim, fun _ => ⟨hl ▸ WithTop.coe_lt_top s, hs⟩⟩
      obtain ⟨ℓ,he⟩ := WithTop.ne_top_iff_exists.mp hl
      obtain ⟨s,hs,hs'⟩ := M.exists_lt_lt_arr (lt_of_not_ge fun h => hk ⟨ℓ,he.symm,h⟩)
      exact ⟨s, fun h => (hk h).elim, fun _ => ⟨he ▸ WithTop.coe_lt_coe.mpr hs, hs'⟩⟩
  choose a ha using ex
  let mark (x : Index) : Σ r, M.clock (D.regLine r) := ⟨x.1.1, a x⟩
  obtain ⟨O⟩ := h _ (occurs_snapshot D (range mark) (finite_range mark))
  let F : Execution P N :=
    { line := fun k => O.line (.inl k)
      regLine := fun r => O.line (.inr r)
      time := fun o => O.time (.inl o)
      time_lt := fun o j hb => O.time_lt _ _ (congrArg Sum.inl hb.1) (Sum.Lex.inl_lt_inl_iff.mpr hb.2)
      land_ne := fun r w w' hw hw' hn => (hn ((hf r).unique hw hw')).elim }
  have same (i) (hi : Checkpoint P i) (r w) (hw : P.IsWrite w r) :
      E.Known r w i ↔ F.Known r w i := by
    rw [(hd i hi r w hw).1]
    let x : Index := ⟨(r,w,i), hw, hi⟩
    let b : range mark := ⟨_, mem_range_self x⟩
    constructor
    · intro hk
      obtain ⟨hs,ht⟩ := (ha x).1 hk
      have h1 := O.reaches (.inl w) (.inr b) hs
      have h2 := O.reaches (.inr b) (.inl i) ht
      obtain ⟨ℓ,he⟩ := WithTop.ne_top_iff_exists.mp h1.ne_top
      rw [← he] at h1
      exact ⟨ℓ, he.symm, (N.arr_mono (WithTop.coe_lt_coe.mp h1).le).trans h2.le⟩
    · rintro ⟨ℓ,he,hle⟩
      by_contra hn
      obtain ⟨hs,ht⟩ := (ha x).2 hn
      have h1 := (O.misses (.inl w) (.inr b) hs).trans_eq he
      have h2 := O.misses (.inr b) (.inl i) ht
      exact h2.not_ge ((N.arr_mono (WithTop.coe_lt_coe.mp h1).le).trans hle)
  refine ⟨F, fun i hi => ?_⟩
  ext r
  exact ⟨fun ⟨w,hw,hk⟩ => ⟨w,hw,hk.imp_right (same i hi r w hw).mp⟩,
    fun ⟨w,hw,hk⟩ => ⟨w,hw,hk.imp_right (same i hi r w hw).mpr⟩⟩

end Marks

/-- Vary one input at a time to recover the visible set from the partition. -/
theorem agree_iff_equal {A : Type} {S U : Set A} :
    (∀ x y : A → Bool, Agree S x y ↔ Agree U x y) ↔ S = U := by
  classical
  refine ⟨fun ha => ?_, fun he => by rw [he]; exact fun _ _ => Iff.rfl⟩
  ext a
  have hidden (T : Set A) : Agree T (fun _ => false) (fun b => decide (b = a)) ↔ a ∉ T := by
    constructor
    · intro h ha'
      simpa using h a ha'
    · intro h b hb
      have hne : b ≠ a := fun he => h (he ▸ hb)
      simp [hne]
  exact not_iff_not.mp ((hidden S).symm.trans ((ha _ _).trans (hidden U)))

private theorem value (hf : Fresh P) (E : Execution P M) (i : P.Op) {r : P.Reg}
    {w : P.Op} {a : ℕ} (hw : P.act w = .write r a) :
    (r ∈ Seen E i → E.Returns r i a) ∧ (r ∉ Seen E i → E.Returns r i 0) := by
  have hu : ∀ u, P.IsWrite u r → u = w := fun _ h => (hf r).unique h ⟨_,hw⟩
  constructor
  · rintro ⟨u, h, hk⟩
    obtain rfl := hu u h
    by_cases hknown : E.Known r u i
    · exact Execution.returns_of_unique hw hu hknown
    exact .inl ⟨u,hw,hk.resolve_right hknown,hknown, fun v hv _ _ => (hu v hv).le⟩
  · intro hn
    exact .inr ⟨fun u h hb => (hn ⟨u,h,.inl hb⟩).elim,
      .inr ⟨rfl, fun u h hk => hn ⟨u,h,.inr hk⟩⟩⟩

private theorem replay_reads (h : Replays M N) (hf : Fresh P) {v : P.Op → ℕ}
    (hp : Possible M P v) : Possible N P v := by
  obtain ⟨E, he⟩ := hp
  obtain ⟨F, hf'⟩ := h P hf E
  refine ⟨F, ?_⟩
  intro i r hi
  obtain ⟨w, ⟨a,hw⟩, _⟩ := hf r
  have hs := agree_iff_equal.mp (hf' i ⟨r,hi⟩)
  have hu {z : ℕ} (hz : E.Returns r i z) : v i = z :=
    (E.existsUnique_returns r i).unique (he i r hi) hz
  by_cases hk : r ∈ Seen E i
  · rw [hu ((value hf E i hw).1 hk)]
    exact (value hf F i hw).1 (hs ▸ hk)
  · rw [hu ((value hf E i hw).2 hk)]
    exact (value hf F i hw).2 (hs ▸ hk)

/-- The same invariant, even though one apparatus now serves *every* input.
There are no clock readings or prescribed locations in the test. -/
theorem replays_iff :
    Replays M N ↔ ∀ (P : Program) (v : P.Op → ℕ), Possible M P v → Possible N P v := by
  rw [possible_imp_iff_occurs_imp]
  constructor
  · intro h Q hQ
    exact Pattern.possible_iff_occurs.mp
      (replay_reads h Q.written_once (Pattern.possible_iff_occurs.mpr hQ))
  · intro h P hf E
    obtain ⟨F,hF⟩ := transfer h hf E
    exact ⟨F, fun i hi => agree_iff_equal.mpr (hF i hi)⟩

end PhysicalMemory.Knowledge
