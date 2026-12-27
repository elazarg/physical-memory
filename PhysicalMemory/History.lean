module

public import PhysicalMemory.Trace

/-!
# Histories and the laws

Section 5 of the memory paper. A history is a pattern in which every pair of events is decided. The six laws
hold for the set of histories that occur in a world (Lemma 5.2).
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-- A history. For events `e` and `f` of different chains, `lt e f` says that `e` reaches `f`, and otherwise
`e` misses `f`. On one chain `lt` is the order of the chain. A chain without events has no meaning. -/
structure History where
  Chain : Type
  Event : Type
  finite : Finite Event
  nonempty : Nonempty Event
  chain : Event → Chain
  lt : Event → Event → Prop
  irrefl : ∀ e, ¬ lt e e
  trans_chain : ∀ e f g, chain e = chain f → chain f = chain g → lt e f → lt f g → lt e g
  total_chain : ∀ e f, chain e = chain f → e ≠ f → lt e f ∨ lt f e

attribute [instance] History.finite History.nonempty

/-- `K` is what remains of `H` if some events are dropped, up to the names of events and chains. -/
structure History.Emb (K H : History) where
  toFun : K.Event → H.Event
  chain_iff : ∀ e f, H.chain (toFun e) = H.chain (toFun f) ↔ K.chain e = K.chain f
  lt_iff : ∀ e f, H.lt (toFun e) (toFun f) ↔ K.lt e f

instance {K H : History} : CoeFun (K.Emb H) fun _ => K.Event → H.Event := ⟨History.Emb.toFun⟩

theorem History.Emb.injective {K H : History} (g : K.Emb H) : Function.Injective g := by
  intro e f h
  by_contra hne
  rcases K.total_chain e f ((g.chain_iff e f).1 (congrArg _ h)) hne with h' | h'
  · exact H.irrefl _ (h ▸ (g.lt_iff e f).2 h')
  · exact H.irrefl _ (h ▸ (g.lt_iff f e).2 h')

/-- Lines for the chains and times for the events. This is `Occurrence` for histories. -/
structure History.Occurrence (H : History) (M : World) where
  line : H.Chain → M.Line
  time : ∀ e, M.clock (line (H.chain e))
  time_lt : ∀ e f, H.chain e = H.chain f → H.lt e f → (time e : ℝ) < time f
  reaches : ∀ e f, H.chain e ≠ H.chain f → H.lt e f → M.arr _ (line (H.chain f)) (time e) < time f
  misses : ∀ e f, H.chain e ≠ H.chain f → ¬ H.lt e f → time f < M.arr _ (line (H.chain f)) (time e)

/-- The set of histories that occur in a world. -/
def World.Hist (M : World) : Set History := {H | Nonempty (H.Occurrence M)}

/-- The histories that occur with the events of each line `p` in a set `I p` of its moments. We need this only
for the independence of law VI. -/
def World.HistIn (M : World) (I : ∀ p, Set (M.clock p)) : Set History :=
  {H | ∃ O : H.Occurrence M, ∀ e, O.time e ∈ I (O.line (H.chain e))}

theorem World.histIn_univ (M : World) : M.HistIn (fun _ => univ) = M.Hist :=
  ext fun _ => ⟨fun ⟨O, _⟩ => ⟨O⟩, fun ⟨O⟩ => ⟨O, fun _ => trivial⟩⟩

/-- The sets `I p` are open, in terms of the order. -/
def World.OpenIn (M : World) (I : ∀ p, Set (M.clock p)) : Prop :=
  ∀ p, ∀ t ∈ I p, ∃ l u, l < t ∧ t < u ∧ ∀ s, l ≤ s → s ≤ u → s ∈ I p

theorem World.openIn_univ (M : World) : M.OpenIn fun _ => univ := fun _ t _ =>
  let ⟨l, hl⟩ := exists_lt t; let ⟨u, hu⟩ := exists_gt t; ⟨l, u, hl, hu, fun _ _ _ => trivial⟩

/-! ### The laws -/

/-- Histories that differ only in the names of chains and events are regarded as the same. -/
def Invariant (𝓗 : Set History) : Prop :=
  ∀ H ∈ 𝓗, ∀ K, (∃ g : H.Emb K, Function.Surjective g) → K ∈ 𝓗

/-- The history `L` has one more event than `H`, the event `x`, on one of the chains of `H`. -/
def History.Emb.Extends {H L : History} (g : H.Emb L) (x : L.Event) : Prop :=
  x ∉ range g ∧ (∀ y, y ≠ x → y ∈ range g) ∧ ∃ e, L.chain x = L.chain (g e)

/-- Law I. -/
def LawOrder (𝓗 : Set History) : Prop := ∀ H ∈ 𝓗, ∀ e f g, H.lt e f → H.lt f g → H.lt e g

/-- Law II. -/
def LawRestriction (𝓗 : Set History) : Prop := ∀ H ∈ 𝓗, ∀ K : History, Nonempty (K.Emb H) → K ∈ 𝓗

/-- Law III. -/
def LawJointEmbedding (𝓗 : Set History) : Prop :=
  ∀ H ∈ 𝓗, ∀ K ∈ 𝓗, ∃ L ∈ 𝓗, ∃ (g : H.Emb L) (h : K.Emb L), ∀ e f, L.chain (g e) ≠ L.chain (h f)

/-- Law IV. In the first part `x` is the duplicate of `e`, and in the second `g' e` is the copy of `e`, for
the events `e` on the chain of `c`. -/
def LawDuplication (𝓗 : Set History) : Prop :=
  (∀ H ∈ 𝓗, ∀ e : H.Event, ∃ L ∈ 𝓗, ∃ (g : H.Emb L) (x : L.Event), g.Extends x ∧
    L.chain x = L.chain (g e) ∧
    ∀ f, (L.lt x (g f) ↔ H.lt e f) ∧ (L.lt (g f) x ↔ H.lt f e ∨ f = e)) ∧
  ∀ H ∈ 𝓗, ∀ c : H.Event, ∃ L ∈ 𝓗, ∃ (g : H.Emb L) (g' : {e // H.chain e = H.chain c} → L.Event),
    (∀ y, y ∈ range g ∨ y ∈ range g') ∧ (∀ e e', L.chain (g' e) = L.chain (g' e')) ∧
    (∀ e f, L.chain (g' e) ≠ L.chain (g f)) ∧ (∀ e e', L.lt (g' e) (g' e') ↔ H.lt e e') ∧
    ∀ e f, (L.lt (g' e) (g f) ↔ H.lt e f) ∧ (L.lt (g f) (g' e) ↔ H.lt f e ∨ f = e)

/-- Law V. -/
def LawInterpolation (𝓗 : Set History) : Prop :=
  (∀ H ∈ 𝓗, ∀ e e' f : H.Event, H.chain e = H.chain e' → H.lt e e' → H.chain f ≠ H.chain e → H.lt e f →
    ∃ L ∈ 𝓗, ∃ (g : H.Emb L) (x : L.Event), g.Extends x ∧ L.chain x = L.chain (g f) ∧
      L.lt (g e) x ∧ ¬ L.lt (g e') x) ∧
  ∀ H ∈ 𝓗, ∀ e e' f f' : H.Event, H.chain e = H.chain e' → H.lt e e' → H.chain f ≠ H.chain e → H.lt e f →
    H.chain f = H.chain f' → H.lt f f' → ¬ H.lt e' f' →
    ∃ L ∈ 𝓗, ∃ (g : H.Emb L) (x : L.Event), g.Extends x ∧ L.chain x = L.chain (g e) ∧
      ¬ L.lt x (g f) ∧ L.lt x (g f')

/-- Law VI. The other chain is the chain of `c`. -/
def LawUnboundedness (𝓗 : Set History) : Prop :=
  ∀ H ∈ 𝓗, ∀ f c : H.Event, H.chain c ≠ H.chain f →
    ∃ L ∈ 𝓗, ∃ (g : H.Emb L) (x : L.Event), g.Extends x ∧ L.chain x = L.chain (g c) ∧ ¬ L.lt x (g f)

/-! ### Points in general position -/

namespace World

variable (M : World)

/-- On one line a signal arrives when it is sent. -/
theorem arr_lt_iff {p q : M.Line} (h : p = q) {s : M.clock p} {t : M.clock q} :
    M.arr p q s < t ↔ (s : ℝ) < t := by
  subst h; rw [M.arr_self, WithTop.coe_lt_coe]; exact Iff.rfl

theorem lt_arr_iff {p q : M.Line} (h : p = q) {s : M.clock p} {t : M.clock q} :
    t < M.arr p q s ↔ (t : ℝ) < s := by
  subst h; rw [M.arr_self, WithTop.coe_lt_coe]; exact Iff.rfl

theorem arr_injOn {p q : M.Line} {s s' : M.clock p} {t : M.clock q} (h : M.arr p q s = t)
    (h' : M.arr p q s' = t) : s = s' := by
  rcases lt_trichotomy s s' with hs | hs | hs
  · exact absurd (M.arr_lt hs (h ▸ WithTop.coe_ne_top)) (h.trans h'.symm).not_lt
  · exact hs
  · exact absurd (M.arr_lt hs (h' ▸ WithTop.coe_ne_top)) (h'.trans h.symm).not_lt

/-- One more point, such that no signal arrives exactly at a point. -/
theorem exists_generic_point {ι : Type*} [Finite ι] {p : M.Line} {l u : M.clock p} (hlu : l < u)
    (line : ι → M.Line) (t : ∀ i, M.clock (line i)) :
    ∃ s, l < s ∧ s < u ∧ ∀ i, M.arr p (line i) s ≠ t i ∧ M.arr (line i) p (t i) ≠ s := by
  have hB : ∀ i, {s | M.arr p (line i) s = t i ∨ M.arr (line i) p (t i) = s}.Finite := fun i =>
    ((show {s | M.arr p (line i) s = t i}.Subsingleton from fun _ h _ h' => M.arr_injOn h h').finite).union
      (show {s : M.clock p | M.arr (line i) p (t i) = s}.Subsingleton from fun _ h _ h' =>
        WithTop.coe_injective (h.symm.trans h')).finite
  obtain ⟨s, hs, hsB⟩ := (Ioo_infinite hlu).exists_notMem_finite (finite_iUnion hB)
  exact ⟨s, hs.1, hs.2, fun i => not_or.1 fun h => hsB (mem_iUnion.2 ⟨i, h⟩)⟩

/-- Points in given windows, such that no signal arrives exactly at a point. -/
theorem exists_generic {ι : Type*} [Finite ι] (line : ι → M.Line) (l u : ∀ i, M.clock (line i))
    (hlu : ∀ i, l i < u i) : ∃ t : ∀ i, M.clock (line i), (∀ i, l i < t i ∧ t i < u i) ∧
      ∀ i j, i ≠ j → M.arr _ (line j) (t i) ≠ t j := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ S : Finset ι, ∃ t : ∀ i, M.clock (line i), (∀ i, l i < t i ∧ t i < u i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → M.arr _ (line j) (t i) ≠ t j by
    obtain ⟨t, h1, h2⟩ := H Finset.univ
    exact ⟨t, h1, fun i j => h2 i (Finset.mem_univ _) j (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    choose t ht using fun i => exists_between (hlu i)
    exact ⟨t, ht, by simp⟩
  | insert o S ho ih =>
    obtain ⟨t, h1, h2⟩ := ih
    obtain ⟨s, hs1, hs2, hs⟩ := M.exists_generic_point (hlu o) line t
    have hne : ∀ w ∈ S, w ≠ o := fun w hw h => ho (h ▸ hw)
    refine ⟨Function.update t o s, fun i => ?_, fun i hi j hj hij => ?_⟩
    · by_cases h : i = o
      · subst h; simpa using ⟨hs1, hs2⟩
      · simpa [Function.update_of_ne h] using h1 i
    · rcases Finset.mem_insert.1 hi with rfl | hi' <;> rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact absurd rfl hij
      · rw [Function.update_self, Function.update_of_ne (hne j hj')]
        exact (hs j).1
      · rw [Function.update_self, Function.update_of_ne (hne i hi')]
        exact (hs i).2
      · rw [Function.update_of_ne (hne i hi'), Function.update_of_ne (hne j hj')]
        exact h2 i hi' j hj' hij

/-- The history of finitely many points of a world in general position. -/
def pointHistory {ι κ : Type} [Finite ι] [Nonempty ι] (chain : ι → κ) (line : κ → M.Line)
    (time : ∀ i, M.clock (line (chain i)))
    (h : ∀ i j, i ≠ j → M.arr _ (line (chain j)) (time i) ≠ time j) : History where
  Chain := κ
  Event := ι
  finite := inferInstance
  nonempty := inferInstance
  chain := chain
  lt i j := M.arr _ (line (chain j)) (time i) < time j
  irrefl i := by rw [M.arr_self]; exact lt_irrefl _
  trans_chain _ _ _ _ _ h h' := (M.arr_le_of_arr_le h.le _).trans_lt h'
  total_chain i j hc hij := by
    have hl := congrArg line hc
    rw [M.arr_lt_iff hl, M.arr_lt_iff hl.symm]
    refine lt_or_gt_of_ne fun h' => h i j hij ?_
    refine le_antisymm (not_lt.1 ?_) (not_lt.1 ?_)
    · rw [M.lt_arr_iff hl]; exact h'.le.not_gt
    · rw [M.arr_lt_iff hl]; exact h'.ge.not_gt

theorem pointHistory_memIn {ι κ : Type} [Finite ι] [Nonempty ι] {chain : ι → κ} {line : κ → M.Line}
    {time : ∀ i, M.clock (line (chain i))}
    (h : ∀ i j, i ≠ j → M.arr _ (line (chain j)) (time i) ≠ time j) {I : ∀ p, Set (M.clock p)}
    (hin : ∀ i, time i ∈ I (line (chain i))) : M.pointHistory chain line time h ∈ M.HistIn I :=
  ⟨{ line := line
     time := time
     time_lt := fun _ _ hc h => (M.arr_lt_iff (congrArg line hc)).1 h
     reaches := fun _ _ _ h => h
     misses := fun i j hc hn => lt_of_le_of_ne (not_lt.1 hn)
      (h i j fun h => hc (congrArg _ h)).symm }, hin⟩

theorem pointHistory_mem {ι κ : Type} [Finite ι] [Nonempty ι] {chain : ι → κ} {line : κ → M.Line}
    {time : ∀ i, M.clock (line (chain i))}
    (h : ∀ i j, i ≠ j → M.arr _ (line (chain j)) (time i) ≠ time j) :
    M.pointHistory chain line time h ∈ M.Hist :=
  M.histIn_univ ▸ M.pointHistory_memIn h fun _ => trivial

end World

/-! ### The laws hold in every world -/

namespace History.Occurrence

variable {H : History} {M : World} (O : H.Occurrence M)

theorem lt_arr {e f : H.Event} (hef : e ≠ f) (h : ¬ H.lt e f) :
    O.time f < M.arr _ (O.line (H.chain f)) (O.time e) := by
  by_cases hc : H.chain e = H.chain f
  · exact (M.lt_arr_iff (congrArg O.line hc)).2
      (O.time_lt f e hc.symm ((H.total_chain e f hc hef).resolve_left h))
  · exact O.misses e f hc h

theorem arr_lt_iff (e f : H.Event) : M.arr _ (O.line (H.chain f)) (O.time e) < O.time f ↔ H.lt e f := by
  constructor
  · intro h
    by_contra hn
    by_cases hef : e = f
    · subst hef; rw [M.arr_self] at h; exact lt_irrefl _ h
    · exact lt_asymm h (O.lt_arr hef hn)
  · intro h
    by_cases hc : H.chain e = H.chain f
    · exact (M.arr_lt_iff (congrArg O.line hc)).2 (O.time_lt e f hc h)
    · exact O.reaches e f hc h

theorem generic (e f : H.Event) (hef : e ≠ f) : M.arr _ (O.line (H.chain f)) (O.time e) ≠ O.time f := by
  by_cases h : H.lt e f
  · exact ((O.arr_lt_iff e f).2 h).ne
  · exact (O.lt_arr hef h).ne'

include O in
theorem lt_trans {e f g : H.Event} (h : H.lt e f) (h' : H.lt f g) : H.lt e g :=
  (O.arr_lt_iff e g).1 ((M.arr_le_of_arr_le ((O.arr_lt_iff e f).2 h).le _).trans_lt
    ((O.arr_lt_iff f g).2 h'))

/-- The conditions of a history as a pattern in which every event has its own chain. -/
noncomputable def _root_.PhysicalMemory.History.separate (H : History) : Pattern where
  Chain := H.Event
  Event := H.Event
  finite_chain := inferInstance
  finite := inferInstance
  order := by classical exact linearOrderOfSTO WellOrderingRel
  chain := id
  Reaches := H.lt
  Misses e f := e ≠ f ∧ ¬ H.lt e f
  reaches_ne e _ h h' := H.irrefl e (by cases h'; exact h)
  misses_ne _ _ h := h.1

/-- Windows around the events in which all relations persist. -/
theorem exists_window : ∃ l u : ∀ e, M.clock (O.line (H.chain e)),
    (∀ e, l e < O.time e ∧ O.time e < u e) ∧
      (∀ e f, H.lt e f → M.arr _ (O.line (H.chain f)) (u e) < l f) ∧
      ∀ e f, e ≠ f → ¬ H.lt e f → u f < M.arr _ (O.line (H.chain f)) (l e) := by
  let O' : PhysicalMemory.Occurrence H.separate M :=
    { line := fun e => O.line (H.chain e)
      time := O.time
      time_lt := by rintro e _ rfl h; exact absurd h (lt_irrefl (α := H.separate.Event) _)
      reaches := fun e f h => (O.arr_lt_iff e f).2 h
      misses := fun e f h => O.lt_arr h.1 h.2 }
  obtain ⟨l, u, h1, -, h2, h3⟩ := Pattern.exists_window O'
  exact ⟨l, u, h1, h2, fun e f h h' => h3 e f ⟨h, h'⟩⟩

/-- The same with windows inside the sets `I p`. -/
theorem exists_window_in {I : ∀ p, Set (M.clock p)} (hI : M.OpenIn I)
    (hO : ∀ e, O.time e ∈ I (O.line (H.chain e))) : ∃ l u : ∀ e, M.clock (O.line (H.chain e)),
    (∀ e, l e < O.time e ∧ O.time e < u e) ∧
      (∀ e f, H.lt e f → M.arr _ (O.line (H.chain f)) (u e) < l f) ∧
      (∀ e f, e ≠ f → ¬ H.lt e f → u f < M.arr _ (O.line (H.chain f)) (l e)) ∧
      ∀ e s, l e ≤ s → s ≤ u e → s ∈ I (O.line (H.chain e)) := by
  obtain ⟨l, u, h1, h2, h3⟩ := O.exists_window
  choose l' u' hl hu h using fun e => hI _ _ (hO e)
  refine ⟨fun e => max (l e) (l' e), fun e => min (u e) (u' e),
    fun e => ⟨max_lt (h1 e).1 (hl e), lt_min (h1 e).2 (hu e)⟩, fun e f hef => ?_, fun e f hne hef => ?_,
    fun e s hs hs' => h e s ((le_max_right _ _).trans hs) (hs'.trans (min_le_right _ _))⟩
  · exact (M.arr_mono (min_le_left _ _)).trans_lt
      ((h2 e f hef).trans_le (WithTop.coe_le_coe.2 (le_max_left _ _)))
  · exact (WithTop.coe_le_coe.2 (min_le_left _ _)).trans_lt
      ((h3 e f hne hef).trans_le (M.arr_mono (le_max_left _ _)))

/-- The history with one more point on the line of the event `c`. -/
theorem exists_extend {I : ∀ p, Set (M.clock p)} (hO : ∀ e, O.time e ∈ I (O.line (H.chain e)))
    (c : H.Event) {s : M.clock (O.line (H.chain c))} (hsI : s ∈ I (O.line (H.chain c)))
    (hs : ∀ f, M.arr _ (O.line (H.chain f)) s ≠ O.time f ∧ M.arr _ (O.line (H.chain c)) (O.time f) ≠ s) :
    ∃ L ∈ M.HistIn I, ∃ (g : H.Emb L) (x : L.Event), g.Extends x ∧ L.chain x = L.chain (g c) ∧
      ∀ f, (L.lt x (g f) ↔ M.arr _ (O.line (H.chain f)) s < O.time f) ∧
        (L.lt (g f) x ↔ M.arr _ (O.line (H.chain c)) (O.time f) < s) := by
  let chain : Option H.Event → H.Chain := fun x => match x with | none => H.chain c | some e => H.chain e
  let time : ∀ x, M.clock (O.line (chain x)) := fun x => match x with | none => s | some e => O.time e
  have hgen : ∀ x y, x ≠ y → M.arr _ (O.line (chain y)) (time x) ≠ time y := by
    rintro (_ | e) (_ | f) h
    · exact absurd rfl h
    · exact (hs f).1
    · exact (hs e).2
    · exact O.generic e f fun h' => h (congrArg some h')
  refine ⟨_, M.pointHistory_memIn (chain := chain) (line := O.line) (time := time) hgen (by
    rintro (_ | e); exacts [hsI, hO e]),
    ⟨some, fun e f => Iff.rfl, O.arr_lt_iff⟩, none, ⟨?_, ?_, c, rfl⟩, rfl, fun f => ⟨Iff.rfl, Iff.rfl⟩⟩
  · rintro ⟨e, h⟩; cases h
  · rintro (_ | e) h
    · exact absurd rfl h
    · exact ⟨e, rfl⟩

end History.Occurrence

namespace World

variable (M : World) {I : ∀ p, Set (M.clock p)}

theorem hist_nonempty : M.Hist.Nonempty := by
  obtain ⟨p⟩ := M.nonempty
  obtain ⟨a⟩ : Nonempty (M.clock p) := inferInstance
  exact ⟨_, M.pointHistory_mem (ι := Unit) (κ := Unit) (chain := id) (line := fun _ => p)
    (time := fun _ => a) fun _ _ h => absurd rfl h⟩

theorem lawOrder_in : LawOrder (M.HistIn I) := fun _ ⟨O, _⟩ _ _ _ => O.lt_trans

theorem lawRestriction_in : LawRestriction (M.HistIn I) := by
  classical
  rintro H ⟨O, hO⟩ K ⟨g⟩
  obtain ⟨p₀⟩ := M.nonempty
  let line : K.Chain → M.Line := fun c =>
    if h : ∃ e, K.chain e = c then O.line (H.chain (g h.choose)) else p₀
  have hline : ∀ e, line (K.chain e) = O.line (H.chain (g e)) := fun e => by
    have h : ∃ e', K.chain e' = K.chain e := ⟨e, rfl⟩
    exact (dite_eq_left h).trans (congrArg O.line ((g.chain_iff _ _).2 h.choose_spec))
  have key : ∀ (p q p' q' : M.Line) (s : M.clock p) (t : M.clock q) (hp : p' = p) (hq : q' = q),
      (M.arr p' q' ⟨s, hp ▸ s.2⟩ < (⟨t, hq ▸ t.2⟩ : M.clock q') ↔ M.arr p q s < t) ∧
        ((⟨t, hq ▸ t.2⟩ : M.clock q') < M.arr p' q' ⟨s, hp ▸ s.2⟩ ↔ t < M.arr p q s) := by
    rintro _ _ p q s t rfl rfl; exact ⟨Iff.rfl, Iff.rfl⟩
  have key' : ∀ (p p' : M.Line) (s : M.clock p) (hp : p' = p), s ∈ I p →
      (⟨s, hp ▸ s.2⟩ : M.clock p') ∈ I p' := by
    rintro p _ s rfl h; exact h
  exact ⟨{
    line := line
    time := fun e => ⟨O.time (g e), by rw [hline e]; exact (O.time (g e)).2⟩
    time_lt := fun e f hc h => O.time_lt _ _ ((g.chain_iff e f).2 hc) ((g.lt_iff e f).2 h)
    reaches := fun e f hc h => (key _ _ _ _ _ _ (hline e) (hline f)).1.2
      (O.reaches _ _ ((g.chain_iff e f).not.2 hc) ((g.lt_iff e f).2 h))
    misses := fun e f hc h => (key _ _ _ _ _ _ (hline e) (hline f)).2.2
      (O.misses _ _ ((g.chain_iff e f).not.2 hc) ((g.lt_iff e f).not.2 h)) },
    fun e => key' _ _ _ (hline e) (hO (g e))⟩

theorem lawJointEmbedding_in (hI : M.OpenIn I) : LawJointEmbedding (M.HistIn I) := by
  rintro H ⟨O, hO⟩ K ⟨O', hO'⟩
  obtain ⟨l, u, h1, h2, h3, h4⟩ := O.exists_window_in hI hO
  obtain ⟨l', u', h1', h2', h3', h4'⟩ := O'.exists_window_in hI hO'
  let chain : H.Event ⊕ K.Event → H.Chain ⊕ K.Chain := Sum.map H.chain K.chain
  let line : H.Chain ⊕ K.Chain → M.Line := Sum.elim O.line O'.line
  let l₀ : ∀ x, M.clock (line (chain x)) := fun x => match x with | .inl e => l e | .inr e => l' e
  let u₀ : ∀ x, M.clock (line (chain x)) := fun x => match x with | .inl e => u e | .inr e => u' e
  obtain ⟨t, ht, hgen⟩ := M.exists_generic (fun x => line (chain x)) l₀ u₀ (by
    rintro (e | e)
    exacts [(h1 e).1.trans (h1 e).2, (h1' e).1.trans (h1' e).2])
  have key : ∀ {N : History} (P : N.Occurrence M) (l u t : ∀ e, M.clock (P.line (N.chain e))),
      (∀ e, l e < t e ∧ t e < u e) → (∀ e f, N.lt e f → M.arr _ (P.line (N.chain f)) (u e) < l f) →
      (∀ e f, e ≠ f → ¬ N.lt e f → u f < M.arr _ (P.line (N.chain f)) (l e)) →
      ∀ e f, M.arr _ (P.line (N.chain f)) (t e) < t f ↔ N.lt e f := by
    intro N P l u t h1 h2 h3 e f
    constructor
    · intro h
      by_contra hn
      by_cases hef : e = f
      · subst hef; rw [M.arr_self] at h; exact lt_irrefl _ h
      · exact lt_asymm h ((WithTop.coe_lt_coe.2 (h1 f).2).trans
          ((h3 e f hef hn).trans_le (M.arr_mono (h1 e).1.le)))
    · exact fun h => (M.arr_mono (h1 e).2.le).trans_lt ((h2 e f h).trans (WithTop.coe_lt_coe.2 (h1 f).1))
  refine ⟨_, M.pointHistory_memIn (chain := chain) (line := line) (time := t) hgen (by
      rintro (e | e)
      exacts [h4 e _ (ht (.inl e)).1.le (ht (.inl e)).2.le, h4' e _ (ht (.inr e)).1.le (ht (.inr e)).2.le]),
    ⟨.inl, fun e f => Sum.inl_injective.eq_iff, ?_⟩, ⟨.inr, fun e f => Sum.inr_injective.eq_iff, ?_⟩,
    fun e f => Sum.inl_ne_inr⟩
  · exact key O l u (fun e => t (.inl e)) (fun e => ht (.inl e)) h2 h3
  · exact key O' l' u' (fun e => t (.inr e)) (fun e => ht (.inr e)) h2' h3'

theorem lawDuplication_in (hI : M.OpenIn I) : LawDuplication (M.HistIn I) := by
  constructor
  · rintro H ⟨O, hO⟩ e
    obtain ⟨l, u, h1, h2, h3, h4⟩ := O.exists_window_in hI hO
    obtain ⟨s, hs1, hs2, hs⟩ := M.exists_generic_point (h1 e).2 _ O.time
    obtain ⟨L, hL, g, x, hx, hc, hlt⟩ := O.exists_extend hO e (h4 e s ((h1 e).1.trans hs1).le hs2.le) hs
    refine ⟨L, hL, g, x, hx, hc, fun f => ⟨(hlt f).1.trans ⟨fun h => ?_, fun h => ?_⟩,
      (hlt f).2.trans ⟨fun h => ?_, ?_⟩⟩⟩
    · exact (O.arr_lt_iff e f).1 ((M.arr_mono hs1.le).trans_lt h)
    · exact (M.arr_mono hs2.le).trans_lt ((h2 e f h).trans (WithTop.coe_lt_coe.2 (h1 f).1))
    · by_contra hn
      obtain ⟨hn, hne⟩ := not_or.1 hn
      exact lt_asymm h ((WithTop.coe_lt_coe.2 hs2).trans
        ((h3 f e hne hn).trans_le (M.arr_mono (h1 f).1.le)))
    · rintro (h | rfl)
      · exact ((O.arr_lt_iff f e).2 h).trans (WithTop.coe_lt_coe.2 hs1)
      · rw [M.arr_self]; exact WithTop.coe_lt_coe.2 hs1
  · rintro H ⟨O, hO⟩ c
    obtain ⟨l, u, h1, h2, h3, h4⟩ := O.exists_window_in hI hO
    choose s hs1 hs2 using fun e => exists_between (h1 e).2
    -- the relations of the copies
    have k1 : ∀ e f, M.arr _ (O.line (H.chain f)) (s e) < O.time f ↔ H.lt e f := fun e f =>
      ⟨fun h => (O.arr_lt_iff e f).1 ((M.arr_mono (hs1 e).le).trans_lt h),
        fun h => (M.arr_mono (hs2 e).le).trans_lt ((h2 e f h).trans (WithTop.coe_lt_coe.2 (h1 f).1))⟩
    have k2 : ∀ f e, f ≠ e → ¬ H.lt f e → s e < M.arr _ (O.line (H.chain e)) (O.time f) := fun f e hne hn =>
      (WithTop.coe_lt_coe.2 (hs2 e)).trans ((h3 f e hne hn).trans_le (M.arr_mono (h1 f).1.le))
    have k3 : ∀ f e, M.arr _ (O.line (H.chain e)) (O.time f) < s e ↔ H.lt f e ∨ f = e := by
      intro f e
      constructor
      · intro h
        by_contra hn
        exact lt_asymm h (k2 f e (not_or.1 hn).2 (not_or.1 hn).1)
      · rintro (h | rfl)
        · exact ((O.arr_lt_iff f e).2 h).trans (WithTop.coe_lt_coe.2 (hs1 e))
        · rw [M.arr_self]; exact WithTop.coe_lt_coe.2 (hs1 f)
    have k4 : ∀ e f, M.arr _ (O.line (H.chain f)) (s e) < s f ↔ H.lt e f := by
      intro e f
      constructor
      · intro h
        by_contra hn
        by_cases hef : e = f
        · subst hef; rw [M.arr_self] at h; exact lt_irrefl _ h
        · exact lt_asymm h ((k2 e f hef hn).trans_le (M.arr_mono (hs1 e).le))
      · exact fun h => ((k1 e f).2 h).trans (WithTop.coe_lt_coe.2 (hs1 f))
    have k5 : ∀ e f, e ≠ f → M.arr _ (O.line (H.chain f)) (s e) ≠ s f := by
      intro e f hef
      by_cases h : H.lt e f
      · exact ((k4 e f).2 h).ne
      · exact ((k2 e f hef h).trans_le (M.arr_mono (hs1 e).le)).ne'
    let κ := {e // H.chain e = H.chain c}
    let chain : H.Event ⊕ κ → H.Chain ⊕ Unit := Sum.map H.chain fun _ => ()
    let line : H.Chain ⊕ Unit → M.Line := Sum.elim O.line fun _ => O.line (H.chain c)
    have hl : ∀ e : κ, O.line (H.chain c) = O.line (H.chain e) := fun e => congrArg O.line e.2.symm
    let time : ∀ x, M.clock (line (chain x)) := fun x => match x with
      | .inl e => O.time e
      | .inr e => ⟨s e, show (s e : ℝ) ∈ M.clock (O.line (H.chain c)) by
          rw [hl e]; exact (s e).2⟩
    have cast1 : ∀ (p p' q : M.Line) (t : M.clock p') (h : p = p'),
        M.arr p q ⟨t, h ▸ t.2⟩ = M.arr p' q t := by rintro p _ q t rfl; rfl
    have cast2 : ∀ (p q q' : M.Line) (t : M.clock q') (a : M.clock p) (h : q = q'),
        (M.arr p q a < (⟨t, h ▸ t.2⟩ : M.clock q) ↔ M.arr p q' a < t) ∧
          (M.arr p q a = (⟨t, h ▸ t.2⟩ : M.clock q) ↔ M.arr p q' a = t) := by
      rintro p q _ t a rfl; exact ⟨Iff.rfl, Iff.rfl⟩
    have cast3 : ∀ (p p' : M.Line) (t : M.clock p') (h : p = p'), t ∈ I p' →
        (⟨t, h ▸ t.2⟩ : M.clock p) ∈ I p := by rintro p _ t rfl h; exact h
    have r1 : ∀ e : κ, ∀ q, M.arr (line (chain (.inr e))) q (time (.inr e)) = M.arr _ q (s e) :=
      fun e q => cast1 _ _ q (s e) (hl e)
    have r2 : ∀ (e : κ) p (a : M.clock p), (M.arr p (line (chain (.inr e))) a < time (.inr e) ↔
        M.arr p (O.line (H.chain e)) a < s e) ∧
          (M.arr p (line (chain (.inr e))) a = time (.inr e) ↔ M.arr p (O.line (H.chain e)) a = s e) :=
      fun e p a => cast2 p _ _ (s e) a (hl e)
    have hgen : ∀ x y, x ≠ y → M.arr _ (line (chain y)) (time x) ≠ time y := by
      rintro (e | e) (f | f) h
      · exact O.generic e f fun h' => h (congrArg _ h')
      · refine (r2 f _ _).2.not.2 fun h' => ?_
        by_cases h'' : H.lt e f ∨ e = f
        · exact ((k3 e f).2 h'').ne h'
        · exact (k2 e f (not_or.1 h'').2 (not_or.1 h'').1).ne' h'
      · rw [r1]
        by_cases hef : (e : H.Event) = f
        · intro h'
          have := (k1 e f).not.2 (hef ▸ H.irrefl _)
          have h4 : O.time f < M.arr _ (O.line (H.chain f)) (s e) := by
            have : O.time f < s f := hs1 f
            rw [M.lt_arr_iff (congrArg _ (congrArg _ hef))]
            exact hef ▸ this
          exact h4.ne' h'
        · intro h'
          by_cases h'' : H.lt e f
          · exact ((k1 e f).2 h'').ne h'
          · exact ((O.lt_arr hef h'').trans_le (M.arr_mono (hs1 e).le)).ne' h'
      · rw [r1]
        exact (r2 f _ _).2.not.2 (k5 e f fun h' => h (congrArg _ (Subtype.ext h')))
    refine ⟨_, M.pointHistory_memIn (chain := chain) (line := line) (time := time) hgen (by
        rintro (e | e)
        exacts [hO e, cast3 _ _ (s e) (hl e) (h4 e _ ((h1 e).1.trans (hs1 e)).le (hs2 e).le)]),
      ⟨.inl, fun e f => Sum.inl_injective.eq_iff, O.arr_lt_iff⟩, .inr, ?_, fun _ _ => rfl,
      fun _ _ => Sum.inr_ne_inl, fun e e' => ?_, fun e f => ⟨?_, ?_⟩⟩
    · rintro (e | e)
      exacts [.inl ⟨e, rfl⟩, .inr ⟨e, rfl⟩]
    · change M.arr _ (line (chain (.inr e'))) (time (.inr e)) < time (.inr e') ↔ _
      rw [r1]; exact (r2 e' _ _).1.trans (k4 e e')
    · change M.arr _ (O.line (H.chain f)) (time (.inr e)) < O.time f ↔ _
      rw [r1]; exact k1 e f
    · exact (r2 e _ _).1.trans (k3 f e)

theorem lawInterpolation_in (hord : ∀ p, (I p).OrdConnected)
    (hsig : ∀ p q s, M.arr p q s ≠ ⊤ → p ≠ q → I q = univ) : LawInterpolation (M.HistIn I) := by
  constructor
  · rintro H ⟨O, hO⟩ e e' f hc hlt hcf hef
    have h1 := (O.arr_lt_iff e f).2 hef
    -- a moment of the line of `f` between the two arrivals
    have h2 : M.arr _ (O.line (H.chain f)) (O.time e) < M.arr _ (O.line (H.chain f)) (O.time e') := by
      have h3 : ∀ (p p' : M.Line) (s : M.clock p) (t : M.clock p'), p = p' → (s : ℝ) < t →
          M.arr p (O.line (H.chain f)) s ≠ ⊤ →
          M.arr p (O.line (H.chain f)) s < M.arr p' (O.line (H.chain f)) t := by
        rintro p _ s t rfl h h'; exact M.arr_lt h h'
      exact h3 _ _ _ _ (congrArg O.line hc) (O.time_lt e e' hc hlt) h1.ne_top
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h1.ne_top
    rw [← ha] at h2
    obtain ⟨b, hab, hb⟩ : ∃ b, a < b ∧ (b : WithTop _) ≤ M.arr _ (O.line (H.chain f)) (O.time e') := by
      by_cases h : M.arr _ (O.line (H.chain f)) (O.time e') = ⊤
      · obtain ⟨b, hb⟩ := exists_gt a
        exact ⟨b, hb, h ▸ le_top⟩
      · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 h
        exact ⟨b, WithTop.coe_lt_coe.1 (hb ▸ h2), hb.le⟩
    obtain ⟨s, hs1, hs2, hs⟩ := M.exists_generic_point hab _ O.time
    have hsI : s ∈ I (O.line (H.chain f)) := by
      by_cases hl : O.line (H.chain e) = O.line (H.chain f)
      · -- on one line, the new moment is between the times of `e` and `e'`
        have h4 : ∀ (p p' q : M.Line) (a₀ : M.clock p) (a₁ : M.clock p') (a b s : M.clock q), p = q → p' = q →
            a₀ ∈ I p → a₁ ∈ I p' → M.arr p q a₀ = a → b ≤ M.arr p' q a₁ → a < s → s < b → s ∈ I q := by
          rintro p _ _ a₀ a₁ a b s rfl rfl h0 h1' h h' hs1 hs2
          rw [M.arr_self] at h h'
          exact (hord _).out h0 h1'
            ⟨((WithTop.coe_injective h).trans_lt hs1).le, hs2.le.trans (WithTop.coe_le_coe.1 h')⟩
        exact h4 _ _ _ _ _ a b s hl ((congrArg O.line hc).symm.trans hl) (hO e) (hO e') ha.symm hb hs1 hs2
      · rw [hsig _ _ _ (ha ▸ WithTop.coe_ne_top) hl]; trivial
    obtain ⟨L, hL, g, x, hx, hcx, hx'⟩ := O.exists_extend hO f hsI hs
    exact ⟨L, hL, g, x, hx, hcx, (hx' e).2.2 (ha ▸ WithTop.coe_lt_coe.2 hs1),
      (hx' e').2.not.2 ((WithTop.coe_lt_coe.2 hs2).trans_le hb).not_gt⟩
  · rintro H ⟨O, hO⟩ e e' f f' hc hlt hcf hef hff hlt' hn
    have h1 := (O.arr_lt_iff e f).2 hef
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h1.ne_top
    -- two moments between `f` and `f'` are arrivals
    have ht := O.time_lt f f' hff hlt'
    obtain ⟨b, hb1, hb2⟩ := exists_between ht
    obtain ⟨b', hb1', hb2'⟩ := exists_between hb2
    have hmem : ∀ x : ℝ, (O.time f : ℝ) < x → x < O.time f' → x ∈ M.clock (O.line (H.chain f)) := fun x h h' =>
      (M.clock_ordConnected _).out (O.time f).2 (by rw [hff]; exact (O.time f').2) ⟨h.le, h'.le⟩
    have hran : ∀ (x : M.clock (O.line (H.chain f))), O.time f < x →
        ∃ s : M.clock (O.line (H.chain e)), M.arr _ (O.line (H.chain f)) s = x := fun x h =>
      (M.arr_isArrival _ _).isUpperSet_ran
        ((WithTop.coe_lt_coe.1 (ha ▸ h1)).trans h).le ⟨O.time e, ha.symm⟩
    obtain ⟨s, hs⟩ := hran ⟨b, hmem b hb1 hb2⟩ hb1
    obtain ⟨s', hs'⟩ := hran ⟨b', hmem b' (hb1.trans hb1') hb2'⟩ (hb1.trans hb1')
    have hss : s < s' := lt_of_not_ge fun h => by
      have := M.arr_mono (q := O.line (H.chain f)) h
      rw [hs, hs'] at this
      exact absurd (WithTop.coe_le_coe.1 this) (not_le.2 hb1')
    obtain ⟨r, hr1, hr2, hr⟩ := M.exists_generic_point hss _ O.time
    -- the new moment is between the times of `e` and `e'`
    have hr3 : O.time e ≤ r := by
      refine (lt_of_not_ge fun h => ?_ : O.time e < s).le.trans hr1.le
      have := M.arr_mono (q := O.line (H.chain f)) h
      rw [hs] at this
      exact absurd ((WithTop.coe_lt_coe.2 (show O.time f < ⟨b, hmem b hb1 hb2⟩ from hb1)).trans_le this) h1.not_gt
    have hr4 : (r : ℝ) ≤ O.time e' := by
      have h4 := O.lt_arr (e := e') (f := f') (by rintro rfl; exact hcf (hff.trans hc.symm)) hn
      have h5 : ∀ (p p' q q' : M.Line) (x : M.clock p) (y : M.clock p') (z : M.clock q) (z' : M.clock q'),
          p = p' → q = q' → (z : ℝ) < z' → M.arr p q x = z → z' < M.arr p' q' y → (x : ℝ) ≤ y := by
        rintro p _ q _ x y z z' rfl rfl hz h h'
        refine le_of_not_gt fun hxy => ?_
        have h6 : M.arr p q y ≤ M.arr p q x := M.arr_mono (show y ≤ x from hxy.le)
        exact absurd (h'.trans_le (h6.trans_eq h)) (WithTop.coe_lt_coe.2 (show z < z' from hz)).not_gt
      exact (show (r : ℝ) ≤ s' from hr2.le).trans
        (h5 _ _ _ _ s' _ _ _ (congrArg O.line hc) (congrArg O.line hff) hb2' hs' h4)
    have hrI : r ∈ I (O.line (H.chain e)) := by
      have h4 : ∀ (p p' : M.Line) (x r : M.clock p) (y : M.clock p'), p = p' → x ∈ I p → y ∈ I p' → x ≤ r →
          (r : ℝ) ≤ y → r ∈ I p := by
        rintro p _ x r y rfl hx hy h h'; exact (hord p).out hx hy ⟨h, h'⟩
      exact h4 _ _ _ _ _ (congrArg O.line hc) (hO e) (hO e') hr3 hr4
    obtain ⟨L, hL, g, x, hx, hcx, hx'⟩ := O.exists_extend hO e hrI hr
    refine ⟨L, hL, g, x, hx, hcx, (hx' f).1.not.2 ?_, (hx' f').1.2 ?_⟩
    · exact ((WithTop.coe_lt_coe.2 (show O.time f < ⟨b, hmem b hb1 hb2⟩ from hb1)).trans_le
        (hs ▸ M.arr_mono hr1.le)).not_gt
    · have key : ∀ (q q' : M.Line) (y : M.clock q) (z : M.clock q'), q = q' → (y : ℝ) < z →
          M.arr _ q r ≤ y → M.arr _ q' r < z := by
        rintro q _ y z rfl h h'; exact h'.trans_lt (WithTop.coe_lt_coe.2 h)
      exact key _ _ ⟨b', hmem b' (hb1.trans hb1') hb2'⟩ _ (congrArg O.line hff) hb2'
        (hs' ▸ M.arr_mono hr2.le)

theorem lawOrder : LawOrder M.Hist := M.histIn_univ ▸ M.lawOrder_in

theorem lawRestriction : LawRestriction M.Hist := M.histIn_univ ▸ M.lawRestriction_in

theorem lawJointEmbedding : LawJointEmbedding M.Hist := M.histIn_univ ▸ M.lawJointEmbedding_in M.openIn_univ

theorem lawDuplication : LawDuplication M.Hist := M.histIn_univ ▸ M.lawDuplication_in M.openIn_univ

theorem lawInterpolation : LawInterpolation M.Hist :=
  M.histIn_univ ▸ M.lawInterpolation_in (fun _ => ordConnected_univ) fun _ _ _ _ _ => rfl

theorem lawUnboundedness : LawUnboundedness M.Hist := by
  rintro H ⟨O⟩ f c hc
  obtain ⟨s, hs⟩ := M.exists_lt_arr (O.line (H.chain c)) (O.time f)
  obtain ⟨u, hu⟩ := exists_gt s
  obtain ⟨r, hr1, hr2, hr⟩ := M.exists_generic_point hu _ O.time
  obtain ⟨L, ⟨O', _⟩, g, x, hx, hcx, hx'⟩ :=
    O.exists_extend (I := fun _ => univ) (fun _ => trivial) c trivial hr
  exact ⟨L, ⟨O'⟩, g, x, hx, hcx, (hx' f).1.not.2 (hs.trans_le (M.arr_mono hr1.le)).not_gt⟩

end World

end PhysicalMemory
