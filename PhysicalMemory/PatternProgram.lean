module

public import PhysicalMemory.Program
public import PhysicalMemory.Pattern
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Ring

/-!
# The program of a pattern

Theorem 3.2 of the memory paper: the intended outcome of the program of a pattern is possible in a world
if and only if the pattern occurs in it.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-- A strictly increasing map on a finite part of a linear order extends to further points. -/
theorem exists_strictMonoOn_extend {A C : Type*} [LinearOrder A] [LinearOrder C] [DenselyOrdered C]
    [NoMinOrder C] [NoMaxOrder C] [Nonempty C] (S : Finset A) (f : A → C)
    (hf : StrictMonoOn f S) (T : Finset A) :
    ∃ g : A → C, StrictMonoOn g (S ∪ T) ∧ EqOn g f S := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨f, by simpa using hf, fun _ _ => rfl⟩
  | insert a T _ ih =>
    obtain ⟨g, hg, hgf⟩ := ih
    by_cases ha : a ∈ S ∪ T
    · refine ⟨g, hg.mono ?_, hgf⟩
      rintro x (hx | hx)
      · exact .inl hx
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · simpa using ha
        · exact .inr hx
    · obtain ⟨m, h1, h2⟩ := Order.exists_between_finsets
        (((S ∪ T).filter (· < a)).image g) (((S ∪ T).filter (a < ·)).image g) (by
          simp only [Finset.mem_image, Finset.mem_filter]
          rintro _ ⟨x, ⟨hx, hxa⟩, rfl⟩ _ ⟨y, ⟨hy, hay⟩, rfl⟩
          exact hg (by simpa using hx) (by simpa using hy) (hxa.trans hay))
      have hlo : ∀ x ∈ S ∪ T, x < a → g x < m := fun x hx hxa =>
        h1 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hxa⟩))
      have hhi : ∀ x ∈ S ∪ T, a < x → m < g x := fun x hx hxa =>
        h2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hxa⟩))
      have hne : ∀ x ∈ S ∪ T, x ≠ a := fun x hx h => ha (h ▸ hx)
      have key : ∀ x ∈ (S : Set A) ∪ ↑(insert a T), x = a ∨ x ∈ S ∪ T := by
        rintro x (hx | hx)
        · exact .inr (Finset.mem_union_left _ hx)
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact .inl rfl
          · exact .inr (Finset.mem_union_right _ hx)
      refine ⟨Function.update g a m, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases key x hx with rfl | hx' <;> rcases key y hy with rfl | hy'
        · exact absurd hxy (lt_irrefl _)
        · simpa [Function.update_of_ne (hne y hy')] using hhi y hy' hxy
        · simpa [Function.update_of_ne (hne x hx')] using hlo x hx' hxy
        · simpa [Function.update_of_ne (hne x hx'), Function.update_of_ne (hne y hy')] using
            hg (by simpa using hx') (by simpa using hy') hxy
      · intro x hx
        rw [Function.update_of_ne (hne x (Finset.mem_union_left _ hx))]
        exact hgf hx

/-- A countable order embeds between any two points of a dense one. -/
theorem exists_strictMono_between {A C : Type*} [LinearOrder A] [Countable A] [LinearOrder C]
    [DenselyOrdered C] {l u : C} (h : l < u) :
    ∃ g : A → C, StrictMono g ∧ ∀ n, l < g n ∧ g n < u := by
  have : Nontrivial (Ioo l u) := by
    obtain ⟨a, h1, h2⟩ := exists_between h
    obtain ⟨b, h3, h4⟩ := exists_between h2
    exact ⟨⟨a, h1, h2⟩, ⟨b, h1.trans h3, h4⟩, fun h => h3.ne (congrArg Subtype.val h)⟩
  obtain ⟨g⟩ := Order.embedding_from_countable_to_dense A (Ioo l u)
  exact ⟨fun x => g x, fun x y h => g.strictMono h, fun x => (g x).2⟩

namespace Pattern

variable (Q : Pattern)

/-- The registers `m e f` for pairs that reach, and `n e f` for pairs that miss. -/
inductive PReg
  | m (e f : Q.Event) (h : Q.Reaches e f)
  | n (e f : Q.Event) (h : Q.Misses e f)

instance : Finite Q.PReg :=
  Finite.of_surjective (α := {x : Q.Event × Q.Event // Q.Reaches x.1 x.2} ⊕
      {x : Q.Event × Q.Event // Q.Misses x.1 x.2})
    (Sum.elim (fun x => .m _ _ x.2) fun x => .n _ _ x.2) (by
      rintro (⟨e, f, h⟩ | ⟨e, f, h⟩)
      exacts [⟨.inl ⟨(e, f), h⟩, rfl⟩, ⟨.inr ⟨(e, f), h⟩, rfl⟩])

/-- The operations. For each event `e`, the thread of its chain first performs `got` and `seen`, which
should return `1`, and then `send` and `unseen`, where `unseen` should return `0`. -/
inductive POp
  /-- The helper writes `n e f`. -/
  | help (e f : Q.Event) (h : Q.Misses e f)
  /-- At `e`: read `m d e`. -/
  | got (e d : Q.Event) (h : Q.Reaches d e)
  /-- At `e`: read `n e f`. -/
  | seen (e f : Q.Event) (h : Q.Misses e f)
  /-- At `e`: write `m e f`. -/
  | send (e f : Q.Event) (h : Q.Reaches e f)
  /-- At `e`: read `n d e`. -/
  | unseen (e d : Q.Event) (h : Q.Misses d e)

namespace POp

variable {Q}

/-- The event at which an operation is performed. -/
def event : Q.POp → Q.Event
  | help e _ _ | got e _ _ | seen e _ _ | send e _ _ | unseen e _ _ => e

/-- The position among the operations at one event. The event itself has the position `(3, e)`. -/
def pos : Q.POp → Fin 6 ×ₗ Q.Event
  | help _ f _ => toLex (0, f)
  | got _ d _ => toLex (1, d)
  | seen _ f _ => toLex (2, f)
  | send _ f _ => toLex (4, f)
  | unseen _ d _ => toLex (5, d)

def key (o : Q.POp) : Q.Event ×ₗ Fin 6 ×ₗ Q.Event := toLex (o.event, o.pos)

theorem key_injective : Function.Injective (key (Q := Q)) := by
  intro o o' h
  have h' : (o.event, o.pos) = (o'.event, o'.pos) := toLex.injective h
  cases o <;> cases o' <;> simp_all [event, pos]

instance : Finite Q.POp :=
  Finite.of_injective (fun o => (o.event, ofLex o.pos)) fun _ _ h => key_injective (by
    simpa [key, Prod.ext_iff] using h)

noncomputable instance : LinearOrder Q.POp := LinearOrder.lift' key key_injective

theorem lt_iff {o o' : Q.POp} : o < o' ↔ o.key < o'.key := Iff.rfl

end POp

/-- The program of a pattern. -/
noncomputable def program : Program where
  Thread := Q.Chain ⊕ Q.Event × Q.Event
  Reg := Q.PReg
  Op := Q.POp
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := inferInstance
  thread
    | .help e f _ => .inr (e, f)
    | .got e _ _ | .seen e _ _ | .send e _ _ | .unseen e _ _ => .inl (Q.chain e)
  act
    | .help e f h => .write (.n e f h) 1
    | .got e d h => .read (.m d e h)
    | .seen e f h => .read (.n e f h)
    | .send e f h => .write (.m e f h) 1
    | .unseen e d h => .read (.n d e h)

/-- The intended outcome. -/
def intended : Q.program.Op → ℕ
  | .got .. | .seen .. => 1
  | _ => 0

variable {Q}

theorem isWrite_m {w : Q.program.Op} {e f : Q.Event} {hr : Q.Reaches e f}
    (h : Q.program.IsWrite w (.m e f hr)) : w = POp.send e f hr := by
  obtain ⟨v, h⟩ := h
  cases w with
  | send _ _ h' => cases h; rfl
  | _ => cases h

theorem isWrite_n {w : Q.program.Op} {e f : Q.Event} {hm : Q.Misses e f}
    (h : Q.program.IsWrite w (.n e f hm)) : w = POp.help e f hm := by
  obtain ⟨v, h⟩ := h
  cases w with
  | help _ _ h' => cases h; rfl
  | _ => cases h

/-! ### The outcome forces the pattern -/

variable {M : World}

theorem known_send {E : Execution Q.program M} (hE : E.Produces Q.intended) {d e : Q.Event}
    (h : Q.Reaches d e) : E.Known (.m d e h) (POp.send d e h) (POp.got e d h) := by
  rcases hE (POp.got e d h) (.m d e h) rfl with ⟨w, hw, hb, -⟩ | ⟨-, ⟨w, hw, hk, -⟩ | ⟨h0, -⟩⟩
  · obtain rfl := isWrite_m ⟨_, hw⟩
    exact absurd (Sum.inl_injective hb.1) (Q.reaches_ne _ _ h)
  · obtain rfl := isWrite_m ⟨_, hw⟩
    exact hk
  · exact absurd h0 one_ne_zero

theorem known_help {E : Execution Q.program M} (hE : E.Produces Q.intended) {e f : Q.Event}
    (h : Q.Misses e f) : E.Known (.n e f h) (POp.help e f h) (POp.seen e f h) := by
  rcases hE (POp.seen e f h) (.n e f h) rfl with ⟨w, hw, hb, -⟩ | ⟨-, ⟨w, hw, hk, -⟩ | ⟨h0, -⟩⟩
  · obtain rfl := isWrite_n ⟨_, hw⟩
    exact absurd hb.1 Sum.inr_ne_inl
  · obtain rfl := isWrite_n ⟨_, hw⟩
    exact hk
  · exact absurd h0 one_ne_zero

theorem not_known_help {E : Execution Q.program M} (hE : E.Produces Q.intended) {e f : Q.Event}
    (h : Q.Misses e f) : ¬ E.Known (.n e f h) (POp.help e f h) (POp.unseen f e h) := by
  rcases hE (POp.unseen f e h) (.n e f h) rfl with ⟨w, hw, -⟩ | ⟨-, ⟨w, hw, -⟩ | ⟨-, hn⟩⟩
  · obtain rfl := isWrite_n ⟨_, hw⟩
    injection hw with _ h1
    exact absurd h1 one_ne_zero
  · obtain rfl := isWrite_n ⟨_, hw⟩
    injection hw with _ h1
    exact absurd h1 one_ne_zero
  · exact hn _ ⟨1, rfl⟩

/-- Times for the events of a chain, between the operations before and after each of them. -/
theorem exists_eventTime (E : Execution Q.program M) (k : Q.Chain) :
    ∃ τ : Q.Event ×ₗ Fin 6 ×ₗ Q.Event → M.clock (E.line (.inl k)),
      (∀ o, Q.program.thread o = .inl k → (τ (POp.key o) : ℝ) = E.time o) ∧
      StrictMonoOn τ ({x | ∃ o, Q.program.thread o = .inl k ∧ POp.key o = x} ∪
        {x | ∃ e, x = toLex (e, toLex (3, e))}) := by
  classical
  have hf : ∀ x, ∃ t : M.clock (E.line (.inl k)),
      ∀ o, Q.program.thread o = .inl k → POp.key o = x → (t : ℝ) = E.time o := by
    intro x
    by_cases h : ∃ o, Q.program.thread o = .inl k ∧ POp.key o = x
    · obtain ⟨o, ho, rfl⟩ := h
      exact ⟨⟨E.time o, ho ▸ (E.time o).2⟩, fun o' _ h => by rw [POp.key_injective h]⟩
    · exact ⟨Classical.arbitrary _, fun o ho hx => absurd ⟨o, ho, hx⟩ h⟩
  choose f hf using hf
  have : Finite (Q.Event ×ₗ Fin 6 ×ₗ Q.Event) :=
    inferInstanceAs (Finite (Q.Event × Fin 6 × Q.Event))
  let S : Set (Q.Event ×ₗ Fin 6 ×ₗ Q.Event) := {x | ∃ o, Q.program.thread o = .inl k ∧ POp.key o = x}
  let T : Set (Q.Event ×ₗ Fin 6 ×ₗ Q.Event) := {x | ∃ e, x = toLex (e, toLex (3, e))}
  obtain ⟨g, hg, hgf⟩ := exists_strictMonoOn_extend S.toFinite.toFinset f (by
    simp only [Finite.coe_toFinset]
    rintro _ ⟨o, ho, rfl⟩ _ ⟨o', ho', rfl⟩ hlt
    have := E.time_lt o o' ⟨ho.trans ho'.symm, hlt⟩
    rw [← hf _ o ho rfl, ← hf _ o' ho' rfl] at this
    exact this) T.toFinite.toFinset
  simp only [Finite.coe_toFinset] at hg hgf
  exact ⟨g, fun o ho => by rw [hgf ⟨o, ho, rfl⟩]; exact hf _ o ho rfl, hg⟩

theorem occurs_of_possible (h : Possible M Q.program Q.intended) : Occurs Q M := by
  obtain ⟨E, hE⟩ := h
  choose τ hτ hmono using fun k => exists_eventTime E k
  let mid (e : Q.Event) : Q.Event ×ₗ Fin 6 ×ₗ Q.Event := toLex (e, toLex (3, e))
  have before : ∀ (o : Q.program.Op) (e : Q.Event), Q.program.thread o = .inl (Q.chain e) →
      POp.key o < mid e → (E.time o : ℝ) < τ (Q.chain e) (mid e) := fun o e ho hlt => by
    rw [← hτ _ o ho]; exact hmono _ (.inl ⟨o, ho, rfl⟩) (.inr ⟨e, rfl⟩) hlt
  have after : ∀ (o : Q.program.Op) (e : Q.Event), Q.program.thread o = .inl (Q.chain e) →
      mid e < POp.key o → (τ (Q.chain e) (mid e) : ℝ) < E.time o := fun o e ho hlt => by
    rw [← hτ _ o ho]; exact hmono _ (.inr ⟨e, rfl⟩) (.inl ⟨o, ho, rfl⟩) hlt
  have lex : ∀ (e : Q.Event) (x y : Fin 6 ×ₗ Q.Event), x < y →
      (toLex (e, x) : Q.Event ×ₗ Fin 6 ×ₗ Q.Event) < toLex (e, y) := fun e x y h =>
    Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, h⟩)
  have lex' : ∀ (a b : Fin 6) (x y : Q.Event), a < b →
      (toLex (a, x) : Fin 6 ×ₗ Q.Event) < toLex (b, y) := fun a b x y h =>
    Prod.Lex.toLex_lt_toLex.2 (.inl h)
  refine ⟨⟨fun k => E.line (.inl k), fun e => τ (Q.chain e) (mid e), ?_, ?_, ?_⟩⟩
  · intro e f hef hlt
    have : ∀ k, Q.chain e = k → (τ (Q.chain e) (mid e) : ℝ) < τ k (mid f) := by
      rintro _ rfl
      exact hmono _ (.inr ⟨e, rfl⟩) (.inr ⟨f, rfl⟩) (Prod.Lex.toLex_lt_toLex.2 (.inl hlt))
    exact this _ hef
  · intro e f h
    obtain ⟨ℓ, hℓ, hle⟩ := known_send hE h
    have h1 : τ (Q.chain e) (mid e) < E.time (POp.send e f h) :=
      after (POp.send e f h) e rfl (lex _ _ _ (lex' _ _ _ _ (by decide)))
    have h2 : E.time (POp.got f e h) < τ (Q.chain f) (mid f) :=
      before (POp.got f e h) f rfl (lex _ _ _ (lex' _ _ _ _ (by decide)))
    have h3 := M.arr_mono (q := E.line (.inl (Q.chain f))) h1.le
    have h4 := M.arr_le_of_arr_le (le_of_eq hℓ) (E.line (.inl (Q.chain f)))
    exact lt_of_le_of_lt (h3.trans (h4.trans hle)) (WithTop.coe_lt_coe.2 h2)
  · intro e f h
    obtain ⟨ℓ, hℓ, hle⟩ := known_help hE h
    have hn := not_known_help hE h
    have h1 : E.time (POp.seen e f h) < τ (Q.chain e) (mid e) :=
      before (POp.seen e f h) e rfl (lex _ _ _ (lex' _ _ _ _ (by decide)))
    have h2 : τ (Q.chain f) (mid f) < E.time (POp.unseen f e h) :=
      after (POp.unseen f e h) f rfl (lex _ _ _ (lex' _ _ _ _ (by decide)))
    refine lt_of_not_ge fun hge => hn ⟨ℓ, hℓ, ?_⟩
    calc M.arr _ (E.line (.inl (Q.chain f))) ℓ
        ≤ M.arr _ _ (E.time (POp.seen e f h)) := M.arr_le_of_arr_le hle _
      _ ≤ M.arr _ _ (τ (Q.chain e) (mid e)) := M.arr_mono h1.le
      _ ≤ τ (Q.chain f) (mid f) := hge
      _ ≤ _ := WithTop.coe_le_coe.2 h2.le

/-! ### An occurrence of the pattern produces the outcome -/

/-- Around the events there are intervals so small that every condition of the pattern holds for all times
in them. -/
theorem exists_window (O : Occurrence Q M) :
    ∃ l u : ∀ e, M.clock (O.line (Q.chain e)), (∀ e, l e < O.time e ∧ O.time e < u e) ∧
      (∀ e f, Q.chain e = Q.chain f → e < f → (u e : ℝ) ≤ l f) ∧
      (∀ e f, Q.Reaches e f → M.arr _ (O.line (Q.chain f)) (u e) < l f) ∧
      (∀ e f, Q.Misses e f → u f < M.arr _ (O.line (Q.chain f)) (l e)) := by
  classical
  have := Fintype.ofFinite Q.Event
  have hR : ∀ e f, ∃ u > O.time e, ∃ l < O.time f,
      Q.Reaches e f → M.arr _ (O.line (Q.chain f)) u < l := by
    intro e f
    by_cases h : Q.Reaches e f
    · obtain ⟨u, hu, l, hl, H⟩ := M.exists_arr_lt_window (O.reaches e f h)
      exact ⟨u, hu, l, hl, fun _ => H⟩
    · obtain ⟨u, hu⟩ := exists_gt (O.time e)
      obtain ⟨l, hl⟩ := exists_lt (O.time f)
      exact ⟨u, hu, l, hl, fun h' => absurd h' h⟩
  have hM : ∀ e f, ∃ l < O.time e, ∃ u > O.time f,
      Q.Misses e f → u < M.arr _ (O.line (Q.chain f)) l := by
    intro e f
    by_cases h : Q.Misses e f
    · obtain ⟨l, hl, u, hu, H⟩ := M.exists_lt_arr_window (O.misses e f h)
      exact ⟨l, hl, u, hu, fun _ => H⟩
    · obtain ⟨u, hu⟩ := exists_gt (O.time f)
      obtain ⟨l, hl⟩ := exists_lt (O.time e)
      exact ⟨l, hl, u, hu, fun h' => absurd h' h⟩
  have hC : ∀ e f, ∃ u > O.time e, ∃ l < O.time f,
      Q.chain e = Q.chain f → e < f → (u : ℝ) ≤ l := by
    intro e f
    by_cases h : Q.chain e = Q.chain f ∧ e < f
    · have hlt := O.time_lt e f h.1 h.2
      obtain ⟨m, h1, h2⟩ := exists_between hlt
      have hm : m ∈ M.clock (O.line (Q.chain e)) :=
        (M.clock_ordConnected _).out (O.time e).2 (by rw [h.1]; exact (O.time f).2) ⟨h1.le, h2.le⟩
      exact ⟨⟨m, hm⟩, h1, ⟨m, by rw [← h.1]; exact hm⟩, h2, fun _ _ => le_rfl⟩
    · obtain ⟨u, hu⟩ := exists_gt (O.time e)
      obtain ⟨l, hl⟩ := exists_lt (O.time f)
      exact ⟨u, hu, l, hl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose uR huR lR hlR HR using hR
  choose lM hlM uM huM HM using hM
  choose uC huC lC hlC HC using hC
  have hu : ∀ e, ∃ u, O.time e < u ∧ ∀ f, u < uR e f ∧ u < uM f e ∧ u < uC e f := by
    intro e
    obtain ⟨m, h1, h2⟩ := Order.exists_between_finsets {O.time e}
      (Finset.univ.image (uR e) ∪ Finset.univ.image (uM · e) ∪ Finset.univ.image (uC e)) (by
        simp only [Finset.mem_singleton, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and]
        rintro _ rfl _ ((⟨f, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩)
        exacts [huR e f, huM f e, huC e f])
    exact ⟨m, h1 _ (by simp), fun f => ⟨h2 _ (by simp), h2 _ (by simp), h2 _ (by simp)⟩⟩
  have hl : ∀ e, ∃ l, l < O.time e ∧ ∀ f, lR f e < l ∧ lM e f < l ∧ lC f e < l := by
    intro e
    obtain ⟨m, h1, h2⟩ := Order.exists_between_finsets
      (Finset.univ.image (lR · e) ∪ Finset.univ.image (lM e) ∪ Finset.univ.image (lC · e))
      {O.time e} (by
        simp only [Finset.mem_singleton, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and]
        rintro _ ((⟨f, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) _ rfl
        exacts [hlR f e, hlM e f, hlC f e])
    exact ⟨m, h2 _ (by simp), fun f => ⟨h1 _ (by simp), h1 _ (by simp), h1 _ (by simp)⟩⟩
  choose u hu hu' using hu
  choose l hl hl' using hl
  refine ⟨l, u, fun e => ⟨hl e, hu e⟩, fun e f h1 h2 => ?_, fun e f h => ?_, fun e f h => ?_⟩
  · exact (show (u e : ℝ) ≤ uC e f from (hu' e f).2.2.le).trans
      ((HC e f h1 h2).trans (show (lC e f : ℝ) ≤ l f from (hl' f e).2.2.le))
  · exact (M.arr_mono (hu' e f).1.le).trans_lt
      ((HR e f h).trans (WithTop.coe_lt_coe.2 (hl' f e).1))
  · exact (WithTop.coe_lt_coe.2 (hu' f e).2.1).trans
      ((HM e f h).trans_le (M.arr_mono (hl' e f).2.1.le))

theorem possible_of_occurs (h : Occurs Q M) : Possible M Q.program Q.intended := by
  obtain ⟨O⟩ := h
  obtain ⟨l, u, hlu, hchain, hreach, hmiss⟩ := exists_window O
  have hg : ∀ e, ∃ g : Fin 6 ×ₗ Q.Event → M.clock (O.line (Q.chain e)),
      StrictMono g ∧ ∀ x, l e < g x ∧ g x < u e := by
    intro e
    have : Countable (Fin 6 ×ₗ Q.Event) := inferInstanceAs (Countable (Fin 6 × Q.Event))
    exact exists_strictMono_between ((hlu e).1.trans (hlu e).2)
  choose g hmono hg using hg
  have lex' : ∀ (a b : Fin 6) (x y : Q.Event), a < b →
      (toLex (a, x) : Fin 6 ×ₗ Q.Event) < toLex (b, y) := fun a b x y h =>
    Prod.Lex.toLex_lt_toLex.2 (.inl h)
  let line : Q.program.Thread → M.Line := Sum.elim O.line fun x => O.line (Q.chain x.1)
  let time : ∀ o, M.clock (line (Q.program.thread o)) := fun o => match o with
    | .help e _ _ | .got e _ _ | .seen e _ _ | .send e _ _ | .unseen e _ _ => g e (POp.pos o)
  have htime : ∀ o, (time o : ℝ) = g (POp.event o) (POp.pos o) := by rintro (_ | _) <;> rfl
  let E : Execution Q.program M :=
    { line := line
      regLine := fun r => match r with
        | .m e _ _ | .n e _ _ => O.line (Q.chain e)
      time := time
      time_lt := by
        rintro o o' ⟨h1, h2⟩
        have hc : Q.chain (POp.event o) = Q.chain (POp.event o') := by
          cases o <;> cases o' <;> simp_all [program, POp.event]
        rw [htime, htime]
        rcases Prod.Lex.toLex_lt_toLex.1 (POp.lt_iff.1 h2) with h | ⟨h, h'⟩
        · exact (show (g _ _ : ℝ) < u _ from (hg _ _).2).trans_le
            ((hchain _ _ hc h).trans (show (l _ : ℝ) ≤ g _ _ from (hg _ _).1.le))
        · dsimp only at h h'
          rw [← h]
          exact hmono _ h'
      land_ne := by
        rintro (⟨e, f, _⟩ | ⟨e, f, _⟩) w w' hw hw' hne
        · obtain rfl := isWrite_m hw
          obtain rfl := isWrite_m hw'
          exact absurd rfl hne
        · obtain rfl := isWrite_n hw
          obtain rfl := isWrite_n hw'
          exact absurd rfl hne }
  refine ⟨E, ?_⟩
  intro i r hi
  cases i with
  | help => cases hi
  | send => cases hi
  | got e d h =>
    cases hi
    refine Execution.returns_of_unique (E := E) (w := POp.send d e h) rfl (fun w' hw' => isWrite_m hw')
      ⟨g d (toLex (4, e)), M.arr_self _ _, ?_⟩
    exact (M.arr_mono (hg d _).2.le).trans
      ((hreach d e h).le.trans (WithTop.coe_le_coe.2 (hg e _).1.le))
  | seen e f h =>
    cases hi
    refine Execution.returns_of_unique (E := E) (w := POp.help e f h) rfl (fun w' hw' => isWrite_n hw')
      ⟨g e (toLex (0, f)), M.arr_self _ _, ?_⟩
    exact (le_of_eq (M.arr_self _ _)).trans
      (WithTop.coe_le_coe.2 (hmono e (lex' _ _ _ _ (by decide))).le)
  | unseen e d h =>
    cases hi
    have hn : ¬ E.Known (.n d e h) (POp.help d e h) (POp.unseen e d h) := by
      rintro ⟨ℓ, hℓ, hle⟩
      have : g d (toLex (0, e)) = ℓ := WithTop.coe_injective ((M.arr_self _ _).symm.trans hℓ)
      subst this
      exact absurd (hle.trans (WithTop.coe_le_coe.2 (hg e _).2.le))
        ((hmiss d e h).trans_le (M.arr_mono (hg d _).1.le)).not_ge
    refine .inr ⟨fun w hw hb => ?_, .inr ⟨rfl, fun w hw => ?_⟩⟩
    · obtain rfl := isWrite_n hw
      exact absurd hb.1 Sum.inr_ne_inl
    · obtain rfl := isWrite_n hw
      exact hn

/-- Theorem 3.2, first part. -/
theorem possible_iff_occurs : Possible M Q.program Q.intended ↔ Occurs Q M :=
  ⟨occurs_of_possible, possible_of_occurs⟩

/-! ### The size of the program -/

theorem card_op : Nat.card Q.program.Op =
    2 * Nat.card {x : Q.Event × Q.Event // Q.Reaches x.1 x.2} +
      3 * Nat.card {x : Q.Event × Q.Event // Q.Misses x.1 x.2} := by
  let R := {x : Q.Event × Q.Event // Q.Reaches x.1 x.2}
  let N := {x : Q.Event × Q.Event // Q.Misses x.1 x.2}
  have : Finite R := inferInstanceAs (Finite {x : Q.Event × Q.Event // Q.Reaches x.1 x.2})
  have : Finite N := inferInstanceAs (Finite {x : Q.Event × Q.Event // Q.Misses x.1 x.2})
  let e : Q.POp ≃ (R ⊕ R) ⊕ N ⊕ N ⊕ N :=
    { toFun := fun o => match o with
        | .send e f h => .inl (.inl ⟨(e, f), h⟩)
        | .got e d h => .inl (.inr ⟨(d, e), h⟩)
        | .help e f h => .inr (.inl ⟨(e, f), h⟩)
        | .seen e f h => .inr (.inr (.inl ⟨(e, f), h⟩))
        | .unseen e d h => .inr (.inr (.inr ⟨(d, e), h⟩))
      invFun := fun o => match o with
        | .inl (.inl x) => .send _ _ x.2
        | .inl (.inr x) => .got _ _ x.2
        | .inr (.inl x) => .help _ _ x.2
        | .inr (.inr (.inl x)) => .seen _ _ x.2
        | .inr (.inr (.inr x)) => .unseen _ _ x.2
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro ((_ | _) | _ | _ | _) <;> rfl }
  have h : Nat.card Q.POp = Nat.card ((R ⊕ R) ⊕ N ⊕ N ⊕ N) := Nat.card_congr e
  change Nat.card Q.POp = 2 * Nat.card R + 3 * Nat.card N
  rw [h, Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum]
  ring

theorem written_once (r : Q.program.Reg) : ∃! w, Q.program.IsWrite w r := by
  rcases r with ⟨e, f, h⟩ | ⟨e, f, h⟩
  exacts [⟨POp.send e f h, ⟨1, rfl⟩, fun _ => isWrite_m⟩, ⟨POp.help e f h, ⟨1, rfl⟩, fun _ => isWrite_n⟩]

theorem value_eq_one {w : Q.program.Op} {r : Q.program.Reg} {v : ℕ}
    (h : Q.program.act w = .write r v) : v = 1 := by
  cases w with
  | help | send => cases h; rfl
  | _ => cases h

theorem read_at_most_twice (r : Q.program.Reg) : {i | Q.program.act i = .read r}.ncard ≤ 2 := by
  classical
  let ev : Q.program.Op → Bool := fun o => match o with
    | .seen .. => true
    | _ => false
  have : InjOn ev {i | Q.program.act i = .read r} := by
    intro i hi j hj h
    rcases r with ⟨e, f, _⟩ | ⟨e, f, _⟩ <;> cases i <;> cases j <;> cases hi <;> cases hj <;>
      first | rfl | cases h
  calc _ = (ev '' {i | Q.program.act i = .read r}).ncard := this.ncard_image.symm
    _ ≤ (univ : Set Bool).ncard := ncard_le_ncard (subset_univ _)
    _ = 2 := by simp

end Pattern

end PhysicalMemory
