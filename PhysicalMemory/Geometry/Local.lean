module

public import PhysicalMemory.Free
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Orders in small regions

Proposition 4.1 of the geometry paper. Whether an order occurs in arbitrarily small regions over a compact space `X`
can be read off from the orders that occur over `X`.
-/

@[expose] public section

namespace PhysicalMemory

open Set Metric

/-- There is a placement of `r` at events at most `ε` from `(0, p)`. -/
def PlacedNear {X : Type} [MetricSpace X] {σ : Type} (r : σ → σ → Prop) (p : X) (ε : ℝ) : Prop :=
  ∃ (t : σ → ℝ) (x : σ → X), (∀ e, |t e| < ε ∧ dist p (x e) < ε) ∧
    (∀ e f, r e f → dist (x e) (x f) < t f - t e) ∧ ∀ e f, e ≠ f → ¬ r e f → ¬ r f e → |t f - t e| < dist (x e) (x f)

/-- Every neighborhood of some event contains a placement of `r`. The time of this event can be taken to be `0`. -/
def LocalOver (X : Type) [MetricSpace X] {σ : Type} (r : σ → σ → Prop) : Prop :=
  ∃ p : X, ∀ ε > 0, PlacedNear r p ε

/-- The order `r` with a new least element `inr false` and a new greatest element `inr true`. -/
def Hat {σ : Type} (r : σ → σ → Prop) : σ ⊕ Bool → σ ⊕ Bool → Prop
  | .inl e, .inl f => r e f
  | .inr false, .inl _ | .inl _, .inr true | .inr false, .inr true => True
  | _, _ => False

/-- `k` copies of `Hat r`, one after another, and one element `none` that is not comparable to the others. -/
def Stack {σ : Type} (r : σ → σ → Prop) (k : ℕ) : Option (Fin k × (σ ⊕ Bool)) → Option (Fin k × (σ ⊕ Bool)) → Prop
  | some (i, e), some (j, f) => i < j ∨ i = j ∧ Hat r e f
  | _, _ => False

theorem Hat.isStrictOrder {σ : Type} {r : σ → σ → Prop} [IsStrictOrder σ r] : IsStrictOrder _ (Hat r) where
  irrefl := by rintro (e | _ | _) h; exacts [irrefl_of r e h, h, h]
  trans := by
    rintro (e | _ | _) (f | _ | _) (g | _ | _) h h' <;> simp only [Hat] at h h' ⊢
    exact trans_of r h h'

theorem Stack.isStrictOrder {σ : Type} {r : σ → σ → Prop} [IsStrictOrder σ r] (k : ℕ) :
    IsStrictOrder _ (Stack r k) where
  irrefl := by
    rintro (_ | ⟨i, e⟩) h
    · exact h
    · exact h.elim (lt_irrefl i) fun h => Hat.isStrictOrder.irrefl e h.2
  trans := by
    rintro (_ | ⟨i, e⟩) (_ | ⟨j, f⟩) (_ | ⟨l, g⟩) h h'
    any_goals first | exact h.elim | exact h'.elim
    rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
    exacts [.inl (h.trans h'), .inl h, .inl h', .inr ⟨rfl, Hat.isStrictOrder.trans _ _ _ h h'⟩]

variable {X : Type} [MetricSpace X] {σ : Type} {r : σ → σ → Prop}

theorem LocalOver.stack [Nontrivial X] (h : LocalOver X r) (k : ℕ) : OccursOver X (Stack r k) := by
  obtain ⟨p, h⟩ := h
  obtain ⟨q, hq⟩ := exists_ne p
  have hd : 0 < dist p q := dist_pos.2 hq.symm
  let ε : ℝ := dist p q / (5 * k + 5)
  have hε : 0 < ε := by positivity
  have hk : (5 * k + 5) * ε = dist p q := mul_div_cancel₀ _ (by positivity)
  obtain ⟨t, x, h1, h2, h3⟩ := h ε hε
  let T : σ ⊕ Bool → ℝ := Sum.elim t fun b => if b then 2 * ε else -(2 * ε)
  let Z : σ ⊕ Bool → X := Sum.elim x fun _ => p
  have hT : ∀ e, |T e| ≤ 2 * ε := by
    rintro (e | _ | _)
    · exact (h1 e).1.le.trans (by linarith)
    · simp [T, abs_of_pos hε]
    · simp [T, abs_of_pos hε]
  have hZ : ∀ e, dist p (Z e) < ε := by
    rintro (e | b)
    exacts [(h1 e).2, by simpa [Z] using hε]
  have hTZ : ∀ e, |T e| + dist p (Z e) ≤ 2 * ε := by
    rintro (e | _ | _)
    · have := h1 e; simp only [T, Z, Sum.elim_inl]; linarith
    · simp [T, Z, abs_of_pos hε]
    · simp [T, Z, abs_of_pos hε]
  have hij : ∀ (i j : Fin k), i < j → ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := fun i j h => by exact_mod_cast h
  refine ⟨fun o => o.elim 0 fun y => y.1 * (5 * ε) + T y.2, fun o => o.elim q fun y => Z y.2, ?_, ?_⟩
  · rintro (_ | ⟨i, e⟩) (_ | ⟨j, f⟩) h
    any_goals exact h.elim
    change dist (Z e) (Z f) < j * (5 * ε) + T f - (i * (5 * ε) + T e)
    rcases h with h | ⟨rfl, h⟩
    · have h4 := hTZ e
      have h5 := hTZ f
      have h6 := hij i j h
      have h7 := le_abs_self (T e)
      have h8 := neg_abs_le (T f)
      have h9 := dist_triangle_left (Z e) (Z f) p
      nlinarith
    · rcases e with e | _ | _ <;> rcases f with f | _ | _ <;> simp only [Hat] at h
      · have := h2 e f h; simp only [T, Z, Sum.elim_inl]; linarith
      · have := abs_lt.1 (h1 e).1
        have := (h1 e).2
        simp only [T, Z, Sum.elim_inl, Sum.elim_inr, ite_true]; rw [dist_comm]; linarith
      · have := abs_lt.1 (h1 f).1
        have := (h1 f).2
        simp only [T, Z, Sum.elim_inl, Sum.elim_inr]; simp only [Bool.false_eq_true, ite_false]; linarith
      · simp only [T, Z, Sum.elim_inr, dist_self, ite_true, Bool.false_eq_true, ite_false]; linarith
  · have hz : ∀ (i : Fin k) e, |i * (5 * ε) + T e| < dist (Z e) q := by
      intro i e
      have h4 := hT e
      have h5 := hZ e
      have h6 := dist_triangle p (Z e) q
      have h7 : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.2
      have h8 := abs_add_le (i * (5 * ε)) (T e)
      rw [abs_of_nonneg (by positivity : 0 ≤ (i : ℝ) * (5 * ε))] at h8
      nlinarith
    rintro (_ | ⟨i, e⟩) (_ | ⟨j, f⟩) hne h4 h5
    · exact absurd rfl hne
    · simpa [dist_comm] using hz j f
    · change |0 - (i * (5 * ε) + T e)| < dist (Z e) q
      rw [zero_sub, abs_neg]; exact hz i e
    · change |j * (5 * ε) + T f - (i * (5 * ε) + T e)| < dist (Z e) (Z f)
      have hijeq : i = j := le_antisymm (not_lt.1 fun h => h5 (.inl h)) (not_lt.1 fun h => h4 (.inl h))
      subst hijeq
      have h4 : ¬ Hat r e f := fun h => h4 (.inr ⟨rfl, h⟩)
      have h5 : ¬ Hat r f e := fun h => h5 (.inr ⟨rfl, h⟩)
      rw [add_sub_add_left_eq_sub]
      rcases e with e | _ | _ <;> rcases f with f | _ | _ <;> simp only [Hat, not_true_eq_false] at h4 h5
      · exact h3 e f (fun h => hne (h ▸ rfl)) h4 h5
      all_goals exact absurd rfl hne

theorem localOver_of_stack [CompactSpace X] [Nonempty X] (h : ∀ k, OccursOver X (Stack r k)) : LocalOver X r := by
  by_contra hn
  have hn : ∀ p, ∃ ε > 0, ¬ PlacedNear r p ε := fun p => by
    by_contra hp
    exact hn ⟨p, fun ε hε => by_contra fun h => hp ⟨ε, hε, h⟩⟩
  choose ε hε hn using hn
  obtain ⟨C, -, hC⟩ := (isCompact_univ (X := X)).elim_nhds_subcover (fun p => ball p (ε p / 2))
    fun p _ => ball_mem_nhds p (by linarith [hε p])
  obtain ⟨p₀⟩ : Nonempty X := inferInstance
  have hCne : C.Nonempty := by
    obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 (hC (mem_univ p₀)); exact ⟨c, hc⟩
  obtain ⟨c₀, -, hmin⟩ := C.exists_min_image ε hCne
  -- so many copies that one of them is short
  let D := diam (univ : Set X)
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * D / (ε c₀ / 2))
  rw [div_le_iff₀ (by linarith [hε c₀])] at hm
  obtain ⟨t, x, h1, h2⟩ := h (m + 1)
  have hz : ∀ y, |t none - t (some y)| < D := fun y =>
    (h2 (some y) none (by simp) (by simp [Stack]) (by simp [Stack])).trans_le
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))
  let s (i : Fin (m + 1)) : ℝ := t (some (i, .inr false))
  let u (i : Fin (m + 1)) : ℝ := t (some (i, .inr true))
  obtain ⟨i, hi⟩ : ∃ i, u i - s i < ε c₀ / 2 := by
    by_contra hlong
    push Not at hlong
    have key : ∀ n (hn : n < m + 1), s 0 + n * (ε c₀ / 2) ≤ s ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have h3 := ih (by omega)
        have h4 := hlong ⟨n, by omega⟩
        have h5 := h1 (some (⟨n, by omega⟩, .inr true)) (some (⟨n + 1, hn⟩, .inr false))
          (.inl (Fin.mk_lt_mk.2 (Nat.lt_succ_self n)))
        have h6 := dist_nonneg.trans_lt h5
        simp only [s, u] at h3 h4 ⊢
        push_cast; linarith
    have h3 := key m (Nat.lt_succ_self m)
    have h4 := abs_lt.1 (hz (0, .inr false))
    have h5 := abs_lt.1 (hz (⟨m, Nat.lt_succ_self m⟩, .inr false))
    simp only [s] at h3
    linarith
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hC (mem_univ (x (some (i, .inr false)))))
  have hη := hmin c hc
  refine hn c ⟨fun e => t (some (i, .inl e)) - s i, fun e => x (some (i, .inl e)), fun e => ?_, fun e f hef => ?_,
    fun e f hne hef hfe => ?_⟩
  · have h3 := h1 (some (i, .inr false)) (some (i, .inl e)) (.inr ⟨rfl, trivial⟩)
    have h4 := h1 (some (i, .inl e)) (some (i, .inr true)) (.inr ⟨rfl, trivial⟩)
    have h5 := dist_nonneg.trans_lt h3
    have h6 := dist_nonneg.trans_lt h4
    have h7 := dist_triangle_left c (x (some (i, .inl e))) (x (some (i, .inr false)))
    rw [mem_ball] at hxc
    simp only [s, u] at hi ⊢
    refine ⟨?_, by linarith⟩
    rw [abs_of_pos h5]; linarith [hε c]
  · rw [sub_sub_sub_cancel_right]; exact h1 _ _ (.inr ⟨rfl, hef⟩)
  · rw [sub_sub_sub_cancel_right]
    exact h2 _ _ (by simpa using hne) (fun h => h.elim (lt_irrefl i) fun h => hef h.2)
      fun h => h.elim (lt_irrefl i) fun h => hfe h.2

/-- Proposition 4.1. -/
theorem localOver_iff [CompactSpace X] [Nontrivial X] : LocalOver X r ↔ ∀ k, OccursOver X (Stack r k) :=
  ⟨fun h k => h.stack k, localOver_of_stack⟩

/-- An order that is local over `X` is local over `Y`, if all orders that occur over `X` occur over `Y`. -/
theorem LocalOver.of_ordersSubset {Y : Type} [MetricSpace Y] [Nontrivial X] [CompactSpace Y] [Nonempty Y]
    [Finite σ] [IsStrictOrder σ r] (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r],
      OccursOver X r → OccursOver Y r) (h : LocalOver X r) : LocalOver Y r :=
  localOver_of_stack fun k => haveI := Stack.isStrictOrder (r := r) k; hXY _ _ (h.stack k)

end PhysicalMemory
