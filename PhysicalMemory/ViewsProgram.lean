module

public import PhysicalMemory.ViewsBasic
public import PhysicalMemory.Delays
public import PhysicalMemory.PatternProgram
public import PhysicalMemory.Sphere
import PhysicalMemory.DimensionTest

/-!
# The register test for one-sided views

Each register has one write of 1 on a separate thread. For each subset
of registers a fresh reader reads those registers first and then the rest.
It should return 1 for the first group and 0 for the rest. In a metric
space at rest, with positions freely chosen, this is possible exactly when
there is a shattered family of as many events as registers.
Allowing motion of all threads and registers gives the same test.
-/

@[expose] public section

namespace PhysicalMemory.Views

variable {I X : Type} [Finite I] [MetricSpace X]

/-- An open interval of possible observation times. Either group can be empty. -/
private theorem gap (S : Set I) (f : I → ℝ)
    (h : ∀ i ∈ S, ∀ j ∉ S, f i < f j) :
    ∃ a b, a < b ∧ (∀ i ∈ S, f i < a) ∧ (∀ j ∉ S, b < f j) := by
  classical
  let lo := (Set.toFinite S).toFinset.image f
  let hi := (Set.toFinite Sᶜ).toFinset.image f
  obtain ⟨a, ha, ha'⟩ := Order.exists_between_finsets lo hi (by
    simp only [lo, hi, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_compl_iff]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact h i hi j hj)
  obtain ⟨b, hb, hb'⟩ := Order.exists_between_finsets {a} hi (by simpa using ha')
  exact ⟨a, b, hb a (Finset.mem_singleton_self _),
    fun i h => ha _ (Finset.mem_image_of_mem _ (by simpa using h)),
    fun j h => hb' _ (Finset.mem_image_of_mem _ (by simpa using h))⟩

/-- Allowing a visible signal to arrive exactly at observation time
does not change which finite families are shattered. -/
theorem shattered_iff_views (t : I → ℝ) (x : I → X) :
    Shattered t x ↔ ∀ S : Set I, ∃ (T : ℝ) (y : X),
      ∀ i, i ∈ S ↔ t i + dist (x i) y ≤ T := by
  constructor
  · intro h S
    obtain ⟨T, y, hp, hn⟩ := h S
    exact ⟨T, y, fun i => ⟨fun hi => (hp i hi).le, fun hi =>
      by_contra fun h => (hn i h).not_ge hi⟩⟩
  · intro h S
    obtain ⟨T, y, hy⟩ := h S
    obtain ⟨a, b, hab, hp, hn⟩ := gap S (fun i => t i + dist (x i) y)
      (fun i hi j hj => ((hy i).mp hi).trans_lt (lt_of_not_ge (mt (hy j).mpr hj)))
    exact ⟨a, y, hp, fun j hj => hab.trans (hn j hj)⟩

variable {n : ℕ}

abbrev Op (n : ℕ) := Fin n ⊕ Set (Fin n) × Fin n

/-- Order reads by group and then by register, breaking ties between threads arbitrarily. -/
noncomputable def key (o : Op n) : ℕ ×ₗ Fin n ×ₗ ℕ := by
  classical
  exact toLex (o.elim (fun _ => 0) (fun p => if p.2 ∈ p.1 then 0 else 1),
    toLex (o.elim id Prod.snd, (Countable.exists_injective_nat (Op n)).choose o))

theorem key_injective : Function.Injective (key (n := n)) := by
  intro i j h
  exact (Countable.exists_injective_nat (Op n)).choose_spec
    (congrArg (fun k => (ofLex (ofLex k).2).2) h)

/-- One writer per register and one reader per subset. -/
noncomputable def program (n : ℕ) : Program where
  Reg := Fin n
  Thread := Fin n ⊕ Set (Fin n)
  Op := Op n
  finite := inferInstance
  finite_reg := inferInstance
  finite_thread := inferInstance
  order := LinearOrder.lift' key key_injective
  thread
    | .inl i => .inl i
    | .inr (S, _) => .inr S
  act
    | .inl i => .write i 1
    | .inr (_, i) => .read i

theorem operation_count (n : ℕ) : Nat.card (program n).Op = n + 2 ^ n * n := by
  classical
  change Nat.card (Fin n ⊕ Set (Fin n) × Fin n) = _
  simp [Nat.card_eq_fintype_card, Fintype.card_set]

/-- Each reader should see exactly its own subset. -/
noncomputable def values (n : ℕ) : (program n).Op → ℕ := by
  classical
  exact fun
    | .inl _ => 0
    | .inr (S, i) => if i ∈ S then 1 else 0

private theorem before_miss (S : Set (Fin n)) (i j : Fin n) (hi : i ∈ S) (hj : j ∉ S) :
    (program n).Before (.inr (S, i)) (.inr (S, j)) := by
  refine ⟨rfl, ?_⟩
  change key (.inr (S, i)) < key (.inr (S, j))
  apply Prod.Lex.left
  simp [hi, hj]

private theorem only_write (r : Fin n) (w : (program n).Op) (hw : (program n).IsWrite w r) :
    w = .inl r := by
  obtain ⟨v, hw⟩ := hw
  rcases w with i | ⟨S, i⟩
  · cases hw
    rfl
  · cases hw

/-- The test has exactly one write per register. -/
theorem write_count (n : ℕ) :
    Nat.card {w : (program n).Op // ∃ r, (program n).IsWrite w r} = n := by
  let f : Fin n → {w : (program n).Op // ∃ r, (program n).IsWrite w r} :=
    fun i => ⟨.inl i, i, 1, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨w, i, hw⟩
      exact ⟨i, Subtype.ext (only_write i w hw).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

private theorem produces_iff {M : World} (E : Execution (program n) M) :
    E.Produces (values n) ↔ ∀ (S : Set (Fin n)) (i : Fin n),
      i ∈ S ↔ E.Known i (.inl i) (.inr (S, i)) := by
  classical
  have one (S : Set (Fin n)) (i : Fin n) : E.Returns i (.inr (S, i)) 1 ↔
      E.Known i (.inl i) (.inr (S, i)) := by
    refine ⟨fun h => ?_, Execution.returns_of_unique rfl (only_write i)⟩
    obtain ⟨w, hw, hk⟩ := h.exists_write one_ne_zero
    rw [only_write i w ⟨_, hw⟩] at hk
    exact hk.resolve_left (fun h => by cases h.1)
  have zero (S : Set (Fin n)) (i : Fin n) : E.Returns i (.inr (S, i)) 0 ↔
      ¬ E.Known i (.inl i) (.inr (S, i)) := by
    refine ⟨fun h hk => zero_ne_one ((E.existsUnique_returns _ _).unique h ((one S i).mpr hk)),
      fun h => .inr ⟨?_, .inr ⟨rfl, ?_⟩⟩⟩
    · intro w hw hb
      rw [only_write i w hw] at hb
      cases hb.1
    · intro w hw
      rw [only_write i w hw]
      exact h
  constructor
  · intro h S i
    have hv := h (.inr (S, i)) i rfl
    by_cases hi : i ∈ S
    · simpa [values, hi, one] using hv
    · simpa [values, hi, zero] using hv
  · rintro h (i | ⟨S, i⟩) r hr
    · cases hr
    · cases hr
      by_cases hi : i ∈ S
      · simpa [values, hi, one] using (h S i).mp hi
      · simpa [values, hi, zero] using mt (h S i).mpr hi

variable [Nonempty X]

/-- The events extracted from the test are the landings at the registers. -/
theorem shattered_of_produces
    (E : Execution (program n) (Delays.metric X).world) (h : E.Produces (values n)) :
    Shattered (X := X) (fun i : Fin n => E.landing i (.inl i)) E.regLine := by
  have seen := (produces_iff E).mp h
  intro S
  let y : X := E.line (.inr S)
  let f (i : Fin n) := E.landing i (.inl i) + @dist X _ (E.regLine i) y
  have hread (i : Fin n) : i ∈ S ↔ f i ≤ E.issue (.inr (S, i)) :=
    (seen S i).trans (E.known_iff _ _ _)
  obtain ⟨a, b, hab, hp, hn⟩ := gap S f (by
    intro i hi j hj
    have ht : E.issue (.inr (S, i)) < E.issue (.inr (S, j)) :=
      E.time_lt _ _ (before_miss S i j hi hj)
    exact (((hread i).mp hi).trans_lt ht).trans (lt_of_not_ge (mt (hread j).mpr hj)))
  exact ⟨a, y, hp, fun j hj => hab.trans (hn j hj)⟩

/-- Place each writer at its own register. Schedule each reader's operations
in the open gap between its last desired signal and its first unwanted one. -/
theorem Shattered.possible {t : Fin n → ℝ} {x : Fin n → X} (h : Shattered t x) :
    Possible (World.rest X) (program n) (values n) := by
  have schedule (S : Set (Fin n)) : ∃ (y : X) (g : (program n).Op → ℝ),
      StrictMono g ∧ ∀ i : Fin n, i ∈ S ↔ t i + dist (x i) y ≤ g (.inr (S, i)) := by
    obtain ⟨T, y, hp, hn⟩ := h S
    obtain ⟨a, b, hab, ha, hb⟩ := gap S (fun i => t i + dist (x i) y)
      (fun i hi j hj => (hp i hi).trans (hn j hj))
    obtain ⟨g, hg, hg'⟩ := exists_strictMono_between (A := (program n).Op) hab
    exact ⟨y, g, hg, fun i => ⟨fun hi => ((ha i hi).trans (hg' _).1).le, fun hi =>
      by_contra fun h => ((hg' _).2.trans (hb i h)).not_ge hi⟩⟩
  choose y g hg hs using schedule
  let τ : (program n).Op → ℝ := fun
    | .inl i => t i
    | .inr (S, i) => g S (.inr (S, i))
  have ht : ∀ i j, (program n).Before i j → τ i < τ j := by
    rintro (i | ⟨S, i⟩) (j | ⟨T, j⟩) ⟨he, hl⟩
    · cases he
      exact (lt_irrefl _ hl).elim
    · cases he
    · cases he
    · cases he
      exact hg _ hl
  let E := Execution.ofTimes (P := program n) (Delays.metric X) (Sum.elim x y) x τ ht
    (fun r i j hi hj hne => absurd ((only_write r i hi).trans (only_write r j hj).symm) hne)
  refine ⟨E, (produces_iff E).mpr ?_⟩
  intro S i
  refine Iff.trans ?_ (E.known_iff _ _ _).symm
  change i ∈ S ↔ t i + dist (x i) (x i) + dist (x i) (y S) ≤ g S (.inr (S, i))
  rw [dist_self, add_zero]
  exact hs S i

/-- The exact criterion for the outcome in any metric space at rest. -/
theorem possible_iff (n : ℕ) :
    Possible (World.rest X) (program n) (values n) ↔
      ∃ (t : Fin n → ℝ) (x : Fin n → X), Shattered t x :=
  ⟨fun ⟨E, h⟩ => ⟨_, _, shattered_of_produces (X := X) E h⟩, fun ⟨_, _, h⟩ => h.possible⟩

/-- Even with moving threads and registers, the landings are shattered.
Observe the reader between the successful reads and the misses. -/
theorem shattered_of_moving (E : Execution (program n) (World.moving X))
    (h : E.Produces (values n)) :
    Shattered (fun i : Fin n => (E.landAt i (.inl i)).1)
      (fun i : Fin n => (E.landAt i (.inl i)).2) := by
  refine (shattered_iff_views _ _).mpr ?_
  intro S
  let c : Body X := E.line (.inr S)
  let f (i : Fin n) : ℝ := E.time (.inr (S, i))
  obtain ⟨a, b, hab, ha, hb⟩ := gap S f (fun i hi j hj =>
    E.time_lt _ _ (before_miss S i j hi hj))
  refine ⟨a, c.pos a, fun i => ?_⟩
  rw [← le_sub_iff_add_le']
  change i ∈ S ↔ Reach (E.landAt i (.inl i)) (c.at a)
  have hr : i ∈ S ↔ Reach (E.landAt i (.inl i)) (c.at (f i)) :=
    ((produces_iff E).mp h S i).trans Execution.known_iff_reach
  constructor
  · exact fun hi => (hr.mp hi).trans (c.reachEarly_at (ha i hi)).reach
  · intro seen
    by_contra hi
    exact hi (hr.mpr (seen.trans (c.reachEarly_at (hab.trans (hb i hi))).reach))

/-- Motion cannot enlarge the attainable sizes in this test. -/
theorem moving_iff (X : Type) [MetricSpace X] [Nonempty X] (n : ℕ) :
    Possible (World.moving X) (program n) (values n) ↔
      Possible (World.rest X) (program n) (values n) :=
  ⟨fun ⟨E, h⟩ => (shattered_of_moving E h).possible, Possible.moving_of_rest⟩

end PhysicalMemory.Views
