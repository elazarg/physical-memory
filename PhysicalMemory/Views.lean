module

public import PhysicalMemory.ViewsProgram
public import PhysicalMemory.ViewsLine
public import PhysicalMemory.ViewsUpper
public import PhysicalMemory.ViewsSimplex
public import PhysicalMemory.ViewsLower

/-!
# Detecting Euclidean dimension with views

In dimension at least two, the affine obstruction and the simplex
construction give matching bounds. A test with one writer per register
and one reader per subset realizes these bounds using read values alone.
Probing the same events from both time directions gives a second
threshold, d+1 in every dimension. See `notes/GEOMETRY.md`.
-/

@[expose] public section

namespace PhysicalMemory.Views

/-- The exact size bound for arbitrary spacetime events, using one probe per subset. -/
theorem shattered_euclidean_iff {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (∃ (t : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)), Shattered t x) ↔
      n ≤ d + 2 := by
  constructor
  · rintro ⟨t, x, h⟩
    exact upper t x h
  · intro hn
    obtain ⟨v, hv, hg⟩ := simplex hd
    have h := corners hd v hv hg
    obtain ⟨f⟩ : Nonempty (Fin n ↪ Option (Fin (d+1))) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hn)
    exact ⟨_, _, h.restrict f.injective⟩

/-- With positions freely chosen and all parts at rest, the test succeeds
exactly up to d+2 writes in Euclidean dimension d ≥ 2. -/
theorem euclidean_iff {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Possible (World.rest (EuclideanSpace ℝ (Fin d))) (program n) (values n) ↔ n ≤ d + 2 :=
  (possible_iff n).trans (shattered_euclidean_iff hd n)

/-- The same threshold holds with moving threads and registers. -/
theorem moving_euclidean_iff {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Possible (World.moving (EuclideanSpace ℝ (Fin d))) (program n) (values n) ↔ n ≤ d + 2 :=
  (moving_iff _ n).trans (euclidean_iff hd n)

theorem real_iff (n : ℕ) :
    Possible (World.rest ℝ) (program n) (values n) ↔ n ≤ 2 :=
  (possible_iff n).trans (line_iff n)

theorem moving_real_iff (n : ℕ) :
    Possible (World.moving ℝ) (program n) (values n) ↔ n ≤ 2 :=
  (moving_iff _ n).trans (real_iff n)

private theorem Shattered.map {I X Y : Type} [MetricSpace X] [MetricSpace Y]
    {t : I → ℝ} {x : I → X} (h : Shattered t x) {f : X → Y} (hf : Isometry f) :
    Shattered t (f ∘ x) := by
  intro S
  obtain ⟨T, y, hp, hn⟩ := h S
  refine ⟨T, f y, ?_⟩
  simpa only [Function.comp_apply, hf.dist_eq] using And.intro hp hn

private theorem point_lower :
    Shattered (fun _ : Fin 1 => 0) (fun _ => (0 : EuclideanSpace ℝ (Fin 0))) := by
  intro S
  by_cases h : S.Nonempty
  · obtain ⟨i, hi⟩ := h
    refine ⟨1, 0, by simp, fun j hj => False.elim (hj ?_)⟩
    rwa [Subsingleton.elim j i]
  · exact ⟨-1, 0, fun i hi => (h ⟨i, hi⟩).elim, by simp⟩

private theorem point_iff (n : ℕ) :
    (∃ (t : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 0)), Shattered t x) ↔ n ≤ 1 := by
  constructor
  · rintro ⟨t, x, h⟩
    have earlier (i j : Fin n) (hne : i ≠ j) : t i < t j := by
      obtain ⟨T, y, hp, hn⟩ := h {i}
      have hlt := (hp i rfl).trans (hn j hne.symm)
      rw [Subsingleton.elim (x i) (x j)] at hlt
      exact lt_of_add_lt_add_right hlt
    by_contra! hn
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hne : i ≠ j := by simp [i, j]
    exact (earlier i j hne).not_ge (earlier j i hne.symm).le
  · intro hn
    exact ⟨_, _, point_lower.restrict (Fin.castLE_injective hn)⟩

/-- The largest number of landings that can be shattered in dimension d. -/
def capacity (d : ℕ) : ℕ := if d ≤ 1 then d + 1 else d + 2

/-- The complete threshold, including the point and the line. -/
theorem threshold (d n : ℕ) :
    Possible (World.rest (EuclideanSpace ℝ (Fin d))) (program n) (values n) ↔
      n ≤ capacity d := by
  by_cases hd : d ≤ 1
  · rw [possible_iff, capacity, ite_eq_left hd]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
    · exact point_iff n
    · rw [show 1 + 1 = 2 by rfl, ← line_iff]
      let e := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
      exact ⟨fun ⟨t, x, h⟩ => ⟨_, _, h.map e.symm.isometry⟩,
        fun ⟨t, x, h⟩ => ⟨_, _, h.map e.isometry⟩⟩
  · rw [capacity, ite_eq_right hd]
    exact euclidean_iff (by omega) n

/-- A single read-value test distinguishes any two Euclidean dimensions.
It works at rest in the larger dimension and fails even with motion in the smaller. -/
theorem distinguishes {d e : ℕ} (h : d < e) :
    let n := capacity d + 1
    Possible (World.rest (EuclideanSpace ℝ (Fin e))) (program n) (values n) ∧
      ¬ Possible (World.moving (EuclideanSpace ℝ (Fin d))) (program n) (values n) := by
  dsimp only
  rw [threshold, moving_iff, threshold]
  unfold capacity
  split_ifs <;> omega

/-! ## Probing the same landings from both directions -/

/-- A past probe signals exactly the indicated subset. Time reversal and
the finite observation gap turn this into the strict shattering condition. -/
theorem shattered_iff_past_views {I X : Type} [Finite I] [MetricSpace X]
    (t : I → ℝ) (x : I → X) :
    Shattered (fun i => -t i) x ↔ ∀ S : Set I, ∃ (T : ℝ) (y : X),
      ∀ i, i ∈ S ↔ T + dist y (x i) ≤ t i := by
  rw [shattered_iff_views]
  constructor <;> intro h S <;> obtain ⟨T, y, hy⟩ := h S <;>
    refine ⟨-T, y, fun i => ?_⟩ <;> rw [hy i, dist_comm] <;>
    constructor <;> intro hle <;> linarith only [hle]

/-- A regular simplex with simultaneous events admits every view.
It therefore works in both directions. -/
theorem simultaneous (d : ℕ) :
    ∃ x : Fin (d+1) → EuclideanSpace ℝ (Fin d), Shattered (fun _ => 0) x := by
  by_cases hd : 2 ≤ d
  · obtain ⟨v, hv, hg⟩ := simplex hd
    exact ⟨v, (corners hd v hv hg).restrict (fun _ _ h => Option.some.inj h)⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show d ≤ 1 by omega) with rfl | rfl
  · exact ⟨_, point_lower⟩
  · exact ⟨_, line_lower.map (OrthonormalBasis.singleton (Fin 1) ℝ).repr.isometry⟩

/-- The same events admit all views from the future and from the past
exactly up to d+1 events. The upper bound allows arbitrary event times. -/
theorem two_sided_iff (d n : ℕ) :
    (∃ (t : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      Shattered t x ∧ Shattered (fun i => -t i) x) ↔ n ≤ d + 1 := by
  constructor
  · rintro ⟨t, x, h, h'⟩
    exact two_sided_upper t x h h'
  · intro hn
    obtain ⟨x, h⟩ := simultaneous d
    have hs : Shattered (fun _ => 0) (x ∘ Fin.castLE hn) := h.restrict (Fin.castLE_injective hn)
    exact ⟨fun _ => 0, _, hs, by simpa only [neg_zero] using hs⟩

end PhysicalMemory.Views
