module

public import PhysicalMemory.World
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Fintype.Order

/-!
# Moving bodies

The world `W(X)` of Section 2 of the memory paper, for any metric space `X`. Bodies move more slowly than
signals, and rest before some time and after some time.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-- A line of `W(X)`. -/
structure Body (X : Type) [MetricSpace X] where
  pos : ℝ → X
  slow : ∀ s t, s ≠ t → dist (pos s) (pos t) < |t - s|
  rest_before : ∃ a, ∀ t ≤ a, pos t = pos a
  rest_after : ∃ a, ∀ t ≥ a, pos t = pos a

variable {X : Type} [MetricSpace X]

/-- A body that is always at the same place. -/
def Body.atRest (x : X) : Body X where
  pos _ := x
  slow s t h := by rw [dist_self]; exact abs_pos.2 (sub_ne_zero.2 h.symm)
  rest_before := ⟨0, fun _ _ => rfl⟩
  rest_after := ⟨0, fun _ _ => rfl⟩

namespace Body

variable (c c' c'' : Body X)

theorem dist_le (s t : ℝ) : dist (c.pos s) (c.pos t) ≤ |t - s| := by
  by_cases h : s = t
  · subst h; simp
  · exact (c.slow s t h).le

theorem continuous : Continuous c.pos := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm]; exact c.dist_le s t

/-- The path stays within some distance from any point. -/
theorem exists_dist_le (x : X) : ∃ D, ∀ t, dist x (c.pos t) ≤ D := by
  obtain ⟨a, ha⟩ := c.rest_before
  obtain ⟨b, hb⟩ := c.rest_after
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := a) (b := max a b)).bddAbove_image
    (f := fun t => dist x (c.pos t)) (continuous_const.dist c.continuous).continuousOn
  have h : ∀ t ∈ Icc a (max a b), dist x (c.pos t) ≤ D := fun t ht => hD ⟨t, ht, rfl⟩
  refine ⟨D, fun t => ?_⟩
  rcases le_total t a with h1 | h1
  · rw [ha t h1]; exact h a ⟨le_rfl, le_max_left _ _⟩
  rcases le_total t (max a b) with h2 | h2
  · exact h t ⟨h1, h2⟩
  · rw [hb t ((le_max_right _ _).trans h2), ← hb _ (le_max_right a b)]; exact h _ ⟨le_max_left _ _, le_rfl⟩

/-- When a signal must be sent from the point `x` to meet the body at time `t`. -/
def sent (x : X) (t : ℝ) : ℝ := t - dist x (c.pos t)

theorem sent_strictMono (x : X) : StrictMono (c.sent x) := fun s t h => by
  have h1 := c.slow s t h.ne
  rw [abs_of_pos (sub_pos.2 h)] at h1
  have h2 := dist_triangle x (c.pos s) (c.pos t)
  unfold sent; linarith

theorem sent_surjective (x : X) : Function.Surjective (c.sent x) := fun s => by
  obtain ⟨D, hD⟩ := c.exists_dist_le x
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD 0)
  have hc : Continuous (c.sent x) := continuous_id.sub (continuous_const.dist c.continuous)
  have h1 : c.sent x s ≤ s := by have := dist_nonneg (x := x) (y := c.pos s); unfold sent; linarith
  have h2 : s ≤ c.sent x (s + D) := by have := hD (s + D); unfold sent; linarith
  obtain ⟨t, -, h⟩ := intermediate_value_Icc (show s ≤ s + D by linarith) hc.continuousOn ⟨h1, h2⟩
  exact ⟨t, h⟩

/-- When a signal that `c` sends at the time `s` arrives at `c'`. -/
noncomputable def arrive (s : ℝ) : ℝ := (c'.sent_surjective (c.pos s) s).choose

theorem arrive_eq_iff {s t : ℝ} : c.arrive c' s = t ↔ t - s = dist (c.pos s) (c'.pos t) := by
  have h : c'.sent (c.pos s) (c.arrive c' s) = s := (c'.sent_surjective (c.pos s) s).choose_spec
  constructor
  · rintro rfl; unfold sent at h; linarith
  · intro h'
    refine (c'.sent_strictMono (c.pos s)).injective (h.trans ?_)
    unfold sent; linarith

theorem arrive_spec (s : ℝ) : c.arrive c' s - s = dist (c.pos s) (c'.pos (c.arrive c' s)) :=
  (c.arrive_eq_iff c').1 rfl

/-- A signal from `(s, x)` that is not faster than a signal does not come earlier. -/
theorem arrive_le {s t : ℝ} (h : dist (c.pos s) (c'.pos t) ≤ t - s) : c.arrive c' s ≤ t := by
  refine le_of_not_gt fun h' => ?_
  have h1 := c'.sent_strictMono (c.pos s) h'
  have h2 := c.arrive_spec c' s
  unfold sent at h1; linarith

theorem arrive_lt_iff {s t : ℝ} : c.arrive c' s < t ↔ dist (c.pos s) (c'.pos t) < t - s := by
  have h1 := c.arrive_spec c' s
  rw [← (c'.sent_strictMono (c.pos s)).lt_iff_lt]
  unfold sent
  constructor <;> intro h <;> linarith

theorem lt_arrive_iff {s t : ℝ} : t < c.arrive c' s ↔ t - s < dist (c.pos s) (c'.pos t) := by
  have h1 := c.arrive_spec c' s
  rw [← (c'.sent_strictMono (c.pos s)).lt_iff_lt]
  unfold sent
  constructor <;> intro h <;> linarith

theorem arrive_le_iff {s t : ℝ} : c.arrive c' s ≤ t ↔ dist (c.pos s) (c'.pos t) ≤ t - s := by
  rw [← not_lt, c.lt_arrive_iff, not_lt]

theorem arrive_atRest (x y : X) (s : ℝ) : (atRest x).arrive (atRest y) s = s + dist x y :=
  ((atRest x).arrive_eq_iff _).2 (add_sub_cancel_left _ _)

theorem arrive_strictMono : StrictMono (c.arrive c') := fun s t h => by
  refine lt_of_not_ge fun h' => ?_
  have h1 := (c'.sent_strictMono (c.pos s)).monotone h'
  have h2 := c.arrive_spec c' s
  have h3 := c.arrive_spec c' t
  have h4 := c.slow s t h.ne
  rw [abs_of_pos (sub_pos.2 h)] at h4
  have h5 := dist_triangle (c.pos s) (c.pos t) (c'.pos (c.arrive c' t))
  unfold sent at h1; linarith

theorem arrive_surjective : Function.Surjective (c.arrive c') := fun t => by
  -- the time at which `c` sends is that of a signal in the opposite direction, with time reversed
  obtain ⟨D, hD⟩ := c.exists_dist_le (c'.pos t)
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD 0)
  have hc : Continuous fun s => s + dist (c'.pos t) (c.pos s) :=
    continuous_id.add (continuous_const.dist c.continuous)
  have h1 : t - D + dist (c'.pos t) (c.pos (t - D)) ≤ t := by linarith [hD (t - D)]
  have h2 : t ≤ t + dist (c'.pos t) (c.pos t) := by linarith [dist_nonneg (x := c'.pos t) (y := c.pos t)]
  obtain ⟨s, -, h⟩ := intermediate_value_Icc (show t - D ≤ t by linarith) hc.continuousOn ⟨h1, h2⟩
  refine ⟨s, (c.arrive_eq_iff c').2 ?_⟩
  have h : s + dist (c'.pos t) (c.pos s) = t := h
  rw [dist_comm (c.pos s)]; linarith

theorem arrive_self (s : ℝ) : c.arrive c s = s := (c.arrive_eq_iff c).2 (by simp)

/-- The relay condition is the triangle inequality. -/
theorem arrive_relay (s : ℝ) : c.arrive c'' s ≤ c'.arrive c'' (c.arrive c' s) := by
  refine c.arrive_le c'' ?_
  have h1 := c.arrive_spec c' s
  have h2 := c'.arrive_spec c'' (c.arrive c' s)
  have h3 := dist_triangle (c.pos s) (c'.pos (c.arrive c' s)) (c''.pos (c'.arrive c'' (c.arrive c' s)))
  linarith

end Body

/-- The world `W(X)`. A signal from `c` at time `s` arrives at `c'` at the time `t` with
`t - s = dist (c.pos s) (c'.pos t)`, by `Body.arrive_eq_iff`. -/
noncomputable def World.moving (X : Type) [MetricSpace X] [h : Nonempty X] : World where
  Line := Body X
  nonempty := h.map Body.atRest
  clock _ := univ
  clock_isOpen _ := isOpen_univ
  clock_ordConnected _ := ordConnected_univ
  clock_nonempty _ := univ_nonempty
  arr c c' s := ((⟨c.arrive c' s, trivial⟩ : (univ : Set ℝ)) : WithTop (univ : Set ℝ))
  arr_self c s := congrArg _ (Subtype.ext (c.arrive_self s))
  arr_isArrival c c' := by
    have hran : ∀ t : (univ : Set ℝ), ∃ s : (univ : Set ℝ),
        ((⟨c.arrive c' s, trivial⟩ : (univ : Set ℝ)) : WithTop (univ : Set ℝ)) = t := fun t =>
      let ⟨s, hs⟩ := c.arrive_surjective c' t; ⟨⟨s, trivial⟩, congrArg _ (Subtype.ext hs)⟩
    refine ⟨fun _ _ _ _ => WithTop.coe_ne_top, by simp, fun s _ t _ h =>
      WithTop.coe_lt_coe.2 (c.arrive_strictMono c' h), fun _ t _ _ => hran t, ?_⟩
    rw [eq_univ_of_forall (s := {t | ∃ s, _ = _}) hran]
    exact isOpen_univ
  relay c c' c'' s t h := by
    have h' : c.arrive c' s = t := congrArg Subtype.val (WithTop.coe_injective h)
    refine WithTop.coe_le_coe.2 (show c.arrive c'' s ≤ c'.arrive c'' t from ?_)
    rw [← h']; exact c.arrive_relay c' c'' s

/-! ### A body with given distances at finitely many times -/

/-- Along a shortest path `γ` of length `L` there is a body that is at the distance `y i` from the start at
the time `x i`, if these data do not require the speed of signals. -/
theorem exists_body {ι : Type*} [Finite ι] {L : ℝ} (hL : 0 ≤ L) {γ : ℝ → X}
    (hγ : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |t - s|) (x y : ι → ℝ)
    (hy : ∀ i, y i ∈ Icc 0 L) (hxy : ∀ i j, i ≠ j → |y i - y j| < |x i - x j|) :
    ∃ c : Body X, ∀ i, c.pos (x i) = γ (y i) := by
  have hinj : Function.Injective x := fun i j h => by
    by_contra hne
    have := hxy i j hne
    rw [h, sub_self, abs_zero] at this
    exact this.not_ge (abs_nonneg _)
  -- one speed for all pairs
  have h1 : ∀ p : ι × ι, ∃ K : Iio (1 : NNReal), |y p.1 - y p.2| ≤ K.1 * |x p.1 - x p.2| := by
    rintro ⟨i, j⟩
    by_cases h : i = j
    · subst h; exact ⟨⟨0, by simp⟩, by simp⟩
    · have h2 := hxy i j h
      have h3 : 0 < |x i - x j| := (abs_nonneg _).trans_lt h2
      refine ⟨⟨⟨|y i - y j| / |x i - x j|, by positivity⟩, ?_⟩, ?_⟩
      · exact NNReal.coe_lt_coe.1 (show |y i - y j| / |x i - x j| < ((1 : NNReal) : ℝ) by
          rw [NNReal.coe_one]; exact (div_lt_one h3).2 h2)
      · exact (div_mul_cancel₀ _ h3.ne').ge
  choose K hK using h1
  have : Nonempty (Iio (1 : NNReal)) := ⟨⟨0, by simp⟩⟩
  obtain ⟨⟨k, hk⟩, hkK⟩ := Finite.exists_le K
  obtain ⟨g, hg, hgy⟩ := LipschitzOnWith.extend_real (f := Function.extend x y 0) (s := range x) (K := k) (by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hinj.extend_apply, hinj.extend_apply, Real.dist_eq, Real.dist_eq]
    exact (hK (i, j)).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hkK (i, j))) (abs_nonneg _)))
  have hg' : ∀ i, g (x i) = y i := fun i => (hgy ⟨i, rfl⟩).symm.trans (hinj.extend_apply ..)
  obtain ⟨A, hA⟩ := Finite.exists_le fun i => |x i|
  -- the distance, constant for large times, and between `0` and `L`
  let d : ℝ → ℝ := fun t => max 0 (min L (g (max (-A) (min A t))))
  have hd : LipschitzWith k d := by
    have h2 : LipschitzWith 1 fun t : ℝ => max (-A) (min A t) := (LipschitzWith.id.const_min A).const_max (-A)
    have h3 := ((hg.comp h2).const_min L).const_max 0
    rwa [mul_one] at h3
  have hd' : ∀ t, d t ∈ Icc 0 L := fun t => ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩
  refine ⟨⟨fun t => γ (d t), fun s t hst => ?_, ⟨-|A|, fun t ht => ?_⟩, ⟨|A|, fun t ht => ?_⟩⟩, fun i => ?_⟩
  · rw [hγ _ (hd' s) _ (hd' t)]
    have h2 := hd.dist_le_mul t s
    rw [Real.dist_eq, Real.dist_eq] at h2
    have h3 : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 hst.symm)
    have h4 : (k : ℝ) < 1 := hk
    nlinarith
  · have h2 : -|A| ≤ -A := neg_le_neg (le_abs_self A)
    simp only [d]
    rw [max_eq_left ((min_le_right A t).trans (ht.trans h2)), max_eq_left ((min_le_right A _).trans h2)]
  · have h2 : A ≤ |A| := le_abs_self A
    simp only [d]
    rw [min_eq_left (h2.trans ht), min_eq_left h2]
  · obtain ⟨h2, h3⟩ := abs_le.1 (hA i)
    simp only [d]
    rw [min_eq_right h3, max_eq_right h2, hg', min_eq_right (hy i).2, max_eq_right (hy i).1]

end PhysicalMemory
