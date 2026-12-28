module

public import PhysicalMemory.Turning
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Signals between stations on a rotating unit circle

Stations are labelled by their initial angles. At time t, the station
labelled p is at angle p − ωt. A signal travels on a straight chord in
the plane with speed one. The bound |ω| < 1 keeps every station slower.
-/

@[expose] public section

noncomputable section

namespace PhysicalMemory.RotatingSquare

open Real

def chord (θ : ℝ) : ℝ := 2 * |sin (θ/2)|

theorem chord_zero : chord 0 = 0 := by simp [chord]
theorem chord_neg (x : ℝ) : chord (-x) = chord x := by simp [chord, neg_div]
theorem chord_period (x : ℝ) : chord (x + 2*π) = chord x := by
  unfold chord
  rw [show (x+2*π)/2 = x/2 + π by ring, sin_add_pi, abs_neg]

theorem chord_add (x y : ℝ) : chord (x+y) ≤ chord x + chord y := by
  unfold chord
  rw [add_div, sin_add]
  have h := abs_add_le (sin (x/2) * cos (y/2)) (cos (x/2) * sin (y/2))
  rw [abs_mul, abs_mul] at h
  nlinarith [abs_cos_le_one (x/2), abs_cos_le_one (y/2), abs_nonneg (sin (x/2)), abs_nonneg (sin (y/2))]

theorem chord_le (x : ℝ) : chord x ≤ |x| := by
  have h : |sin (x/2)| ≤ |x/2| := abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  unfold chord; linarith

/-- A flight of duration t closes the initial angular separation θ by ωt.
The difference between elapsed time and required distance strictly increases. -/
def margin (ω θ t : ℝ) : ℝ := t - chord (θ - ω*t)

variable {ω : ℝ} (hw : |ω| < 1)

include hw in
theorem increasing (θ : ℝ) : StrictMono (margin ω θ) := by
  intro t u h
  have hc := chord_add (θ-ω*t) (ω*(t-u))
  rw [show θ-ω*t + ω*(t-u) = θ-ω*u by ring] at hc
  have hs := chord_le (ω*(t-u))
  rw [abs_mul, abs_of_neg (sub_neg.mpr h)] at hs
  unfold margin
  nlinarith

theorem flight_exists (ω θ : ℝ) : ∃ t ∈ Set.Icc (0:ℝ) 2, margin ω θ t = 0 := by
  have hc : Continuous (margin ω θ) := by unfold margin chord; fun_prop
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2) hc.continuousOn
  constructor
  · unfold margin chord
    linarith [abs_nonneg (sin ((θ-ω*0)/2))]
  · unfold margin chord
    linarith [abs_sin_le_one ((θ-ω*2)/2)]

def flight (ω θ : ℝ) : ℝ := (flight_exists ω θ).choose

theorem flight_bounds (ω θ : ℝ) : flight ω θ ∈ Set.Icc (0:ℝ) 2 :=
  (flight_exists ω θ).choose_spec.1

theorem flight_eq (ω θ : ℝ) : flight ω θ = chord (θ - ω * flight ω θ) :=
  sub_eq_zero.mp (flight_exists ω θ).choose_spec.2

include hw

theorem flight_iff (θ t : ℝ) : flight ω θ = t ↔ t = chord (θ - ω*t) := by
  constructor
  · rintro rfl; exact flight_eq _ _
  · intro he
    apply (increasing hw θ).injective
    exact (flight_exists ω θ).choose_spec.2.trans (sub_eq_zero.mpr he).symm

theorem flight_period (θ : ℝ) : flight ω (θ+2*π) = flight ω θ := by
  apply (flight_iff hw _ _).2
  rw [show θ+2*π - ω*flight ω θ = θ-ω*flight ω θ + 2*π by ring, chord_period]
  exact flight_eq _ _

theorem flight_add (θ φ : ℝ) : flight ω (θ+φ) ≤ flight ω θ + flight ω φ := by
  apply (increasing hw (θ+φ)).le_iff_le.mp
  have eq : margin ω (θ+φ) (flight ω (θ+φ)) = 0 := (flight_exists _ _).choose_spec.2
  rw [eq, margin, sub_nonneg, show θ+φ-ω*(flight ω θ+flight ω φ) =
    (θ-ω*flight ω θ)+(φ-ω*flight ω φ) by ring]
  exact (chord_add _ _).trans (add_le_add (flight_eq _ _).ge (flight_eq _ _).ge)

/-- The same travel time applies to any emission time, since the relative
angle between the emission and reception positions is q − p − ωt. -/
def delays {ω : ℝ} (hw : |ω| < 1) : Delays ℝ where
  delay p q := flight ω (q-p)
  self p := by
    apply (flight_iff hw _ _).2
    simp [chord_zero]
  triangle p q r := by
    rw [show r-p = q-p+(r-q) by ring]
    exact flight_add hw _ _

omit hw in
private theorem chord_sq (θ : ℝ) : chord θ ^ 2 = 2 - 2*cos θ := by
  rw [chord, mul_pow, sq_abs]
  have e := cos_two_mul (θ/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  linarith [sin_sq_add_cos_sq (θ/2)]

def position (ω p t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[cos (p-ω*t), sin (p-ω*t)]

/-- Check the travel time against the actual positions at emission and reception. -/
theorem signal_iff (p q s t : ℝ) : delays hw p q = t ↔
    dist (position ω p s) (position ω q (s+t)) = t := by
  have h : dist (position ω p s) (position ω q (s+t)) = chord (q-p-ω*t) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_eq_sq
      (by positivity) (by unfold chord; positivity), chord_sq]
    simp [position, Real.dist_eq, sq_abs]
    rw [show q-p-ω*t = (q-ω*(s+t)) - (p-ω*s) by ring, cos_sub (q-ω*(s+t)) (p-ω*s)]
    nlinarith [sin_sq_add_cos_sq (p-ω*s), sin_sq_add_cos_sq (q-ω*(s+t))]
  rw [h]
  exact (flight_iff hw (q-p) t).trans eq_comm

private theorem faster (hp : 0 < ω) : flight ω (π/2) < flight ω (-(π/2)) := by
  let t := flight ω (π/2)
  have ht : t = chord (π/2-ω*t) := flight_eq _ _
  have h0 : 0 < t := by
    refine lt_of_le_of_ne (flight_bounds _ _).1 ?_
    intro he
    change 0 = t at he
    rw [← he, mul_zero, sub_zero, chord, show π/2/2 = π/4 by ring, sin_pi_div_four] at ht
    exact (by positivity : 0 < 2 * |√2/2|).ne ht
  have hθ : 0 < ω*t := mul_pos hp h0
  have hπ : ω*t < π := by
    have hlo : ω < 1 := (le_abs_self _).trans_lt hw
    have hhi : t ≤ 2 := (flight_bounds _ _).2
    nlinarith [pi_gt_three]
  have hc : chord (π/2-ω*t) < chord (-(π/2)-ω*t) := by
    apply (sq_lt_sq₀ (by unfold chord; positivity) (by unfold chord; positivity)).1
    rw [chord_sq, chord_sq, cos_sub, cos_sub, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
    linarith [sin_pos_of_pos_of_lt_pi hθ hπ]
  apply (increasing hw (-(π/2))).lt_iff_lt.mp
  have hm : margin ω (-(π/2)) (flight ω (-(π/2))) = 0 := (flight_exists _ _).choose_spec.2
  rw [hm, margin]
  exact sub_neg.mpr (ht.trans_lt hc)

theorem faster_iff : flight ω (π/2) < flight ω (-(π/2)) ↔ 0 < ω := by
  refine ⟨fun h => ?_, faster hw⟩
  have rev (θ : ℝ) : flight (-ω) θ = flight ω (-θ) := by
    apply (flight_iff (show |-ω| < 1 by simpa using hw) _ _).2
    rw [← chord_neg, show -(θ - -ω * flight ω (-θ)) = -θ - ω * flight ω (-θ) by ring]
    exact flight_eq _ _
  rcases lt_trichotomy ω 0 with hn | he | hp
  · have h' := faster (show |-ω| < 1 by simpa using hw) (neg_pos.mpr hn)
    rw [rev, rev, neg_neg] at h'
    exact False.elim (h.asymm h')
  · subst ω
    have h' := rev (π/2)
    rw [neg_zero] at h'
    exact False.elim (h.ne h')
  · exact hp

/-- The two comparisons coincide on the square. The gap must be strictly
less than one sixth of the difference of the round times. -/
theorem timed_iff {h : ℝ} (hh : 0 ≤ h) :
    Turning.Fits (delays hw) 0 π (π/2) (3*π/2) h ↔
    6*h < 4*flight ω (-(π/2)) - 4*flight ω (π/2) := by
  rw [Turning.fits_iff _ _ _ _ _ hh]
  simp only [delays, zero_sub, sub_zero, show π/2-π = -(π/2) by ring,
    show 3*π/2-π = π/2 by ring, show π-3*π/2 = -(π/2) by ring, show π-π/2 = π/2 by ring]
  have h₁ : flight ω (3*π/2) = flight ω (-(π/2)) := by
    rw [show 3*π/2 = -(π/2)+2*π by ring, flight_period hw]
  have h₂ : flight ω (-(3*π/2)) = flight ω (π/2) := by
    rw [← flight_period hw (-(3*π/2)), show -(3*π/2)+2*π = π/2 by ring]
  rw [h₁, h₂]
  constructor
  · rintro ⟨h, _⟩; linarith
  · intro h; constructor <;> linarith

theorem turning_iff : Turning.Fits (delays hw) 0 π (π/2) (3*π/2) 0 ↔ 0 < ω := by
  rw [timed_iff hw le_rfl, ← faster_iff hw]
  constructor <;> intro h <;> linarith

end PhysicalMemory.RotatingSquare
