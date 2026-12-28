module

public import PhysicalMemory.ClockShift
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.LinearCombination

/-!
# A rigid apparatus in a steady wind

In a medium moving with velocity v, a unit-speed signal covers the displacement
r in time t exactly when ‖r - t • v‖ = t. We verify this equation, including
uniqueness, and transport arbitrary programs to positions at rest as in
`notes/MOTION.md`. There is no dimension or completeness assumption.
-/

@[expose] public section

noncomputable section

namespace PhysicalMemory.Steady

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : V)

def gamma : ℝ := (Real.sqrt (1 - ‖v‖^2))⁻¹

def coeff : ℝ := gamma v ^ 2 / (gamma v + 1)

/-- Stretch by γ along the wind and leave orthogonal directions unchanged. -/
def stretch : V →ₗ[ℝ] V where
  toFun p := p + (coeff v * inner ℝ v p) • v
  map_add' p q := by rw [inner_add_right, mul_add, add_smul]; abel
  map_smul' c p := by
    rw [real_inner_smul_right, RingHom.id_apply, smul_add, smul_smul, mul_left_comm]

def place (p : V) : V := gamma v • stretch v p
def offset (p : V) : ℝ := gamma v ^ 2 * inner ℝ v p

/-- In windy coordinates, subtract the change in offset from the travel
time between the two transformed positions. -/
def delays : Delays V where
  delay p q := dist (place v p) (place v q) - offset v q + offset v p
  self p := by simp
  triangle p q r := by linarith [dist_triangle (place v p) (place v q) (place v r)]

variable {v} (hv : ‖v‖ < 1)
include hv

omit [InnerProductSpace ℝ V] in
theorem gamma_pos : 0 < gamma v :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg v]))

omit [InnerProductSpace ℝ V] in
private theorem gamma_sq : gamma v ^ 2 * (1 - ‖v‖^2) = 1 := by
  have h : 0 < 1 - ‖v‖^2 := by nlinarith [norm_nonneg v]
  rw [gamma, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

omit [InnerProductSpace ℝ V] in
private theorem coeff_eq : coeff v * ‖v‖^2 = gamma v - 1 := by
  have hg := gamma_pos hv
  unfold coeff
  rw [div_mul_eq_mul_div, div_eq_iff (by linarith : gamma v + 1 ≠ 0)]
  linarith [gamma_sq hv]

theorem parallel : stretch v v = gamma v • v := by
  change v + (coeff v * inner ℝ v v) • v = _
  rw [real_inner_self_eq_norm_sq, coeff_eq hv, sub_smul, one_smul, add_sub_cancel]

omit hv in
theorem perpendicular {p : V} (hp : inner ℝ v p = 0) : stretch v p = p := by
  change p + (coeff v * inner ℝ v p) • v = p
  simp [hp]

theorem place_surjective : Function.Surjective (place v) := by
  intro q
  let p := (gamma v)⁻¹ • q
  refine ⟨p - (coeff v * inner ℝ v p / gamma v) • v, ?_⟩
  rw [place, map_sub, map_smul _ _ v, parallel hv, smul_smul, div_mul_cancel₀ _ (gamma_pos hv).ne']
  change gamma v • (p + (coeff v * inner ℝ v p) • v - (coeff v * inner ℝ v p) • v) = q
  rw [add_sub_cancel_right]
  exact smul_inv_smul₀ (gamma_pos hv).ne' q

theorem stretch_sq (r : V) :
    ‖stretch v r‖^2 = ‖r‖^2 + gamma v ^ 2 * (inner ℝ v r)^2 := by
  have h : coeff v * (gamma v + 1) = gamma v ^ 2 :=
    div_mul_cancel₀ _ (by linarith [gamma_pos hv])
  change ‖r + (coeff v * inner ℝ v r) • v‖^2 = _
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm v r, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  linear_combination (coeff v * (inner ℝ v r)^2) * coeff_eq hv + (inner ℝ v r)^2 * h

theorem formula (a b : V) :
    delays v a b = gamma v * ‖stretch v (b-a)‖ - gamma v ^ 2 * inner ℝ v (b-a) := by
  change dist (place v a) (place v b) - offset v b + offset v a = _
  rw [dist_comm, dist_eq_norm, place, place, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (gamma_pos hv), inner_sub_right]
  unfold offset
  ring

private theorem signal (a b : V) : ‖(b-a) - delays v a b • v‖ = delays v a b := by
  let t := delays v a b
  let r := b - a
  have hf : t + gamma v ^ 2 * inner ℝ v r = gamma v * ‖stretch v r‖ := by
    unfold t r
    rw [formula hv, sub_add_cancel]
  have hsq : (t + gamma v ^ 2 * inner ℝ v r)^2 =
      gamma v ^ 2 * (‖r‖^2 + gamma v ^ 2 * (inner ℝ v r)^2) := by
    rw [hf, mul_pow, stretch_sq hv]
  have ht : 0 ≤ t := by
    by_contra! hn
    have h0 := mul_nonneg (gamma_pos hv).le (norm_nonneg (stretch v r))
    have hl : (t + gamma v ^ 2 * inner ℝ v r)^2 < (gamma v ^ 2 * inner ℝ v r)^2 := by
      exact (sq_lt_sq₀ (by linarith) (by linarith)).2 (by linarith)
    nlinarith [mul_nonneg (sq_nonneg (gamma v)) (sq_nonneg ‖r‖)]
  change ‖r - t • v‖ = t
  apply (sq_eq_sq₀ (norm_nonneg _) ht).1
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v r, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  apply mul_left_cancel₀ (pow_ne_zero 2 (gamma_pos hv).ne')
  linear_combination -hsq - t^2 * gamma_sq hv

/-- The table really gives the signal travel times for speed one in the medium. -/
theorem signal_iff (a b : V) (t : ℝ) : ‖(b-a) - t • v‖ = t ↔ delays v a b = t := by
  refine ⟨fun ht => ?_, fun he => he ▸ signal hv a b⟩
  have h := abs_norm_sub_norm_le ((b-a) - delays v a b • v) ((b-a) - t • v)
  rw [signal hv, ht, sub_sub_sub_cancel_left, ← sub_smul, norm_smul, Real.norm_eq_abs,
    abs_sub_comm t] at h
  by_contra hn
  nlinarith [abs_pos.mpr (sub_ne_zero.mpr hn)]

omit hv in
/-- Every read, final value and landing order survives the change to still air. -/
theorem transport {P : Program} (E : Execution P (delays v).world) :
    ∃ F : Execution P (World.rest V), F.line = place v ∘ E.line ∧ F.regLine = place v ∘ E.regLine ∧
      (∀ i, F.issue i = E.issue i + offset v (E.line (P.thread i))) ∧ E.Agrees F := by
  obtain ⟨F, hl, hr, ht, ha⟩ := Delays.transport (D' := Delays.metric V) (place v) (offset v)
    one_pos (by intro p q; simp [Delays.metric, delays]; ring) E
  exact ⟨F, hl, hr, by simpa using ht, ha⟩

/-- With free placement no program distinguishes steady motion from rest. -/
theorem possible_iff (P : Program) (w : P.Op → ℕ) :
    Possible (delays v).world P w ↔ Possible (World.rest V) P w :=
  Delays.possible_iff (D := delays v) (D' := Delays.metric V) (place v) (offset v)
    one_pos (place_surjective hv) (by intro p q; simp [Delays.metric, delays]; ring) P w

end PhysicalMemory.Steady
