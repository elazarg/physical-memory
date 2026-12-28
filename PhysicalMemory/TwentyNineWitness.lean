module

public import PhysicalMemory.TwentyNineProgram
public import PhysicalMemory.IntegerSchedule
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Twenty-nine operations on a tripod and in the hyperbolic plane

For the read-value test in `notes/ORDERS.md` one schedule suffices for the
entire range of distances. In units of one tick the radii are 24, 32, 48.
Each distance between endpoints can fall short of the sum of their radii
by up to one tick. Place x, y, z with A, B, C respectively.
-/

@[expose] public section

namespace PhysicalMemory.TwentyNine

private def lower : Fin 3 → Fin 4 → ℕ :=
  ![![24,0,55,71], ![32,55,0,79], ![48,71,79,0]]

private def upper : Fin 3 → Fin 4 → ℕ :=
  ![![24,0,56,72], ![32,56,0,80], ![48,72,80,0]]

private def ticks : Fin 29 → ℕ :=
  ![75,76,126,127,128,131,168,169,194,195,
    18,69,74,75,184,185,251,252,253,318,
    0,1,100,101,102,201,237,238,241]

variable {X : Type} [MetricSpace X] [Nonempty X]

omit [Nonempty X] in
private theorem table (o A B C : X) {s : ℝ}
    (hA : dist A o = 3*s) (hB : dist B o = 4*s) (hC : dist C o = 6*s)
    (hAB : 55*s ≤ 8*dist A B) (hBC : 79*s ≤ 8*dist B C) (hCA : 71*s ≤ 8*dist C A) :
    ∀ i r, (lower i r : ℝ) * (s/8) ≤ dist (![A,B,C] i) (![o,A,B,C] r) ∧
      dist (![A,B,C] i) (![o,A,B,C] r) ≤ (upper i r : ℝ) * (s/8) := by
  have h₁ := dist_triangle A o B
  have h₂ := dist_triangle B o C
  have h₃ := dist_triangle C o A
  rw [dist_comm o B] at h₁
  rw [dist_comm o C] at h₂
  rw [dist_comm o A] at h₃
  intro i r
  fin_cases i <;> fin_cases r <;>
    norm_num [lower, upper, dist_comm B A, dist_comm C B, dist_comm A C] <;>
    constructor <;> linarith

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1500000 in
private theorem valid : IntegerSchedule.Valid program lower upper ticks values := by
  unfold IntegerSchedule.Valid ReadsValue Program.Before
  decide +kernel

/-- The fixed placement works uniformly as long as no pair of the three
branches gains more than an eighth of the scale via a shortcut. -/
theorem robust (o A B C : X) {s : ℝ} (hs : 0 < s)
    (hA : dist A o = 3*s) (hB : dist B o = 4*s) (hC : dist C o = 6*s)
    (hAB : 55*s ≤ 8*dist A B) (hBC : 79*s ≤ 8*dist B C) (hCA : 71*s ≤ 8*dist C A) :
    ∃ E : Execution program (World.rest X),
      E.line = ![A,B,C] ∧ E.regLine = ![o,A,B,C] ∧ E.Produces values :=
  IntegerSchedule.at_sites program lower upper ticks values valid ![A,B,C] ![o,A,B,C]
    (show 0 < s/8 by positivity) (table o A B C hA hB hC hAB hBC hCA)

/-- An isometric tripod with these arm lengths works at every scale. -/
theorem branch (o A B C : X) {s : ℝ} (hs : 0 < s)
    (hA : dist A o = 3*s) (hB : dist B o = 4*s) (hC : dist C o = 6*s)
    (hAB : dist A B = 7*s) (hBC : dist B C = 10*s) (hCA : dist C A = 9*s) :
    Possible (World.rest X) program values := by
  obtain ⟨E, _, _, hr⟩ := robust o A B C hs hA hB hC (by linarith) (by linarith) (by linarith)
  exact ⟨E, hr⟩

open Real
open scoped UpperHalfPlane

/-- Parameterize two perpendicular hyperbolic lines through i, by arc length. -/
private noncomputable def vertical (t : ℝ) : ℍ := ⟨⟨0, exp t⟩, exp_pos t⟩
private noncomputable def arc (t : ℝ) : ℍ :=
  ⟨⟨sinh t / cosh t, 1 / cosh t⟩, one_div_pos.mpr (cosh_pos t)⟩

private theorem dist_vertical (t u : ℝ) : dist (vertical t) (vertical u) = |t-u| := by
  rw [UpperHalfPlane.dist_of_re_eq (by rfl), Real.dist_eq]
  change |log (exp t) - log (exp u)| = _
  rw [log_exp, log_exp]

private theorem cosh_cross (t u : ℝ) :
    cosh (dist (vertical t) (arc u)) = cosh |t| * cosh u := by
  rw [UpperHalfPlane.cosh_dist', cosh_abs, cosh_eq t, exp_neg]
  change ((0 - sinh u / cosh u)^2 + exp t ^ 2 + (1 / cosh u)^2) /
    (2 * exp t * (1 / cosh u)) = _
  have hc : cosh u ≠ 0 := (cosh_pos u).ne'
  have ht : exp t ≠ 0 := (exp_pos t).ne'
  field_simp
  rw [zero_mul, zero_sub, neg_sq, sinh_sq]
  ring

private theorem dist_arc (u : ℝ) (hu : 0 ≤ u) : dist (arc u) (vertical 0) = u := by
  rw [dist_comm]
  apply cosh_strictMonoOn.injOn (show 0 ≤ _ from dist_nonneg) hu
  rw [cosh_cross, abs_zero, cosh_zero, one_mul]

/-- The route through i exceeds the direct distance by at most four.
The coarse bound suffices since the configuration can be made large. -/
private theorem cross_bound (t u : ℝ) : |t| + u ≤ dist (vertical t) (arc u) + 4 := by
  let d := dist (vertical t) (arc u)
  have hd : 0 ≤ d := dist_nonneg
  have lo (x : ℝ) : exp x ≤ 2 * cosh x := by rw [cosh_eq]; linarith [exp_pos (-x)]
  have hi : cosh d ≤ exp d := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (show -d ≤ d by linarith)]
  apply exp_le_exp.mp
  rw [exp_add, exp_add]
  calc
    exp |t| * exp u ≤ (2 * cosh |t|) * (2 * cosh u) :=
      mul_le_mul (lo _) (lo _) (exp_pos _).le (by positivity)
    _ = cosh d * 4 := by unfold d; rw [cosh_cross]; ring
    _ ≤ exp d * exp 4 := mul_le_mul hi (by linarith [add_one_le_exp 4]) (by norm_num) (exp_pos _).le

/-- The hyperbolic plane with its intrinsic metric. Put A and B on the
two sides of i on the vertical line. Put C on the perpendicular semicircle. -/
theorem hyperbolic : Possible (World.rest ℍ) program values := by
  obtain ⟨E, _, _, hr⟩ := robust (vertical 0) (vertical 96) (vertical (-128)) (arc 192)
    (s := 32) (by norm_num) (by norm_num [dist_vertical]) (by norm_num [dist_vertical])
    (by rw [dist_arc _ (by norm_num)]; norm_num) (by norm_num [dist_vertical])
    (by have h := cross_bound (-128) 192; norm_num at h; linarith)
    (by rw [dist_comm]; have h := cross_bound 96 192; norm_num at h; linarith)
  exact ⟨E, hr⟩

end PhysicalMemory.TwentyNine
