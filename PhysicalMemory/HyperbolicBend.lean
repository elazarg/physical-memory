module

public import PhysicalMemory.Bend
public import PhysicalMemory.Free
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The bend test in the hyperbolic plane and on a tripod

Take O, B, C on the vertical line at signed distances 0, 2396s, −1199s.
Choose A at distance 600s from O and height exp(570s). Then the leading
exponents in twice the hyperbolic cosine of AB and AC are 1826s and
1799s respectively. The estimates are uniform for s ≥ 10.
-/

@[expose] public section

namespace PhysicalMemory.Bend

open Real
open scoped UpperHalfPlane

private noncomputable def axis (t : ℝ) : ℍ := ⟨⟨0, exp t⟩, exp_pos t⟩

private noncomputable def side (a h : ℝ) : ℍ :=
  ⟨⟨√((exp a - exp h) * (exp h - exp (-a))), exp h⟩, exp_pos h⟩

private theorem vertical (t u : ℝ) : dist (axis t) (axis u) = |t-u| := by
  rw [UpperHalfPlane.dist_of_re_eq (by rfl), Real.dist_eq]
  change |log (exp t) - log (exp u)| = _
  rw [log_exp, log_exp]

private theorem cross {a h : ℝ} (hh : -a ≤ h) (ha : h ≤ a) (y : ℝ) :
    2 * cosh (dist (side a h) (axis y)) =
      exp (a-y) + exp (-a-y) - exp (-h-y) + exp (y-h) := by
  rw [UpperHalfPlane.cosh_dist']
  change 2 * (((√((exp a - exp h) * (exp h - exp (-a))) - 0)^2 + exp h ^ 2 + exp y ^ 2) /
    (2 * exp h * exp y)) = _
  rw [sub_zero, sq_sqrt (mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr ha))
    (sub_nonneg.mpr (exp_le_exp.mpr hh)))]
  simp only [exp_sub, exp_neg]
  field_simp
  ring

private theorem radius {a h : ℝ} (hh : -a ≤ h) (ha : h ≤ a) :
    dist (side a h) (axis 0) = a := by
  apply cosh_strictMonoOn.injOn (show 0 ≤ _ from dist_nonneg) (show 0 ≤ a by linarith)
  have h := cross hh ha 0
  simp only [sub_zero, zero_sub] at h
  rw [cosh_eq a]
  linarith only [h]

private theorem triple {a b : ℝ} (h : a+2 < b) : 3 * exp a < exp b := by
  have he : 3 ≤ exp 2 := by linarith only [add_one_le_exp 2]
  calc
    _ ≤ exp 2 * exp a := mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ = exp (2+a) := (exp_add _ _).symm
    _ < exp b := exp_lt_exp.mpr (by linarith)

private theorem upper {s : ℝ} (hs : 10 ≤ s) :
    dist (side (600*s) (570*s)) (axis (2396*s)) < 1860*s := by
  have hd := cross (a := 600*s) (h := 570*s) (by linarith) (by linarith) (2396*s)
  apply lt_of_not_ge
  intro h
  have hc := cosh_strictMonoOn.monotoneOn (show 0 ≤ 1860*s by linarith)
    (show 0 ≤ _ from dist_nonneg) h
  rw [cosh_eq (1860*s)] at hc
  linarith only [hc, hd, triple (show (2396*s-570*s)+2 < 1860*s by linarith),
    exp_le_exp.mpr (show 600*s-2396*s ≤ 2396*s-570*s by linarith),
    exp_le_exp.mpr (show -(600*s)-2396*s ≤ 2396*s-570*s by linarith),
    exp_pos (-(570*s)-2396*s), exp_pos (-(1860*s))]

private theorem lower {s : ℝ} (hs : 10 ≤ s) :
    3*(1199*s)/2 < dist (side (600*s) (570*s)) (axis (-(1199*s))) := by
  have hd := cross (a := 600*s) (h := 570*s) (by linarith) (by linarith) (-(1199*s))
  apply lt_of_not_ge
  intro h
  have hc := cosh_strictMonoOn.monotoneOn (show 0 ≤ _ from dist_nonneg)
    (show 0 ≤ 3*(1199*s)/2 by linarith) h
  rw [cosh_eq (3*(1199*s)/2)] at hc
  linarith only [hc, hd, triple (show 3*(1199*s)/2 + 2 < 600*s- -(1199*s) by linarith),
    exp_le_exp.mpr (show -(3*(1199*s)/2) ≤ 3*(1199*s)/2 by linarith),
    exp_le_exp.mpr (show -(570*s)- -(1199*s) ≤ 3*(1199*s)/2 by linarith),
    exp_pos (-(600*s)- -(1199*s)), exp_pos (-(1199*s)-570*s)]

/-- Realize the schedule's three strict comparisons with small excesses
on the hyperbolic upper half-plane, at every scale t ≥ 6000. -/
theorem hyperbolic_placement {s : ℝ} (hs : 10 ≤ s) :
    ∃ o A B C : ℍ, Placement o A B C (600*s) (1/100) := by
  let o := axis 0
  let A := side (600*s) (570*s)
  let B := axis (2396*s)
  let C := axis (-(1199*s))
  have hA : dist A o = 600*s := radius (by linarith) (by linarith)
  have hB : dist B o = 2396*s := by
    rw [vertical, sub_zero, abs_of_pos (by linarith)]
  have hC : dist C o = 1199*s := by
    rw [vertical, sub_zero, abs_neg, abs_of_pos (by linarith)]
  have hBC : dist B C = 3595*s := by
    rw [vertical, abs_of_pos (by linarith)]
    ring
  have hAB : 1826*s ≤ dist A B := by
    have h := UpperHalfPlane.dist_log_im_le A B
    rw [Real.dist_eq] at h
    change |log (exp (570*s)) - log (exp (2396*s))| ≤ _ at h
    rw [log_exp, log_exp, abs_of_neg (by linarith)] at h
    linarith
  refine ⟨o,A,B,C,by linarith,by norm_num,le_rfl,hA,by linarith,by linarith,?_,?_,?_⟩
  · constructor <;> linarith [upper hs]
  · constructor <;> linarith
  · rw [dist_comm C A]
    constructor <;> linarith [lower hs, dist_triangle_right A C o]

variable {X : Type} [MetricSpace X]

private theorem cut (paths : ShortestPaths X) (p a : X) (r : ℝ)
    (hr : 0 ≤ r) (ha : r ≤ dist p a) :
    ∃ A, dist p A = r ∧ dist A a = dist p a - r := by
  obtain ⟨γ,h₀,h₁,hγ⟩ := paths p a
  have h := hγ 0 ⟨le_rfl,dist_nonneg⟩ r ⟨hr,ha⟩
  have h' := hγ r ⟨hr,ha⟩ (dist p a) ⟨dist_nonneg,le_rfl⟩
  rw [h₀,sub_zero,abs_of_nonneg hr] at h
  rw [h₁,abs_of_nonneg (sub_nonneg.mpr ha)] at h'
  exact ⟨γ r,h,h'⟩

private theorem arms {p a b A B : X} (h : dist a b = dist p a + dist p b)
    (ha : dist A a = dist p a - dist p A) (hb : dist B b = dist p b - dist p B) :
    dist A B = dist p A + dist p B := by
  apply le_antisymm (dist_triangle_left A B p)
  linarith [dist_triangle a A b, dist_triangle A B b, dist_comm a A]

/-- On a nondegenerate tripod choose arbitrarily short subsegments.
O is on the C arm, 585s from the branch point. The lengths of the
A, B, C arms used are 15s, 1811s, 1784s. -/
theorem branch_placement (paths : ShortestPaths X) {p a b c : X}
    (ha : p ≠ a) (hb : p ≠ b) (hc : p ≠ c)
    (hab : dist a b = dist p a + dist p b) (hbc : dist b c = dist p b + dist p c)
    (hca : dist c a = dist p c + dist p a) {ε : ℝ} (hε : 0 < ε) :
    ∃ (o A B C : X) (t : ℝ), t < ε ∧ Placement o A B C t (1/100) := by
  let m := min ε (min (dist p a) (min (dist p b) (dist p c)))
  have hm : 0 < m := lt_min hε (lt_min (dist_pos.mpr ha)
    (lt_min (dist_pos.mpr hb) (dist_pos.mpr hc)))
  let s := m/2000
  have hs : 0 < s := by unfold s; positivity
  have h : m ≤ ε ∧ m ≤ dist p a ∧ m ≤ dist p b ∧ m ≤ dist p c := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff]
  obtain ⟨A,a₁,a₂⟩ := cut paths p a (15*s) (by linarith) (by unfold s; linarith [h.2.1])
  obtain ⟨B,b₁,b₂⟩ := cut paths p b (1811*s) (by linarith) (by unfold s; linarith [h.2.2.1])
  obtain ⟨C,c₁,c₂⟩ := cut paths p c (1784*s) (by linarith) (by unfold s; linarith [h.2.2.2])
  obtain ⟨o,o₁,o₂⟩ := cut paths p C (585*s) (by linarith) (by linarith)
  rw [← a₁] at a₂
  rw [← b₁] at b₂
  rw [← c₁] at c₂
  have hAB := arms hab a₂ b₂
  have hBC := arms hbc b₂ c₂
  have hCA := arms hca c₂ a₂
  have hOC : dist o C = dist p C - dist p o := by rw [o₁, o₂]
  have hOA := arms hCA hOC (A := o) (B := A) (by simp)
  have hBO := arms hBC (A := B) (by simp) hOC
  rw [dist_comm o A] at hOA
  rw [dist_comm o C] at o₂
  refine ⟨o,A,B,C,600*s,by unfold s; linarith [h.1],by linarith,by norm_num,le_rfl,
    by linarith,by linarith,by linarith,?_,?_,?_⟩ <;> constructor <;> linarith

/-- The 55 operations admit the all-ones read outcome with all parts
at rest in the hyperbolic upper half-plane. -/
theorem hyperbolic : Possible (World.rest ℍ) program values := by
  obtain ⟨o,A,B,C,h⟩ := hyperbolic_placement (s := 10) le_rfl
  exact h.possible

/-- The same read outcome occurs at rest in any shortest-path space
containing a nondegenerate tripod. -/
theorem branch [Nonempty X] (paths : ShortestPaths X) {p a b c : X}
    (ha : p ≠ a) (hb : p ≠ b) (hc : p ≠ c)
    (hab : dist a b = dist p a + dist p b) (hbc : dist b c = dist p b + dist p c)
    (hca : dist c a = dist p c + dist p a) :
    Possible (World.rest X) program values := by
  obtain ⟨o,A,B,C,t,_,h⟩ := branch_placement paths ha hb hc hab hbc hca one_pos
  exact h.possible

end PhysicalMemory.Bend
