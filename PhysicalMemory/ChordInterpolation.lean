module

public import PhysicalMemory.CoshComparison
import PhysicalMemory.GeodesicSegment
public import PhysicalMemory.CATConvex
public import PhysicalMemory.TangentModel

/-!
# Model interpolation along a shortest segment

Divide the excess over the model chord by the positive model cosine.
If the quotient has a positive maximum, take two points symmetric
around the maximizer with one at an endpoint. The midpoint inequality
forces both points to be maximizers, but the endpoint excess is zero.
-/

@[expose] public section

namespace PhysicalMemory

open Set Metric Real

variable {X : Type} [MetricSpace X]

/-- Open balls are convex in a CAT(0) space. -/
theorem CATZeroComparison.ball_convex (hcat : CATZeroComparison X) {p : X} {r : ℝ} :
    ∀ a ∈ ball p r, ∀ b ∈ ball p r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ m, Divides a b t m → m ∈ ball p r := by
  intro a ha b hb t ht m hm
  have hr : 0 ≤ r := dist_nonneg.trans (mem_ball.mp ha).le
  have h₁ := (sq_lt_sq₀ dist_nonneg hr).mpr (mem_ball.mp ha)
  have h₂ := (sq_lt_sq₀ dist_nonneg hr).mpr (mem_ball.mp hb)
  have h₃ := hcat.at_divides ht hm p
  have h₄ := sub_nonneg.mpr ht.2
  have h₅ := mul_nonneg (mul_nonneg ht.1 h₄) (sq_nonneg (dist a b))
  have h₆ : max (dist a p ^ 2) (dist b p ^ 2) < r ^ 2 := max_lt h₁ h₂
  refine mem_ball.mpr ((sq_lt_sq₀ dist_nonneg hr).mp (lt_of_le_of_lt ?_ h₆))
  linarith only [h₃, h₅, mul_le_mul_of_nonneg_left (le_max_left (dist a p ^ 2) (dist b p ^ 2)) h₄,
    mul_le_mul_of_nonneg_left (le_max_right (dist a p ^ 2) (dist b p ^ 2)) ht.1]

private theorem sn_chord_identity (k p d D a b : ℝ) :
    let B := fun x => sn k ((1-x)*D)*a + sn k (x*D)*b
    2*cs k (d*D)*B p = B (p-d) + B (p+d) := by
  dsimp only
  rw [show (1-(p-d))*D = (1-p)*D+d*D by ring, show (1-(p+d))*D = (1-p)*D-d*D by ring,
    sub_mul p d D, add_mul p d D, sn_add, sn_sub, sn_sub, sn_add]
  ring

private theorem le_sn_chord {k D : ℝ} (hD : 0 ≤ sn k D)
    (hc : ∀ x ∈ Icc (0 : ℝ) 1, 0 < cs k (x*D))
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ p d, 0 < d → p-d ∈ Icc (0 : ℝ) 1 → p+d ∈ Icc (0 : ℝ) 1 →
      2*cs k (d*D)*g p ≤ g (p-d) + g (p+d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sn k D * g t ≤ sn k ((1-t)*D)*g 0 + sn k (t*D)*g 1 := by
  by_contra! hgt
  let B (x : ℝ) := sn k ((1-x)*D)*g 0 + sn k (x*D)*g 1
  let f (x : ℝ) := sn k D * g x - B x
  let c (x : ℝ) := cs k (x*D)
  let F (x : ℝ) := f x / c x
  have hsn : Continuous (sn k) := contDiff_sn.continuous
  have hcs : Continuous (cs k) := contDiff_cs.continuous
  have hf : ContinuousOn f (Icc 0 1) := by unfold f B; fun_prop
  have hF : ContinuousOn F (Icc 0 1) := hf.div (by unfold c; fun_prop) (fun x hx => (hc x hx).ne')
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hF
  have hp' : 0 < F p := (show 0 < F t from div_pos (sub_pos.mpr hgt) (hc t ht)).trans_le (hmax ht)
  have h₀ : 0 < p := hp.1.lt_of_ne (by rintro rfl; simp [F, f, B] at hp')
  have h₁ : p < 1 := hp.2.lt_of_ne (by rintro rfl; simp [F, f, B] at hp')
  let d := min p (1-p)
  have hd : 0 < d := lt_min h₀ (sub_pos.mpr h₁)
  have hleft : p-d ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (min_le_left _ _), by linarith⟩
  have hright : p+d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [show d ≤ 1-p from min_le_right _ _]⟩
  have hB : 2*cs k (d*D)*B p = B (p-d) + B (p+d) := sn_chord_identity k p d D (g 0) (g 1)
  have hm : 2*cs k (d*D)*f p ≤ f (p-d) + f (p+d) := by
    unfold f
    linarith only [hB, mul_le_mul_of_nonneg_left (h p d hd hleft hright) hD]
  have he : 2*cs k (d*D)*c p = c (p-d) + c (p+d) := by
    unfold c
    rw [sub_mul, add_mul]
    simp only [cs_eq, vs_sub, vs_add]
    ring
  have hle (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : f x ≤ F p * c x := (div_le_iff₀ (hc x hx)).mp (hmax hx)
  have hlt : f (p-d) + f (p+d) < F p * c (p-d) + F p * c (p+d) := by
    rcases le_total p (1-p) with h | h
    · refine add_lt_add_of_lt_of_le ?_ (hle _ hright)
      have hzero : p-d = 0 := sub_eq_zero.mpr (min_eq_left h).symm
      rw [hzero, show f 0 = 0 by simp [f, B]]
      exact mul_pos hp' (hc _ (left_mem_Icc.mpr zero_le_one))
    · refine add_lt_add_of_le_of_lt (hle _ hleft) ?_
      have hone : p+d = 1 := by rw [show d = 1-p from min_eq_right h]; ring
      rw [hone, show f 1 = 0 by simp [f, B]]
      exact mul_pos hp' (hc _ (right_mem_Icc.mpr zero_le_one))
  rw [← mul_add, ← he, mul_left_comm, show F p * c p = f p from div_mul_cancel₀ _ (hc p hp).ne'] at hlt
  exact hlt.not_ge hm

/-- The segment from a to b must stay in the comparison set. The
third vertex w need not lie in the smaller set of allowed endpoints. -/
private theorem interpolate {k : ℝ} (hs : ShortestPaths X) {U : Set X} (h : ModelMidOn k U)
    {a b w m : X} (hw : w ∈ U) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hm : Divides a b t m)
    (inside : ∀ u ∈ Icc (0:ℝ) 1, ∀ x, Divides a b u x → x ∈ U)
    (hsn : 0 ≤ sn k (dist a b)) (hcs : ∀ s ∈ Icc 0 (dist a b), 0 < cs k s) :
    (-k) * (sn k (dist a b) * cs k (dist m w)) ≤
      (-k) * (sn k ((1-t)*dist a b) * cs k (dist a w) + sn k (t*dist a b) * cs k (dist b w)) := by
  obtain ⟨α, ha₀, hb₁, hmt, hα⟩ := hs.ray_dividing hm
  let γ (x : ℝ) := α (x * dist a b)
  have h₀ : γ 0 = a := by simp [γ, ha₀]
  have h₁ : γ 1 = b := by simp [γ, hb₁]
  have hx (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : x * dist a b ∈ Icc 0 (dist a b) :=
    ⟨mul_nonneg hx.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg hx.2⟩
  have hγ : UnitSegment a b γ := by
    intro x hx' y hy'
    unfold γ
    rw [hα _ (hx x hx') _ (hx y hy'), ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
  have hcont : ContinuousOn γ (Icc 0 1) :=
    hα.continuousOn.comp (continuousOn_id.mul continuousOn_const) hx
  have hmem (x : ℝ) (hx' : x ∈ Icc (0 : ℝ) 1) : γ x ∈ U :=
    inside x hx' _ (hγ.divides h₀ h₁ hx')
  let g (x : ℝ) := (-k)*cs k (dist (γ x) w)
  have hg : ContinuousOn g (Icc 0 1) := by
    have hcs : Continuous (cs k) := contDiff_cs.continuous
    unfold g
    fun_prop
  have hmid (u d : ℝ) (hd : 0 < d) (hl : u-d ∈ Icc (0 : ℝ) 1) (hu : u+d ∈ Icc (0 : ℝ) 1) :
      2*cs k (d*dist a b)*g u ≤ g (u-d) + g (u+d) := by
    have h' := h _ (hmem _ hl) _ (hmem _ hu) _ hw _ (hγ.half hl hu)
    rw [hγ _ hl _ hu, abs_of_pos (by linarith : 0 < u+d-(u-d)),
      show (u+d-(u-d))*dist a b / 2 = d*dist a b by ring,
      show (u-d+(u+d))/2 = u by ring] at h'
    unfold g
    linarith only [h']
  have hc := le_sn_chord hsn (fun x hx' => hcs _ (hx x hx')) g hg hmid ht
  unfold g at hc
  rw [h₀, h₁, show γ t = m from hmt] at hc
  linarith only [hc]

/-- Interpolate every prescribed dividing point, without uniqueness of
shortest paths. A segment with endpoints in the small ball stays inside
the ball of triple radius where the midpoint bound holds. -/
theorem ModelMidOn.chord {k : ℝ} (hs : ShortestPaths X) {p : X} {r : ℝ}
    (hr : 0 < r) (hsmall : ∀ s ∈ Icc 0 (2*r), 0 < cs k s) (hshort : Short k (2*r))
    (h : ModelMidOn k (ball p (3*r))) : ModelChordOn k (ball p r) := by
  intro a ha b hb w hw t ht m hm
  have hD : dist a b ≤ 2*r := by linarith [mem_ball.mp ha, mem_ball.mp hb, dist_triangle_right a b p]
  have hsn : 0 ≤ sn k (dist a b) := by
    rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with h₀ | h₀
    · simp [← h₀]
    exact (sn_pos (hshort.mono h₀ hD)).le
  refine interpolate hs h (ball_subset_ball (by linarith : r ≤ 3*r) hw) ht hm ?_ hsn
    (fun _ hx => hsmall _ ⟨hx.1, hx.2.trans hD⟩)
  intro u hu x hux
  rw [mem_ball]
  linarith only [mem_ball.mp ha, hD, hux.add_eq, dist_nonneg (x := x) (y := b), dist_triangle_left x p a]

theorem CoshOn.model_chord {R : ℝ} (hR : 0 < R) (hs : ShortestPaths X)
    {U : Set X} (h : CoshOn R U)
    (hc : ∀ a ∈ U, ∀ b ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ m, Divides a b t m → m ∈ U) :
    ModelChordOn (-(1/R^2)) U := by
  intro a ha b hb w hw t ht m hm
  refine interpolate hs ((coshOn_iff hR).mp h) hw ht hm (hc _ ha _ hb) ?_ ?_
  · rw [sn_hyperbolic hR]
    exact mul_nonneg hR.le (sinh_nonneg_iff.mpr (by positivity))
  · intro s _
    rw [cs_hyperbolic hR]
    exact cosh_pos _

/-- Midpoint comparison on a convex set gives hyperbolic chord comparison
at every fraction of every shortest segment in the set. -/
theorem CoshOn.chord {R : ℝ} (hR : 0 < R) (hs : ShortestPaths X)
    {U : Set X} (h : CoshOn R U)
    (hc : ∀ a ∈ U, ∀ b ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ m, Divides a b t m → m ∈ U)
    {a b w m : X} (ha : a ∈ U) (hb : b ∈ U) (hw : w ∈ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hm : Divides a b t m) :
    sinh (dist a b / R) * cosh (dist m w / R) ≤
    sinh ((1-t) * (dist a b / R)) * cosh (dist a w / R) +
    sinh (t * (dist a b / R)) * cosh (dist b w / R) := by
  have hi := h.model_chord hR hs hc a ha b hb w hw _ ht m hm
  rw [neg_neg, mul_le_mul_iff_right₀ (by positivity : 0 < 1/R^2)] at hi
  simp only [sn_hyperbolic hR, cs_hyperbolic hR, mul_div_assoc, mul_assoc, ← mul_add] at hi
  exact le_of_mul_le_mul_left hi hR

end PhysicalMemory
