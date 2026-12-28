module

public import PhysicalMemory.LocalCAT

/-!
# From local midpoint inequalities to triangle comparison

On a shortest path, subtract the square of the distance travelled from
the squared distance to a fixed third vertex. Local midpoint convexity
of this difference suffices for the comparison along the entire path.
-/

@[expose] public section

namespace PhysicalMemory

open Set Metric

/-- A continuous function with local midpoint convexity lies below its chord.
A positive excess above the chord would persist after subtracting a small
concave quadratic, giving an interior maximum despite strict midpoint convexity. -/
theorem le_chord_of_local_midpoints (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |x-t| < ε → |y-t| < ε → g ((x+y)/2) ≤ (g x+g y)/2)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g t ≤ (1-t)*g 0 + t*g 1 := by
  by_contra! hgt
  let ε := g t - ((1-t)*g 0 + t*g 1)
  have hε : 0 < ε := sub_pos.mpr hgt
  let f (x : ℝ) := g x - ((1-x)*g 0 + x*g 1) - ε*x*(1-x)
  have hf : ContinuousOn f (Icc 0 1) := by unfold f; fun_prop
  have hpos : 0 < f t := by
    rw [show f t = ε * ((t-1/2)^2 + 3/4) by unfold f ε; ring]
    positivity
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hf
  have hp' : 0 < f p := hpos.trans_le (hmax ht)
  have h₀ : 0 < p := hp.1.lt_of_ne (by rintro rfl; simp [f] at hp')
  have h₁ : p < 1 := hp.2.lt_of_ne (by rintro rfl; simp [f] at hp')
  obtain ⟨δ,hδ,hm⟩ := h p hp
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min h₀ (lt_min (sub_pos.mpr h₁) hδ))
  obtain ⟨hd₀,hd₁,hdδ⟩ := show d < p ∧ d < 1-p ∧ d < δ by simpa using hd'
  have hl : p-d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hr : p+d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmid := hm _ hl _ hr (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith)
  rw [show (p-d+(p+d))/2 = p by ring] at hmid
  have hleft : f (p-d) ≤ f p := hmax hl
  have hright : f (p+d) ≤ f p := hmax hr
  unfold f at hleft hright
  linarith only [hleft, hright, hmid, mul_pos hε (sq_pos_of_pos hd)]

variable {X : Type} [MetricSpace X]

/-- Constant speed on the unit interval, with total length d(a,b). -/
def UnitSegment (a b : X) (γ : ℝ → X) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |t-s| * dist a b

variable {a b z : X} {γ : ℝ → X}

theorem UnitSegment.divides (h : UnitSegment a b γ) (h₀ : γ 0 = a) (h₁ : γ 1 = b)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Divides a b t (γ t) := by
  have hl := h 0 ⟨le_rfl,zero_le_one⟩ t ht
  have hr := h t ht 1 ⟨zero_le_one,le_rfl⟩
  rw [h₀, sub_zero, abs_of_nonneg ht.1] at hl
  rw [h₁, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hr
  exact ⟨hl,hr⟩

theorem UnitSegment.half_mem {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (s+t)/2 ∈ Icc (0 : ℝ) 1 := by
  constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]

theorem UnitSegment.half (h : UnitSegment a b γ) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Divides (γ s) (γ t) (1/2) (γ ((s+t)/2)) := by
  have hm := UnitSegment.half_mem hs ht
  unfold Divides
  rw [h _ hs _ hm, h _ hm _ ht, h _ hs _ ht,
    show (s+t)/2 - s = (t-s)/2 by ring, show t - (s+t)/2 = (t-s)/2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor <;> ring

/-- Parameterize a shortest path on the unit interval. The endpoints may coincide. -/
theorem ShortestPaths.unit_path (hs : ShortestPaths X) (a b : X) :
    ∃ p : ℝ → X, p 0 = a ∧ p 1 = b ∧ ContinuousOn p (Icc 0 1) ∧ UnitSegment a b p := by
  obtain ⟨γ,h₀,h₁,hγ⟩ := hs a b
  let p (x : ℝ) := γ (x * dist a b)
  have hmem (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : x * dist a b ∈ Icc 0 (dist a b) :=
    ⟨mul_nonneg hx.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg hx.2⟩
  have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      dist (p x) (p y) = |y-x| * dist a b := by
    rw [show dist (p x) (p y) = _ from hγ _ (hmem x hx) _ (hmem y hy),
      ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
  refine ⟨p, by simp [p,h₀], by simp [p,h₁], ?_, hp⟩
  refine LipschitzOnWith.continuousOn (K := ⟨dist a b, dist_nonneg⟩)
    (.of_dist_le_mul fun x hx y hy => ?_)
  rw [hp x hx y hy, Real.dist_eq, abs_sub_comm, mul_comm]
  exact le_rfl

/-- It suffices to compare all nearby midpoint pairs for each fixed
third vertex. The radius can depend on both the vertex and the centre. -/
theorem catZeroComparison_of_local_midpoints (hs : ShortestPaths X)
    (h : ∀ z p : X, ∃ r > 0, ∀ a ∈ ball p r, ∀ b ∈ ball p r, ∀ m, Divides a b (1/2) m →
      4*dist m z ^ 2 + dist a b ^ 2 ≤ 2*dist a z ^ 2 + 2*dist b z ^ 2) :
    CATZeroComparison X := by
  intro a b t ht ht'
  obtain ⟨p,h₀,h₁,hc,hp⟩ := hs.unit_path a b
  refine ⟨p t, fun z => ?_⟩
  let g (s : ℝ) := dist (p s) z ^ 2 - s^2 * dist a b ^ 2
  have hg : ContinuousOn g (Icc 0 1) := by unfold g; fun_prop
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |x-s| < ε → |y-s| < ε → g ((x+y)/2) ≤ (g x+g y)/2 := by
    intro s hs
    obtain ⟨r,hr,hl⟩ := h z (p s)
    obtain ⟨ε,hε,hnear⟩ := Metric.continuousWithinAt_iff.mp (hc s hs) r hr
    refine ⟨ε,hε,fun x hx y hy hxs hys => ?_⟩
    have hx' : p x ∈ ball (p s) r := hnear hx (by rwa [Real.dist_eq])
    have hy' : p y ∈ ball (p s) r := hnear hy (by rwa [Real.dist_eq])
    have hl' := hl _ hx' _ hy' _ (hp.half hx hy)
    rw [hp _ hx _ hy, mul_pow, sq_abs] at hl'
    unfold g
    linarith only [hl']
  have ht'' := le_chord_of_local_midpoints g hg hm t ⟨ht,ht'⟩
  simp only [g,h₀,h₁] at ht''
  linarith only [ht'']

end PhysicalMemory
