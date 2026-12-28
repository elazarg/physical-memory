module

public import PhysicalMemory.PositiveSectionPath

/-!
# From squared distances to the three relevant coefficients

At horizontal scale ε and height ε³, the corrections to length have
orders ε⁵ and K ε⁷. After squaring, the curvature term and the excess
over the flat metric both first occur at order ε⁸.
-/

@[expose] public section

namespace PhysicalMemory.Seventeen.Path

open Filter Topology

/-- The three coefficient identities obtained by squaring the proposed
length. They involve only the two paths, independently of K and ε. -/
def Coefficients (p q : Path) (l a b : ℝ) : Prop :=
  p.x ≠ 0 ∧ 0 < l ∧
  (p.x - q.x)^2 = l^2 ∧
  2*(p.x - q.x)*(p.u - q.u) + (p.h - q.h)^2 = 2*l*a ∧
  2*(p.x - q.x)*(p.v - q.v) + 2*(p.h - q.h)*(p.w - q.w) -
    (p.x*q.h - p.h*q.x)^2/3 = 2*l*b

private noncomputable def remainder (p q : Path) (K l a b : ℝ) (f : ℝ → ℝ) (ε : ℝ) : ℝ :=
  2*K*((p.x - q.x)*(p.v - q.v) + (p.h - q.h)*(p.w - q.w) - l*b) +
  ε^2 * ((p.u - q.u + K*ε^2*(p.v - q.v))^2 + (K*(p.w - q.w))^2 - (a + b*K*ε^2)^2) +
  (p.along K ε * q.height K ε - p.height K ε * q.along K ε)^2 * f ε

variable {p q : Path} {K l a b : ℝ} {f : ℝ → ℝ}

private theorem identity (h : Coefficients p q l a b) (K ε : ℝ) (f : ℝ → ℝ) :
    PlaneCoord.sq (p.point K ε - q.point K ε) +
      ε^8 * (p.along K ε * q.height K ε - p.height K ε * q.along K ε)^2 * f ε -
      (l*ε + a*ε^5 + b*(K*ε^7))^2 =
    ε^8 * remainder p q K l a b f ε := by
  obtain ⟨-, -, h₂, h₆, -⟩ := h
  simp only [PlaneCoord.sq, point, Prod.fst_sub, Prod.snd_sub, remainder, along, height]
  linear_combination ε^2 * h₂ + ε^6 * h₆

private theorem small (h : Coefficients p q l a b) (hk : 0 < K)
    (hf : ContinuousAt f 0) (hf₀ : f 0 = -K/3) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), |remainder p q K l a b f ε| < l*K/200 := by
  have cont : ContinuousAt (remainder p q K l a b f) 0 := by
    unfold remainder along height
    fun_prop
  have eq : remainder p q K l a b f 0 = 0 := by
    simp [remainder, along, height, hf₀]
    linear_combination K * h.2.2.2.2
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  apply cont.abs.eventually_lt continuousAt_const
  simp only [eq, abs_zero]
  exact div_pos (mul_pos h.2.1 hk) (by norm_num)

private theorem main_term (hl : 0 < l) (a b K : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), l/2 * ε < l*ε + a*ε^5 + b*(K*ε^7) := by
  have hc : ContinuousAt (fun ε : ℝ => l + a*ε^4 + b*K*ε^6) 0 := by fun_prop
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), l/2 < l + a*ε^4 + b*K*ε^6 :=
    continuousAt_const.eventually_lt hc (by simp; linarith)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε he hp
  have he' := mul_lt_mul_of_pos_right he (show 0 < ε from hp)
  linarith only [he']

theorem estimate {X : Type} [MetricSpace X] {F : PlaneCoord → X}
    (h : Coefficients p q l a b) (hk : 0 < K)
    (hf : ContinuousAt f 0) (hf₀ : f 0 = -K/3)
    (hex : ∀ᶠ ε in 𝓝[>] (0 : ℝ), excess F (p.point K ε, q.point K ε) =
      ε^8 * (p.along K ε * q.height K ε - p.height K ε * q.along K ε)^2 * f ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), |dist (F (p.point K ε)) (F (q.point K ε)) -
      (l*ε + a*ε^5 + b*(K*ε^7))| < K*ε^7/100 := by
  filter_upwards [small h hk hf hf₀, main_term h.2.1 a b K, hex, self_mem_nhdsWithin]
    with ε hs hm he hp
  have pos : 0 < ε := hp
  let d := dist (F (p.point K ε)) (F (q.point K ε))
  let t := l*ε + a*ε^5 + b*(K*ε^7)
  have eq : d^2 - t^2 = ε^8 * remainder p q K l a b f ε := by
    rw [← identity h K ε f, ← he]
    simp only [excess, d, t]
    ring
  have hd : l/2*ε < d + t := hm.trans_le (le_add_of_nonneg_left dist_nonneg)
  have hl := h.2.1
  have hdt : 0 < d + t := (by positivity : 0 < l/2*ε).trans hd
  apply lt_of_mul_lt_mul_right _ hdt.le
  calc
    |d-t| * (d+t) = |d^2 - t^2| := by rw [sq_sub_sq, abs_mul, abs_of_pos hdt, mul_comm]
    _ = ε^8 * |remainder p q K l a b f ε| := by rw [eq, abs_mul, abs_of_pos (by positivity)]
    _ < ε^8 * (l*K/200) := mul_lt_mul_of_pos_left hs (by positivity)
    _ = K*ε^7/100 * (l/2*ε) := by ring
    _ < K*ε^7/100 * (d+t) := mul_lt_mul_of_pos_left hd (by positivity)

end PhysicalMemory.Seventeen.Path
