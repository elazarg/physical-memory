module

public import PhysicalMemory.Geometry.Wave
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Symmetries of a plane wave

The null lines of the order of a plane wave minimize the form divided by the difference of the times. The minimizers
depend linearly on their ends. This gives solutions `β` of the Jacobi equation with their momenta `p`, and translations
along them that preserve the function `S` of the wave. Only the axioms of the order and the regularity of the form are
used.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Module

theorem eq_zero_of_quadratic {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * b) : a = 0 := by
  by_contra k
  have hb : 0 ≤ b := by linarith [h 1, h (-1)]
  have h1 := h (-a / (b + 1))
  have h2 : 0 < b + 1 := by linarith
  have h3 : -a / (b + 1) * a + (-a / (b + 1)) ^ 2 * b = -(a ^ 2 / (b + 1) ^ 2) := by field_simp; ring
  rw [h3] at h1
  have h4 : 0 < a ^ 2 / (b + 1) ^ 2 := by positivity
  linarith

namespace WaveForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : WaveForm F)

/-- Twice the polar form. -/
def pol (v v' : ℝ) (w x : F × F) : ℝ := m.form v v' w x + m.form v v' x w

theorem form_add (v v' : ℝ) (w x : F × F) (t : ℝ) : m.form v v' (w + t • x) (w + t • x) =
    m.form v v' w w + (t * m.pol v v' w x + t ^ 2 * m.form v v' x x) := by
  simp only [pol, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring

theorem pol_add_right (v v' : ℝ) (w x y : F × F) : m.pol v v' w (x + y) = m.pol v v' w x + m.pol v v' w y := by
  simp only [pol, map_add, add_apply]; ring

theorem pol_add_left (v v' : ℝ) (w x y : F × F) : m.pol v v' (x + y) w = m.pol v v' x w + m.pol v v' y w := by
  simp only [pol, map_add, add_apply]; ring

theorem pol_smul_right (v v' t : ℝ) (w x : F × F) : m.pol v v' w (t • x) = t * m.pol v v' w x := by
  simp only [pol, map_smul, smul_apply, smul_eq_mul]; ring

theorem pol_smul_left (v v' t : ℝ) (w x : F × F) : m.pol v v' (t • w) x = t * m.pol v v' w x := by
  simp only [pol, map_smul, smul_apply, smul_eq_mul]; ring

/-- The least change of the coordinate `u`. -/
noncomputable def cost (v v' : ℝ) (z z' : F) : ℝ := m.form v v' (z, z') (z, z') / (v' - v)

variable {m}

theorem le_iff_cost {P Q : ℝ × ℝ × F} (h : P.2.1 < Q.2.1) : m.Le P Q ↔ m.cost P.2.1 Q.2.1 P.2.2 Q.2.2 ≤ Q.1 - P.1 := by
  have h1 := sub_pos.2 h
  rw [cost, div_le_iff₀ h1]
  refine ⟨fun k => by have := k.2.1; simp only [sep] at this; linarith, fun k => ⟨h.le, ?_, fun e => absurd e h.ne⟩⟩
  simp only [sep]; linarith

/-- The form of a displacement of one point is positive. -/
theorem form_left_pos {a v : ℝ} (h0 : a ∈ m.dom) (hv : v ∈ m.dom) {x : F} (hx : x ≠ 0) :
    0 < m.form a v (0, x) (0, x) := by
  have k := (abs_le.1 (m.near a h0 v hv (0, x))).1
  have : 0 < ‖x‖ := norm_pos_iff.2 hx
  simp only [zero_sub, norm_neg, norm_zero] at k
  nlinarith

theorem form_right_pos {v b : ℝ} (hv : v ∈ m.dom) (h1 : b ∈ m.dom) {x : F} (hx : x ≠ 0) :
    0 < m.form v b (x, 0) (x, 0) := by
  have k := (abs_le.1 (m.near v hv b h1 (x, 0))).1
  have : 0 < ‖x‖ := norm_pos_iff.2 hx
  simp only [sub_zero, norm_zero] at k
  nlinarith

/-- The two ends are coupled. -/
theorem eq_zero_of_pol {a v : ℝ} (h0 : a ∈ m.dom) (hv : v ∈ m.dom) {z : F}
    (h : m.pol a v (z, 0) (0, z) = 0) : z = 0 := by
  have k1 := m.form_add a v (z, 0) (0, z) 1
  rw [one_smul, h, Prod.mk_add_mk, add_zero, zero_add] at k1
  have k2 := (abs_le.1 (m.near a h0 v hv (z, z))).2
  have k3 := (abs_le.1 (m.near a h0 v hv (z, 0))).1
  have k4 := (abs_le.1 (m.near a h0 v hv (0, z))).1
  simp only [sub_self, norm_zero, sub_zero, zero_sub, norm_neg] at k2 k3 k4
  have : ‖z‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))

variable (hm : m.IsOrder) {v₀ v v' v₁ : ℝ} (h0 : v₀ ∈ m.dom) (hv : v ∈ m.dom) (h1 : v₁ ∈ m.dom)
include hm h0 hv h1

theorem cost_le (h : v₀ < v) (h' : v < v₁) (z₀ z z₁ : F) :
    m.cost v₀ v₁ z₀ z₁ ≤ m.cost v₀ v z₀ z + m.cost v v₁ z z₁ := by
  let P : ℝ × ℝ × F := (0, v₀, z₀)
  let Q : ℝ × ℝ × F := (m.cost v₀ v z₀ z, v, z)
  let R : ℝ × ℝ × F := (m.cost v₀ v z₀ z + m.cost v v₁ z z₁, v₁, z₁)
  have k1 : m.Le P Q := (le_iff_cost h).2 (by simp [P, Q])
  have k2 : m.Le Q R := (le_iff_cost h').2 (by simp [Q, R])
  have k3 := (le_iff_cost (P := P) (Q := R) (h.trans h')).1 (hm.trans P Q R h0 hv h1 k1 k2)
  simpa [P, R] using k3

theorem exists_cost_eq (h : v₀ < v) (h' : v < v₁) (z₀ z₁ : F) :
    ∃ z, m.cost v₀ v₁ z₀ z₁ = m.cost v₀ v z₀ z + m.cost v v₁ z z₁ := by
  let P : ℝ × ℝ × F := (0, v₀, z₀)
  let Q : ℝ × ℝ × F := (m.cost v₀ v₁ z₀ z₁, v₁, z₁)
  have k1 : m.Le P Q := (le_iff_cost (h.trans h')).2 (by simp [P, Q])
  obtain ⟨R, hR, k2, k3⟩ := hm.between P Q h0 h1 k1 v ⟨h.le, h'.le⟩
  have k4 := (le_iff_cost (by rw [hR]; exact h)).1 k2
  have k5 := (le_iff_cost (by rw [hR]; exact h')).1 k3
  rw [hR] at k4 k5
  refine ⟨R.2.2, le_antisymm (cost_le hm h0 hv h1 h h' _ _ _) ?_⟩
  simp only [P, Q] at k4 k5
  linarith

omit hm h0 hv h1 in
/-- The point `z` at the time `v` is critical for the sum of the costs. -/
def Critical (m : WaveForm F) (v₀ v v₁ : ℝ) (z₀ z z₁ : F) : Prop :=
  ∀ x : F, m.pol v₀ v (z₀, z) (0, x) / (v - v₀) + m.pol v v₁ (z, z₁) (x, 0) / (v₁ - v) = 0

theorem critical_iff (h : v₀ < v) (h' : v < v₁) (z₀ z z₁ : F) :
    Critical m v₀ v v₁ z₀ z z₁ ↔ m.cost v₀ v₁ z₀ z₁ = m.cost v₀ v z₀ z + m.cost v v₁ z z₁ := by
  have d0 := sub_pos.2 h
  have d1 := sub_pos.2 h'
  have expand : ∀ (z x : F) (t : ℝ), m.cost v₀ v z₀ (z + t • x) + m.cost v v₁ (z + t • x) z₁ =
      m.cost v₀ v z₀ z + m.cost v v₁ z z₁ +
      (t * (m.pol v₀ v (z₀, z) (0, x) / (v - v₀) + m.pol v v₁ (z, z₁) (x, 0) / (v₁ - v)) +
        t ^ 2 * (m.form v₀ v (0, x) (0, x) / (v - v₀) + m.form v v₁ (x, 0) (x, 0) / (v₁ - v))) := fun z x t => by
    have e1 : (z₀, z + t • x) = (z₀, z) + t • ((0 : F), x) := by simp
    have e2 : (z + t • x, z₁) = (z, z₁) + t • (x, (0 : F)) := by simp
    simp only [cost]
    rw [e1, e2, form_add, form_add]; ring
  constructor
  · intro hc
    obtain ⟨y, hy⟩ := exists_cost_eq hm h0 hv h1 h h' z₀ z₁
    have k1 := expand z (y - z) 1
    rw [hc (y - z), one_smul, add_sub_cancel, ← hy] at k1
    refine le_antisymm (cost_le hm h0 hv h1 h h' _ _ _) ?_
    have k2 : 0 ≤ m.form v₀ v (0, y - z) (0, y - z) / (v - v₀) + m.form v v₁ (y - z, 0) (y - z, 0) / (v₁ - v) := by
      by_cases hx : y - z = 0
      · simp only [hx, Prod.mk_zero_zero, map_zero, zero_div, add_zero, le_refl]
      · exact add_nonneg (div_nonneg (form_left_pos h0 hv hx).le d0.le) (div_nonneg (form_right_pos hv h1 hx).le d1.le)
    linarith
  · intro he x
    refine eq_zero_of_quadratic (b := m.form v₀ v (0, x) (0, x) / (v - v₀) + m.form v v₁ (x, 0) (x, 0) / (v₁ - v))
      fun t => ?_
    have k1 := cost_le hm h0 hv h1 h h' z₀ (z + t • x) z₁
    rw [expand, he] at k1
    linarith

omit hm in
theorem Critical.unique (h : v₀ < v) (h' : v < v₁) {z₀ z z' z₁ : F} (k : Critical m v₀ v v₁ z₀ z z₁)
    (k' : Critical m v₀ v v₁ z₀ z' z₁) : z = z' := by
  by_contra hne
  have hx : z - z' ≠ 0 := sub_ne_zero.2 hne
  have k1 := k (z - z')
  have k2 := k' (z - z')
  have e1 : ((z₀, z) : F × F) = (z₀, z') + (0, z - z') := by simp
  have e2 : ((z, z₁) : F × F) = (z', z₁) + (z - z', 0) := by simp
  rw [e1, e2, pol_add_left, pol_add_left] at k1
  have p1 := div_pos (form_left_pos h0 hv hx) (sub_pos.2 h)
  have p2 := div_pos (form_right_pos hv h1 hx) (sub_pos.2 h')
  have k3 : (m.pol v₀ v (0, z - z') (0, z - z')) / (v - v₀) + (m.pol v v₁ (z - z', 0) (z - z', 0)) / (v₁ - v) = 0 := by
    rw [add_div, add_div] at k1; linarith
  simp only [pol] at k3
  rw [add_div, add_div] at k3
  linarith

/-- The momentum of a minimizer. -/
theorem Critical.pol_eq (hv' : v' ∈ m.dom) (h : v₀ < v) (hvv : v < v') (h' : v' < v₁) {z₀ z z' z₁ : F}
    (k : Critical m v₀ v v₁ z₀ z z₁) (k' : Critical m v₀ v' v₁ z₀ z' z₁) (x x' : F) :
    m.pol v v' (z, z') (x, x') = (v' - v) * (m.pol v₀ v' (z₀, z') (0, x') / (v' - v₀) -
      m.pol v₀ v (z₀, z) (0, x) / (v - v₀)) := by
  -- the point at the time `v` on a minimizer to `z'`
  obtain ⟨y, hy⟩ := exists_cost_eq hm h0 hv hv' h hvv z₀ z'
  have e1 := (critical_iff hm h0 hv' h1 (h.trans hvv) h' _ _ _).1 k'
  have e2 : m.cost v₀ v₁ z₀ z₁ = m.cost v₀ v z₀ y + m.cost v v₁ y z₁ := by
    refine le_antisymm (cost_le hm h0 hv h1 h (hvv.trans h') _ _ _) ?_
    have := cost_le hm hv hv' h1 hvv h' y z' z₁
    linarith
  obtain rfl : y = z := Critical.unique h0 hv h1 h (hvv.trans h')
    ((critical_iff hm h0 hv h1 h (hvv.trans h') _ _ _).2 e2) k
  have d0 := sub_pos.2 h
  have d1 := sub_pos.2 hvv
  have d2 := sub_pos.2 (h.trans hvv)
  have key := eq_zero_of_quadratic (a := m.pol v₀ v (z₀, y) (0, x) / (v - v₀) + m.pol v v' (y, z') (x, x') / (v' - v) -
      m.pol v₀ v' (z₀, z') (0, x') / (v' - v₀))
    (b := m.form v₀ v (0, x) (0, x) / (v - v₀) + m.form v v' (x, x') (x, x') / (v' - v) -
      m.form v₀ v' (0, x') (0, x') / (v' - v₀)) fun t => by
    have k1 := cost_le hm h0 hv hv' h hvv z₀ (y + t • x) (z' + t • x')
    have a1 : (z₀, y + t • x) = (z₀, y) + t • ((0 : F), x) := by simp
    have a2 : (y + t • x, z' + t • x') = (y, z') + t • (x, x') := by simp
    have a3 : (z₀, z' + t • x') = (z₀, z') + t • ((0 : F), x') := by simp
    simp only [cost] at k1 hy
    rw [a1, a2, a3, form_add, form_add, form_add] at k1
    have k2 : ∀ a b c d : ℝ, (a + (t * b + t ^ 2 * c)) / d = a / d + (t * (b / d) + t ^ 2 * (c / d)) :=
      fun a b c d => by ring
    rw [k2, k2, k2] at k1
    linarith
  have h3 : m.pol v v' (y, z') (x, x') / (v' - v) = m.pol v₀ v' (z₀, z') (0, x') / (v' - v₀) -
      m.pol v₀ v (z₀, y) (0, x) / (v - v₀) := by linarith
  rw [div_eq_iff d1.ne'] at h3
  rw [h3]; ring

end WaveForm

end PhysicalMemory
