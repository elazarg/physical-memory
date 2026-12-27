module

public import PhysicalMemory.Topology.Parity
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Module
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Odd maps have zeros

The Borsuk--Ulam theorem in this form: a continuous odd map from the nonzero vectors of `ℝ^(n+1)` to `ℝ^n` has a zero.

The cube `[-1, 1]^k` is mapped to the nonzero vectors of `ℝ^(n+1)` by `point`. The image of the top of a cube is that
of the smaller cube, the image of the bottom is its negative, and a side is mapped as if it had no height. If an odd
map `F` has no zero, then the largest coordinate of `F (point k x)` and its sign are labels as in `Parity.Labels`, and
Tucker's lemma contradicts the uniform continuity of `F`. -/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Parity

namespace Odd

variable {n : ℕ}

/-- This is zero on the boundary of the cube, and nowhere else in the cube. -/
def bump {k : ℕ} (x : Fin k → ℝ) : ℝ := ∏ i, (1 - x i ^ 2)

/-- The unit vector with number `k`. -/
def unit (n k : ℕ) : Fin (n + 1) → ℝ := fun i => if (i : ℕ) = k then 1 else 0

/-- The map from the cube `[-1, 1]^k` to the vectors whose coordinates after number `k` are zero. -/
noncomputable def point (n : ℕ) : (k : ℕ) → (Fin k → ℝ) → Fin (n + 1) → ℝ
  | 0, _ => unit n 0
  | k + 1, x => ((1 + x (Fin.last k)) / 2) • point n k (Fin.init x) -
      ((1 - x (Fin.last k)) / 2) • point n k (-Fin.init x) +
        (bump (Fin.init x) * (1 - x (Fin.last k) ^ 2)) • unit n (k + 1)

theorem continuous_bump {k : ℕ} : Continuous (bump : (Fin k → ℝ) → ℝ) := by unfold bump; fun_prop

theorem continuous_init {k : ℕ} : Continuous fun x : Fin (k + 1) → ℝ => (Fin.init x : Fin k → ℝ) :=
  continuous_pi fun i => continuous_apply i.castSucc

theorem continuous_point (n : ℕ) : ∀ k, Continuous (point n k)
  | 0 => continuous_const
  | k + 1 => by
    have h := continuous_point n k
    have h1 := h.comp (continuous_init (k := k))
    have h2 := h.comp (continuous_init (k := k)).neg
    have h3 := (continuous_bump (k := k)).comp continuous_init
    have h4 : Continuous fun x : Fin (k + 1) → ℝ => x (Fin.last k) := continuous_apply _
    exact ((((continuous_const.add h4).div_const 2).smul h1).sub (((continuous_const.sub h4).div_const 2).smul h2)).add
      ((h3.mul (continuous_const.sub (h4.pow 2))).smul continuous_const)

theorem eq_or_eq_neg {t : ℝ} (h : 1 - t ^ 2 = 0) : t = 1 ∨ t = -1 := by
  have h : (t - 1) * (t + 1) = 0 := by linarith
  exact (mul_eq_zero.1 h).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left

theorem bump_neg {k : ℕ} (x : Fin k → ℝ) : bump (-x) = bump x := by simp [bump]

theorem bump_succ {k : ℕ} (x : Fin (k + 1) → ℝ) : bump x = bump (Fin.init x) * (1 - x (Fin.last k) ^ 2) := by
  simp [bump, Fin.prod_univ_castSucc, Fin.init]

theorem init_neg {k : ℕ} (x : Fin (k + 1) → ℝ) : (Fin.init (-x) : Fin k → ℝ) = -Fin.init x := rfl

theorem point_top {k : ℕ} {x : Fin (k + 1) → ℝ} (h : x (Fin.last k) = 1) :
    point n (k + 1) x = point n k (Fin.init x) := by
  simp [point, h]

theorem point_bot {k : ℕ} {x : Fin (k + 1) → ℝ} (h : x (Fin.last k) = -1) :
    point n (k + 1) x = -point n k (-Fin.init x) := by
  simp [point, h]

/-- The map is odd on the boundary of the cube. -/
theorem point_neg : ∀ {k : ℕ} {x : Fin k → ℝ}, bump x = 0 → point n k (-x) = -point n k x
  | 0, x, h => by simp [bump] at h
  | k + 1, x, h => by
    rw [bump_succ, mul_eq_zero] at h
    rcases h with h | h
    · have h1 := point_neg h
      simp only [point, init_neg, neg_neg, bump_neg, h, h1, zero_mul, zero_smul, add_zero, Pi.neg_apply]
      module
    · rcases eq_or_eq_neg h with h | h
      · rw [point_top h, point_bot (by simp [h]), init_neg, neg_neg]
      · rw [point_bot h, point_top (by simp [h]), init_neg, neg_neg]

theorem point_side {k : ℕ} {x : Fin (k + 1) → ℝ} (h : bump (Fin.init x) = 0) :
    point n (k + 1) x = point n k (Fin.init x) := by
  simp only [point, point_neg h, h, zero_mul, zero_smul, add_zero]
  module

theorem point_apply_of_lt : ∀ {k : ℕ} (x : Fin k → ℝ) {i : Fin (n + 1)}, k < i → point n k x i = 0
  | 0, _, i, h => by simp [point, unit, h.ne']
  | k + 1, x, i, h => by
    simp [point, point_apply_of_lt _ (Nat.lt_of_succ_lt h), unit, h.ne']

theorem point_ne_zero : ∀ {k : ℕ} (_ : k ≤ n) (x : Fin k → ℝ), point n k x ≠ 0
  | 0, _, _ => fun h => by simpa [point, unit] using congrFun h 0
  | k + 1, hk, x => by
    by_cases h : bump x = 0
    · rw [bump_succ, mul_eq_zero] at h
      rcases h with h | h
      · rw [point_side h]; exact point_ne_zero (by omega) _
      · rcases eq_or_eq_neg h with h | h
        · rw [point_top h]; exact point_ne_zero (by omega) _
        · rw [point_bot h, neg_ne_zero]; exact point_ne_zero (by omega) _
    · intro h0
      have h1 := congrFun h0 ⟨k + 1, by omega⟩
      rw [bump_succ] at h
      simp only [point, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, unit, smul_eq_mul, ite_eq_left,
        mul_one,
        point_apply_of_lt (n := n) (i := ⟨k + 1, by omega⟩) _ (Nat.lt_succ_self k), mul_zero, sub_zero, zero_add] at h1
      exact h h1

/-- The first coordinate of the largest absolute value. -/
theorem exists_largest (hn : 0 < n) (w : Fin n → ℝ) : ∃ i, |w i| = ‖w‖ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |w i|) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨i, le_antisymm (norm_le_pi_norm w i) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j =>
    hi j (Finset.mem_univ j))⟩

/-- The number of a largest coordinate, and whether it is positive. -/
noncomputable def largest (hn : 0 < n) (w : Fin n → ℝ) : Fin n × Bool :=
  haveI : DecidablePred fun i => |w i| = ‖w‖ := Classical.decPred _
  let i := (Finset.univ.filter fun i => |w i| = ‖w‖).min' (by
    obtain ⟨i, hi⟩ := exists_largest hn w; exact ⟨i, by simpa using hi⟩)
  (i, decide (0 < w i))

theorem abs_largest (hn : 0 < n) (w : Fin n → ℝ) : |w (largest hn w).1| = ‖w‖ := by
  let _ : DecidablePred fun i => |w i| = ‖w‖ := Classical.decPred _
  exact (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter fun i => |w i| = ‖w‖) (by
    obtain ⟨i, hi⟩ := exists_largest hn w; exact ⟨i, by simpa using hi⟩))).2

theorem largest_snd (hn : 0 < n) (w : Fin n → ℝ) : (largest hn w).2 = decide (0 < w (largest hn w).1) := rfl

theorem largest_neg (hn : 0 < n) {w : Fin n → ℝ} (hw : w ≠ 0) :
    largest hn (-w) = ((largest hn w).1, !(largest hn w).2) := by
  have h1 : (largest hn (-w)).1 = (largest hn w).1 := by simp [largest]
  refine Prod.ext h1 ?_
  have h2 : w (largest hn w).1 ≠ 0 := by rw [← abs_pos, abs_largest]; exact norm_pos_iff.2 hw
  simp only [largest_snd, h1, Pi.neg_apply, Left.neg_pos_iff, ← decide_not]
  exact decide_eq_decide.2 ⟨fun h => not_lt.2 h.le, fun h => lt_of_le_of_ne (not_lt.1 h) h2⟩

/-- Vectors with opposite labels are far from each other. -/
theorem largest_eq (hn : 0 < n) {w w' : Fin n → ℝ} {m : ℝ} (hm : 0 < m) (h : m ≤ ‖w‖) (h' : m ≤ ‖w'‖)
    (hd : dist w w' < m) (h1 : (largest hn w).1 = (largest hn w').1) : (largest hn w).2 = (largest hn w').2 := by
  have h2 := abs_largest hn w
  have h3 := abs_largest hn w'
  have h4 := (dist_le_pi_dist w w' (largest hn w).1).trans_lt hd
  rw [largest_snd, largest_snd, ← h1]
  rw [← h1] at h3
  rw [Real.dist_eq, abs_lt] at h4
  refine decide_eq_decide.2 ⟨fun h5 => ?_, fun h5 => ?_⟩ <;> by_contra h6 <;>
    rw [abs_of_pos h5] at * <;> rw [abs_of_nonpos (not_lt.1 h6)] at * <;> linarith

/-- The points of the grid, scaled to the cube `[-1, 1]^k`. -/
noncomputable def scale (N : ℕ) {k : ℕ} (x : Fin k → ℤ) : Fin k → ℝ := fun i => x i / N

theorem scale_init (N : ℕ) {k : ℕ} (x : Fin k → ℤ) (s : ℤ) :
    (Fin.init (scale N (Fin.snoc x s : Fin (k + 1) → ℤ)) : Fin k → ℝ) = scale N x := by
  ext i; simp [Fin.init, scale]

theorem scale_last (N : ℕ) {k : ℕ} (x : Fin k → ℤ) (s : ℤ) :
    scale N (Fin.snoc x s : Fin (k + 1) → ℤ) (Fin.last k) = s / N := by simp [scale]

theorem scale_neg (N : ℕ) {k : ℕ} (x : Fin k → ℤ) : scale N (-x) = -scale N x := by
  ext i; simp [scale, neg_div]

/-- The labels that come from an odd map without zeros. -/
noncomputable def labels (hn : 0 < n) {N : ℕ} (hN : 0 < N) {F : (Fin (n + 1) → ℝ) → Fin n → ℝ}
    (hF : ∀ v, v ≠ 0 → F (-v) = -F v) (h0 : ∀ v, v ≠ 0 → F v ≠ 0) : Labels n N where
  label k x := largest hn (F (point n k (scale N x)))
  top {k} hk x := by
    have hN' : (N : ℝ) ≠ 0 := by positivity
    rw [point_top (by rw [scale_last, Int.cast_natCast, div_self hN']), scale_init]
  bot {k} hk x := by
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have h := point_ne_zero hk.le (scale N (-x))
    rw [point_bot (by rw [scale_last, Int.cast_neg, Int.cast_natCast, neg_div, div_self hN']), scale_init,
      ← scale_neg, hF _ h, largest_neg hn (h0 _ h)]
  side {k} hk x hx s t := by
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have h : bump (scale N x) = 0 := by
      obtain ⟨i, hi⟩ := hx
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rcases hi with hi | hi <;> simp [scale, hi, neg_div, div_self hN']
    rw [point_side (by rwa [scale_init]), point_side (by rwa [scale_init]), scale_init, scale_init]

end Odd

open PhysicalMemory.Odd in
/-- The Borsuk--Ulam theorem. A continuous odd map from the nonzero vectors of `ℝ^(n+1)` to `ℝ^n` has a zero. -/
theorem exists_zero_of_odd {n : ℕ} {F : (Fin (n + 1) → ℝ) → Fin n → ℝ} (hc : ContinuousOn F {0}ᶜ)
    (hF : ∀ v, v ≠ 0 → F (-v) = -F v) : ∃ v, v ≠ 0 ∧ F v = 0 := by
  by_contra! h0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact h0 (fun _ => 1) (fun h => one_ne_zero (congrFun h 0)) (Subsingleton.elim _ _)
  have hG : Continuous fun x => F (point n n x) := hc.comp_continuous (continuous_point n n) (point_ne_zero le_rfl)
  let K : Set (Fin n → ℝ) := Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (f := fun x => ‖F (point n n x)‖) hG.norm.continuousOn (a := 0)
    fun x _ => norm_pos_iff.2 (h0 _ (point_ne_zero le_rfl x))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hG.continuousOn) m hm
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := (one_div_pos.2 hδ).trans hN
  have hN1 : 0 < N := by exact_mod_cast hN0
  refine (labels hn hN1 hF h0).not_compatible fun x y hx hy hxy h => ?_
  have hmem : ∀ {x : Fin n → ℤ}, (∀ c, -(N : ℤ) ≤ x c ∧ x c ≤ N) → scale N x ∈ K := fun {x} hx => by
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
    rw [scale, Real.norm_eq_abs, abs_div, abs_of_pos hN0, div_le_one hN0, abs_le]
    exact ⟨by exact_mod_cast (hx i).1, by exact_mod_cast (hx i).2⟩
  refine largest_eq hn hm (hmK _ (hmem hx)) (hmK _ (hmem hy)) (hd _ (hmem hx) _ (hmem hy) ?_) h
  refine (dist_pi_lt_iff hδ).2 fun i => ?_
  rw [scale, scale, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hN0]
  calc |(x i : ℝ) - y i| / N ≤ 1 / N := by gcongr; exact_mod_cast hxy i
    _ < δ := (one_div_lt hδ hN0).1 hN

/-- A continuous map from the cube `[-1, 1]^n` to `ℝ^n` that is odd on the boundary has a zero. -/
theorem exists_zero_of_odd_boundary {n : ℕ} {G : (Fin n → ℝ) → Fin n → ℝ} (hc : ContinuousOn G (Metric.closedBall 0 1))
    (hG : ∀ x, ‖x‖ = 1 → G (-x) = -G x) : ∃ x, ‖x‖ ≤ 1 ∧ G x = 0 := by
  -- the part of a vector of norm one without its last coordinate
  let u (v : Fin (n + 1) → ℝ) : Fin n → ℝ := ‖v‖⁻¹ • Fin.init v
  have hinit : ∀ v : Fin (n + 1) → ℝ, ‖(Fin.init v : Fin n → ℝ)‖ ≤ ‖v‖ := fun v =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => norm_le_pi_norm v i.castSucc
  have hu : ∀ v, ‖u v‖ ≤ 1 := fun v => by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one_of_le₀ (hinit v) (norm_nonneg v)
  have hun : ∀ v, u (-v) = -u v := fun v => by simp only [u, norm_neg, Odd.init_neg, smul_neg]
  have hu1 : ∀ v, v ≠ 0 → v (Fin.last n) = 0 → ‖u v‖ = 1 := fun v hv h => by
    have h1 : ‖v‖ ≤ ‖(Fin.init v : Fin n → ℝ)‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [h, norm_zero]; exact norm_nonneg _
      · exact norm_le_pi_norm (Fin.init v : Fin n → ℝ) i
    rw [norm_smul, norm_inv, norm_norm, le_antisymm (hinit v) h1, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have huc : ContinuousOn u {0}ᶜ := (continuousOn_id.norm.inv₀ fun v hv => norm_ne_zero_iff.2 hv).smul
    Odd.continuous_init.continuousOn
  have hlast : Continuous fun v : Fin (n + 1) → ℝ => v (Fin.last n) := continuous_apply _
  let F (v : Fin (n + 1) → ℝ) : Fin n → ℝ := if 0 ≤ v (Fin.last n) then G (u v) else -G (-u v)
  obtain ⟨v, hv, h⟩ := exists_zero_of_odd (F := F) (by
    refine ContinuousOn.if (fun v hv => ?_) ?_ ?_
    · have h1 : v (Fin.last n) = 0 := (frontier_le_subset_eq continuous_const hlast hv.2).symm
      rw [hG _ (hu1 v hv.1 h1), neg_neg]
    · exact (hc.comp huc fun v _ => mem_closedBall_zero_iff.2 (hu v)).mono inter_subset_left
    · exact ((hc.comp huc.neg fun v _ => mem_closedBall_zero_iff.2 ((norm_neg _).trans_le (hu v))).neg).mono
        inter_subset_left) fun v hv => by
    simp only [F, Pi.neg_apply, hun, neg_neg, neg_nonneg]
    rcases lt_trichotomy (v (Fin.last n)) 0 with h | h | h
    · rw [ite_eq_left h.le, ite_eq_right h.not_ge, neg_neg]
    · rw [ite_eq_left h.le, ite_eq_left h.ge, hG _ (hu1 v hv h)]
    · rw [ite_eq_right h.not_ge, ite_eq_left h.le]
  by_cases h1 : 0 ≤ v (Fin.last n)
  · exact ⟨u v, hu v, by simpa [F, h1] using h⟩
  · exact ⟨-u v, (norm_neg _).trans_le (hu v), by simpa [F, h1] using h⟩

end PhysicalMemory
