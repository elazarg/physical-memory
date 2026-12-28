module

public import PhysicalMemory.Count
public import PhysicalMemory.Free
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# No bound on the programs for closed manifolds

Corollary 7.5 of the memory paper. The flat tori of width `1` and height `a ≥ 1` have different shapes. To see
this from the distances alone, we use the least distance of two points with more than one midpoint, which is
`1 / 2`, and the diameter.
-/

@[expose] public section

namespace PhysicalMemory

/-- The torus `ℝ² / (ℤ × aℤ)` with its flat metric. -/
abbrev FlatTorus (a : ℝ) : Type := WithLp 2 (AddCircle (1 : ℝ) × AddCircle a)

/-- A point of a circle has a representative whose absolute value is the distance from `0`. -/
theorem AddCircle.exists_coe_eq_abs {p : ℝ} (x : AddCircle p) : ∃ r : ℝ, (r : AddCircle p) = x ∧ |r| = ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with | H x =>
  refine ⟨x - round (p⁻¹ * x) * p, ?_, (AddCircle.norm_eq p).symm⟩
  rw [← zsmul_eq_mul, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]

theorem AddCircle.norm_coe_of_le {p r : ℝ} (hp : 1 ≤ p) (h : |r| ≤ 1 / 2) : ‖(r : AddCircle p)‖ = |r| :=
  (AddCircle.norm_coe_eq_abs_iff p (by linarith)).2 (by rw [abs_of_pos (by linarith : 0 < p)]; linarith)

namespace FlatTorus

variable {a b : ℝ}

theorem norm_sq (x : FlatTorus a) : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x

/-- Points near `0` add up like vectors of the plane. -/
theorem eq_of_norm_add (ha : 1 ≤ a) {u w : FlatTorus a} {d : ℝ} (hd : d < 1 / 4) (hu : ‖u‖ = d) (hw : ‖w‖ = d)
    (h : ‖u + w‖ = 2 * d) : ∃ r s : ℝ, u.fst = r ∧ u.snd = s ∧ |r| < 1 / 4 ∧ |s| < 1 / 4 ∧
      (u + w).fst = (2 * r : ℝ) ∧ (u + w).snd = (2 * s : ℝ) := by
  obtain ⟨r, hr, hr'⟩ := AddCircle.exists_coe_eq_abs u.fst
  obtain ⟨s, hs, hs'⟩ := AddCircle.exists_coe_eq_abs u.snd
  obtain ⟨r2, hr2, hr2'⟩ := AddCircle.exists_coe_eq_abs w.fst
  obtain ⟨s2, hs2, hs2'⟩ := AddCircle.exists_coe_eq_abs w.snd
  have hd0 : 0 ≤ d := hu ▸ norm_nonneg u
  have h1 := norm_sq u
  have h2 := norm_sq w
  have h3 := norm_sq (u + w)
  rw [hu, ← hr', ← hs', sq_abs, sq_abs] at h1
  rw [hw, ← hr2', ← hs2', sq_abs, sq_abs] at h2
  have b1 : |r| ≤ d := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg s]) hd0
  have b2 : |s| ≤ d := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg r]) hd0
  have b3 : |r2| ≤ d := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg s2]) hd0
  have b4 : |s2| ≤ d := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg r2]) hd0
  have e1 : (u + w).fst = ((r + r2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_add, hr, hr2]; rfl
  have e2 : (u + w).snd = ((s + s2 : ℝ) : AddCircle a) := by
    rw [AddCircle.coe_add, hs, hs2]; rfl
  rw [h, e1, e2, AddCircle.norm_coe_of_le le_rfl ((abs_add_le _ _).trans (by linarith)),
    AddCircle.norm_coe_of_le ha ((abs_add_le _ _).trans (by linarith)), sq_abs, sq_abs] at h3
  -- the parallelogram law
  have h4 : (r - r2) ^ 2 + (s - s2) ^ 2 = 0 := by nlinarith
  have h5 : r2 = r := by nlinarith [sq_nonneg (r - r2), sq_nonneg (s - s2)]
  have h6 : s2 = s := by nlinarith [sq_nonneg (r - r2), sq_nonneg (s - s2)]
  exact ⟨r, s, hr.symm, hs.symm, b1.trans_lt hd, b2.trans_lt hd, by rw [e1, h5, two_mul], by rw [e2, h6, two_mul]⟩

theorem coe_eq_of_two_mul {p r s : ℝ} (hp : 1 ≤ p) (hr : |r| < 1 / 4) (hs : |s| < 1 / 4)
    (h : ((2 * r : ℝ) : AddCircle p) = (2 * s : ℝ)) : r = s := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff p).1
    (show ((2 * r - 2 * s : ℝ) : AddCircle p) = 0 by rw [AddCircle.coe_sub, h, sub_self])
  rw [zsmul_eq_mul] at hn
  have h2 := abs_lt.1 hr
  have h3 := abs_lt.1 hs
  have h4 : n = 0 := by
    by_contra h0
    have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h6 : |(n : ℝ) * p| < 1 := by rw [hn, abs_lt]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by linarith : 0 < p)] at h6
    nlinarith
  rw [h4, Int.cast_zero, zero_mul] at hn
  linarith

/-- Points at a distance less than `1 / 2` have at most one midpoint. -/
theorem midpoint_unique (ha : 1 ≤ a) {x y m m' : FlatTorus a} {d : ℝ} (hd : d < 1 / 4) (h : dist x y = 2 * d)
    (h1 : dist x m = d) (h2 : dist m y = d) (h1' : dist x m' = d) (h2' : dist m' y = d) : m = m' := by
  have key : ∀ {m}, dist x m = d → dist m y = d → ∃ r s : ℝ, m = x + WithLp.toLp 2 ((r : AddCircle (1 : ℝ)),
      (s : AddCircle a)) ∧ |r| < 1 / 4 ∧ |s| < 1 / 4 ∧
      (y - x).fst = (2 * r : ℝ) ∧ (y - x).snd = (2 * s : ℝ) := by
    intro m h1 h2
    rw [dist_comm, dist_eq_norm] at h1 h2
    obtain ⟨r, s, e1, e2, b1, b2, e3, e4⟩ := eq_of_norm_add ha hd h1 h2
      (by rw [← h, dist_comm, dist_eq_norm]; congr 1; abel)
    have e : m - x + (y - m) = y - x := by abel
    rw [e] at e3 e4
    refine ⟨r, s, ?_, b1, b2, e3, e4⟩
    rw [← e1, ← e2]
    exact (add_sub_cancel x m).symm
  obtain ⟨r, s, rfl, b1, b2, e1, e2⟩ := key h1 h2
  obtain ⟨r', s', rfl, b1', b2', e1', e2'⟩ := key h1' h2'
  rw [coe_eq_of_two_mul le_rfl b1 b1' (e1.symm.trans e1'), coe_eq_of_two_mul ha b2 b2' (e2.symm.trans e2')]

theorem norm_toLp (r : ℝ) (h : |r| ≤ 1 / 2) :
    ‖(WithLp.toLp 2 ((r : AddCircle (1 : ℝ)), (0 : AddCircle a)) : FlatTorus a)‖ = |r| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ((norm_sq _).trans ?_)
  change ‖(r : AddCircle (1 : ℝ))‖ ^ 2 + ‖(0 : AddCircle a)‖ ^ 2 = _
  rw [AddCircle.norm_coe_of_le le_rfl h, norm_zero]; ring

/-- The scale of a map between two of these tori is at least `1`. -/
theorem one_le_scale (hb : 1 ≤ b) {c : ℝ} (f : FlatTorus a ≃ FlatTorus b)
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) : 1 ≤ c := by
  by_contra hlt
  -- the midpoints `± 1 / 4` of `0` and `1 / 2 = - 1 / 2`
  let P (r : ℝ) : FlatTorus a := WithLp.toLp 2 ((r : AddCircle (1 : ℝ)), (0 : AddCircle a))
  have hP : ∀ r s, |r - s| ≤ 1 / 2 → dist (P r) (P s) = |r - s| := fun r s h => by
    rw [dist_eq_norm, ← norm_toLp (a := a) _ h]
    simp only [P, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero, AddCircle.coe_sub]
  have hper : P (-(1 / 2)) = P (1 / 2) := by
    have h : ((-(1 / 2) : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨-1, by norm_num⟩
    simp only [P, h]
  have hd : ∀ {r s t : ℝ}, |r - s| = t → t ≤ 1 / 2 → dist (f (P r)) (f (P s)) = c * t := fun h h' => by
    rw [hf, hP _ _ (h.trans_le h'), h]
  have h1 := f.injective (midpoint_unique hb (d := c * (1 / 4)) (by linarith)
    ((hd (r := 0) (s := 1 / 2) (t := 1 / 2) (by norm_num [abs_of_pos]) le_rfl).trans (by ring))
    (hd (r := 0) (s := 1 / 4) (by norm_num [abs_of_pos]) (by norm_num))
    (hd (r := 1 / 4) (s := 1 / 2) (by norm_num [abs_of_pos]) (by norm_num))
    (hd (r := 0) (s := -(1 / 4)) (by norm_num [abs_of_pos]) (by norm_num))
    (hper ▸ hd (r := -(1 / 4)) (s := -(1 / 2)) (by norm_num [abs_of_pos]) (by norm_num)))
  have h2 := hP (1 / 4) (-(1 / 4)) (by norm_num [abs_of_pos])
  rw [h1, dist_self] at h2
  norm_num at h2

theorem dist_sq_le (ha : 1 ≤ a) (x y : FlatTorus a) : dist x y ^ 2 ≤ (1 + a ^ 2) / 4 := by
  have h1 := AddCircle.norm_le_half_period (1 : ℝ) (x := (x - y).fst) one_ne_zero
  have h2 := AddCircle.norm_le_half_period a (x := (x - y).snd) (by linarith)
  rw [abs_one] at h1
  rw [abs_of_pos (by linarith : 0 < a)] at h2
  rw [dist_eq_norm, norm_sq]
  nlinarith [norm_nonneg (x - y).fst, norm_nonneg (x - y).snd]

theorem exists_dist_sq (a : ℝ) : ∃ x y : FlatTorus a, dist x y ^ 2 = (1 + a ^ 2) / 4 := by
  refine ⟨WithLp.toLp 2 (((1 / 2 : ℝ) : AddCircle (1 : ℝ)), ((a / 2 : ℝ) : AddCircle a)), 0, ?_⟩
  rw [dist_zero_right, norm_sq]
  change ‖((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 + ‖((a / 2 : ℝ) : AddCircle a)‖ ^ 2 = _
  rw [AddCircle.norm_half_period_eq, AddCircle.norm_half_period_eq, div_pow, div_pow, sq_abs, sq_abs]
  ring

/-- These tori have different shapes. -/
theorem eq_of_similar (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Similar (FlatTorus a) (FlatTorus b)) : a = b := by
  obtain ⟨c, hc, f, hf⟩ := h
  have hf' : ∀ x y, dist (f.symm x) (f.symm y) = c⁻¹ * dist x y := fun x y => by
    have := hf (f.symm x) (f.symm y)
    rw [f.apply_symm_apply, f.apply_symm_apply] at this
    rw [this, inv_mul_cancel_left₀ hc.ne']
  have h1 : c = 1 := le_antisymm ((one_le_inv₀ hc).1 (one_le_scale ha f.symm hf')) (one_le_scale hb f hf)
  subst h1
  obtain ⟨x, y, hxy⟩ := exists_dist_sq a
  obtain ⟨x', y', hxy'⟩ := exists_dist_sq b
  have h2 := dist_sq_le hb (f x) (f y)
  have h3 := dist_sq_le ha (f.symm x') (f.symm y')
  rw [hf, one_mul, hxy] at h2
  rw [hf', inv_one, one_mul, hxy'] at h3
  nlinarith

end FlatTorus

/-- Corollary 7.5. -/
theorem exists_tori (n : ℕ) : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧ ¬ Similar (FlatTorus a) (FlatTorus b) ∧
    ∀ (P : Program) (v : P.Op → ℕ), Nat.card P.Op ≤ n →
      (Possible (World.moving (FlatTorus a)) P v ↔ Possible (World.moving (FlatTorus b)) P v) := by
  obtain ⟨i, j, hij, h⟩ := exists_ne_possible_iff (fun k : ℕ => World.moving (FlatTorus (k + 1))) n
  have h1 : ∀ k : ℕ, (1 : ℝ) ≤ k + 1 := fun k => le_add_of_nonneg_left k.cast_nonneg
  exact ⟨i + 1, j + 1, h1 i, h1 j, fun hs => hij (Nat.cast_injective (add_right_cancel
    (FlatTorus.eq_of_similar (h1 i) (h1 j) hs))), h⟩

end PhysicalMemory
