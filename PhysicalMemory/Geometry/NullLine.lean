module

public import PhysicalMemory.Geometry.Wave

/-!
# Null lines

Two points of the limit in Lemma 7.1 are null related if one is before the other, but not strictly. The points that are
null related to two given ones, which are different and null related themselves, are null related to each other. So two
points determine a null line, the set of these points. In the paper this is a null geodesic of the plane wave metric.
-/

@[expose] public section

namespace PhysicalMemory

namespace WaveForm

open Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : WaveForm F} {A B C C' P Q R : ℝ × ℝ × F}

/-- If a linear function is bounded above by a square everywhere, then it is zero. -/
theorem eq_zero_of_le_sq {b c : ℝ} (h : ∀ τ : ℝ, τ * b ≤ τ ^ 2 * c) : b = 0 := by
  have k : 0 < |c| + 1 := by positivity
  have h1 := h (b / (|c| + 1))
  have h2 : b / (|c| + 1) * b - (b / (|c| + 1)) ^ 2 * c = (b / (|c| + 1)) ^ 2 * (|c| + 1 - c) := by
    field_simp
  have h3 : (b / (|c| + 1)) ^ 2 = 0 := by nlinarith [le_abs_self c, sq_nonneg (b / (|c| + 1))]
  exact (div_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)).resolve_right k.ne'

variable (m) in
/-- The derivative of the form in the second vector. -/
def lin₂ (P Q : ℝ × ℝ × F) (w : F) : ℝ :=
  m.form P.2.1 Q.2.1 (0, w) (P.2.2, Q.2.2) + m.form P.2.1 Q.2.1 (P.2.2, Q.2.2) (0, w)

variable (m) in
/-- The derivative of the form in the first vector. -/
def lin₁ (P Q : ℝ × ℝ × F) (w : F) : ℝ :=
  m.form P.2.1 Q.2.1 (w, 0) (P.2.2, Q.2.2) + m.form P.2.1 Q.2.1 (P.2.2, Q.2.2) (w, 0)

variable (m) in
theorem sep_move₂ (P Q : ℝ × ℝ × F) (u : ℝ) (w : F) : m.sep P (u, Q.2.1, Q.2.2 + w) =
    m.sep P Q + (u - Q.1) * (Q.2.1 - P.2.1) - m.lin₂ P Q w - m.form P.2.1 Q.2.1 (0, w) (0, w) := by
  have h : (P.2.2, Q.2.2 + w) = (P.2.2, Q.2.2) + ((0 : F), w) := by simp
  simp only [sep, lin₂, h, map_add, add_apply]; ring

variable (m) in
theorem sep_move₁ (P Q : ℝ × ℝ × F) (u : ℝ) (w : F) : m.sep (u, P.2.1, P.2.2 + w) Q =
    m.sep P Q - (u - P.1) * (Q.2.1 - P.2.1) - m.lin₁ P Q w - m.form P.2.1 Q.2.1 (w, 0) (w, 0) := by
  have h : (P.2.2 + w, Q.2.2) = (P.2.2, Q.2.2) + (w, (0 : F)) := by simp
  simp only [sep, lin₁, h, map_add, add_apply]; ring

theorem quad₂_ge {v v' : ℝ} (hv : v ∈ m.dom) (hv' : v' ∈ m.dom) (w : F) : ‖w‖ ^ 2 / 2 ≤ m.form v v' (0, w) (0, w) := by
  have h := (abs_le.1 (m.near v hv v' hv' (0, w))).1
  simp only [zero_sub, norm_neg, norm_zero] at h
  nlinarith [sq_nonneg ‖w‖]

theorem quad₁_ge {v v' : ℝ} (hv : v ∈ m.dom) (hv' : v' ∈ m.dom) (w : F) : ‖w‖ ^ 2 / 2 ≤ m.form v v' (w, 0) (w, 0) := by
  have h := (abs_le.1 (m.near v hv v' hv' (w, 0))).1
  simp only [sub_zero, norm_zero] at h
  nlinarith [sq_nonneg ‖w‖]

/-- The mixed part of the form is close to `-2 ⟪w, w⟫`. -/
theorem mixed_le {v v' : ℝ} (hv : v ∈ m.dom) (hv' : v' ∈ m.dom) (w : F) :
    m.form v v' (w, 0) (0, w) + m.form v v' (0, w) (w, 0) ≤ -‖w‖ ^ 2 := by
  have h1 := (abs_le.1 (m.near v hv v' hv' (w, w))).2
  have h2 := (abs_le.1 (m.near v hv v' hv' (w, -w))).1
  have e1 : (w, w) = (w, (0 : F)) + ((0 : F), w) := by simp
  have e2 : (w, -w) = (w, (0 : F)) - ((0 : F), w) := by simp
  have e3 : ‖w - -w‖ ^ 2 = 4 * ‖w‖ ^ 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ w, norm_smul, mul_pow]; norm_num
  simp only [sub_self, norm_zero, norm_neg, e3] at h1 h2
  rw [e1] at h1
  rw [e2] at h2
  simp only [map_add, map_sub, add_apply, sub_apply] at h1 h2
  nlinarith [sq_nonneg ‖w‖]

/-- One point is before the other, but not strictly. -/
def Null (m : WaveForm F) (P Q : ℝ × ℝ × F) : Prop := (m.Le P Q ∨ m.Le Q P) ∧ ¬ m.Before P Q ∧ ¬ m.Before Q P

theorem Null.symm (h : m.Null P Q) : m.Null Q P := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem null_of_le (h : m.Le P Q) (hn : ¬ m.Before P Q) : m.Null P Q :=
  ⟨.inl h, hn, fun k => absurd k.1 (not_lt.2 h.1)⟩

theorem null_of_line (hP : P.2.1 ∈ m.dom) (h : P.2 = Q.2) : m.Null P Q := by
  rcases le_total P.1 Q.1 with k | k
  · exact null_of_le (le_of_line hP h k) fun k' => absurd k'.1 (by rw [h]; exact lt_irrefl _)
  · exact (null_of_le (le_of_line (h ▸ hP) h.symm k) fun k' => absurd k'.1 (by rw [h]; exact lt_irrefl _)).symm

theorem Null.le (h : m.Null P Q) (hv : P.2.1 < Q.2.1) : m.Le P Q := h.1.resolve_right fun k => absurd k.1 (not_le.2 hv)

theorem Null.sep_eq (h : m.Null P Q) (hv : P.2.1 < Q.2.1) : m.sep P Q = 0 :=
  le_antisymm (not_lt.1 fun k => h.2.1 ⟨hv, k⟩) (h.le hv).2.1

theorem Null.line (hP : P.2.1 ∈ m.dom) (h : m.Null P Q) (hv : P.2.1 = Q.2.1) : P.2 = Q.2 := by
  rcases h.1 with k | k
  · exact (k.eq_of_eq hP hv).1
  · exact (k.eq_of_eq (hv ▸ hP) hv.symm).1.symm

/-- Two points with the same `v` and `ζ` that are null related to one with another `v` are equal. -/
theorem Null.eq_of_line (h : m.Null A C) (h' : m.Null B C) (hAB : A.2 = B.2) (hv : A.2.1 ≠ C.2.1) : A = B := by
  have e : B = (A.1 + (B.1 - A.1), A.2) := Prod.ext (by ring) hAB.symm
  have hv' : B.2.1 ≠ C.2.1 := hAB ▸ hv
  suffices k : (B.1 - A.1) * (C.2.1 - A.2.1) = 0 from
    Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_right (sub_ne_zero.2 hv.symm))).symm hAB
  rcases lt_or_gt_of_ne hv with k | k
  · have k1 := h.sep_eq k
    have k2 := h'.sep_eq (hAB ▸ k)
    rw [e, sep_add_left, k1] at k2
    linarith
  · have k1 := h.symm.sep_eq k
    have k2 := h'.symm.sep_eq (hAB ▸ k)
    rw [e, sep_add_right, k1] at k2
    linarith

section Order

variable (hm : m.IsOrder) (hA : A.2.1 ∈ m.dom) (hB : B.2.1 ∈ m.dom) (hC : C.2.1 ∈ m.dom) (hC' : C'.2.1 ∈ m.dom)

include hm hA hB hC in
/-- Between two null related points `A` and `B` there is at most one point with a given `v`, if `v` is strictly between
the values at `A` and `B`. The condition is needed: `v` can be constant between `A` and `B`. -/
theorem eq_of_between (hC' : C'.2.1 ∈ m.dom) (hAB : ¬ m.Before A B) (h1 : m.Le A C) (h2 : m.Le C B) (h1' : m.Le A C')
    (h2' : m.Le C' B) (k1 : A.2.1 < C.2.1) (k2 : C.2.1 < B.2.1) (hv : C.2.1 = C'.2.1) : C = C' := by
  have hc : _ * m.lin₂ A C (C'.2.2 - C.2.2) + _ * m.lin₁ C B (C'.2.2 - C.2.2) = 0 :=
    critical hm hA hC hB h1 h2 hAB k1 k2 (C'.2.2 - C.2.2)
  set w := C'.2.2 - C.2.2 with hw
  have e : C' = (C'.1, C.2.1, C.2.2 + w) := by rw [hw, add_sub_cancel, hv]
  have hx := sub_pos.2 k1
  have hy := sub_pos.2 k2
  have a1 : m.sep A C = 0 := le_antisymm (not_lt.1 fun k => hAB (Before.trans_le hm hA hC hB ⟨k1, k⟩ h2)) h1.2.1
  have a2 : m.sep C B = 0 := le_antisymm (not_lt.1 fun k => hAB (Le.trans_before hm hA hC hB h1 ⟨k2, k⟩)) h2.2.1
  have a3 := h1'.2.1
  have a4 := h2'.2.1
  rw [e, sep_move₂, a1] at a3
  rw [e, sep_move₁, a2] at a4
  have q1 := quad₂_ge hA hC w
  have q2 := quad₁_ge hC hB w
  have hw0 : ‖w‖ ^ 2 ≤ 0 := by
    by_contra k
    rw [not_le] at k
    nlinarith [mul_nonneg hy.le a3, mul_nonneg hx.le a4, mul_le_mul_of_nonneg_left q1 hy.le,
      mul_le_mul_of_nonneg_left q2 hx.le, mul_pos hx k, mul_pos hy k]
  have hw1 : w = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hw0 (sq_nonneg _)))
  have hz : C.2 = C'.2 := Prod.ext hv (sub_eq_zero.1 hw1).symm
  have n1 : m.Null C B := null_of_le h2 fun k => hAB (Le.trans_before hm hA hC hB h1 k)
  have n2 : m.Null C' B := null_of_le h2' fun k => hAB (Le.trans_before hm hA hC' hB h1' k)
  exact n1.eq_of_line n2 hz k2.ne

include hm hA hB hC in
/-- A null line is determined in the past direction by two of its points. -/
theorem eq_of_chain_left (hC' : C'.2.1 ∈ m.dom) (hAB : m.Le A B) (h1 : m.Le C A) (hn : ¬ m.Before C B) (h1' : m.Le C' A)
    (hn' : ¬ m.Before C' B) (k1 : C.2.1 < A.2.1) (k2 : A.2.1 < B.2.1) (hv : C.2.1 = C'.2.1) : C = C' := by
  set w := C.2.2 - C'.2.2 with hw
  have c1 : _ * m.lin₂ C A w + _ * m.lin₁ A B w = 0 := critical hm hC hA hB h1 hAB hn k1 k2 w
  have c2 : _ * m.lin₂ C' A w + _ * m.lin₁ A B w = 0 := critical hm hC' hA hB h1' hAB hn' (hv ▸ k1) k2 w
  rw [← hv] at c2
  have c3 : m.lin₂ C A w = m.lin₂ C' A w := mul_left_cancel₀ (sub_pos.2 k2).ne' (by linarith)
  have c4 : m.form C.2.1 A.2.1 (w, 0) (0, w) + m.form C.2.1 A.2.1 (0, w) (w, 0) = 0 := by
    have e : (C.2.2, A.2.2) = (C'.2.2, A.2.2) + (w, (0 : F)) := by simp [hw]
    simp only [lin₂, ← hv, e, map_add, add_apply] at c3
    linarith
  have c5 := mixed_le hC hA w
  have hw1 : w = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
  have n1 : m.Null C A := null_of_le h1 fun k => hn (Before.trans_le hm hC hA hB k hAB)
  have n2 : m.Null C' A := null_of_le h1' fun k => hn' (Before.trans_le hm hC' hA hB k hAB)
  exact n1.eq_of_line n2 (Prod.ext hv (sub_eq_zero.1 hw1)) k1.ne

include hm hA hB hC hC' in
/-- Two null chains with a common part of positive length form a null chain. -/
theorem not_before_of_chain (h1 : m.Le C A) (h2 : m.Le A B) (h3 : m.Le B C') (hCB : ¬ m.Before C B)
    (hAC' : ¬ m.Before A C') (k1 : C.2.1 < A.2.1) (k2 : A.2.1 < B.2.1) (k3 : B.2.1 < C'.2.1) : ¬ m.Before C C' := by
  intro hcc
  have hx := sub_pos.2 k1
  have hy := sub_pos.2 k2
  have hY := sub_pos.2 (k2.trans k3)
  have s1 : m.sep C A = 0 := le_antisymm (not_lt.1 fun k => hCB (Before.trans_le hm hC hA hB ⟨k1, k⟩ h2)) h1.2.1
  have s2 : m.sep A B = 0 := le_antisymm (not_lt.1 fun k => hCB (Le.trans_before hm hC hA hB h1 ⟨k2, k⟩)) h2.2.1
  have s3 : m.sep A C' = 0 :=
    le_antisymm (not_lt.1 fun k => hAC' ⟨k2.trans k3, k⟩) (hm.trans _ _ _ hA hB hC' h2 h3).2.1
  -- the derivatives in the directions of `B` and of `C'` agree at `A`
  have touch : ∀ w : F, (C'.2.1 - A.2.1) * m.lin₁ A B w = (B.2.1 - A.2.1) * m.lin₁ A C' w := fun w => by
    have key : ∀ τ : ℝ, τ * ((B.2.1 - A.2.1) * m.lin₁ A C' w - (C'.2.1 - A.2.1) * m.lin₁ A B w) ≤
        τ ^ 2 * ((C'.2.1 - A.2.1) * m.form A.2.1 B.2.1 (w, 0) (w, 0) -
          (B.2.1 - A.2.1) * m.form A.2.1 C'.2.1 (w, 0) (w, 0)) := fun τ => by
      have e1 : ∀ Q, m.lin₁ A Q (τ • w) = τ * m.lin₁ A Q w := fun Q => by
        have : (τ • w, (0 : F)) = τ • (w, (0 : F)) := by simp
        simp only [lin₁, this, map_smul, smul_apply, smul_eq_mul]; ring
      have e2 : ∀ v, m.form A.2.1 v (τ • w, 0) (τ • w, 0) = τ ^ 2 * m.form A.2.1 v (w, 0) (w, 0) := fun v => by
        have : (τ • w, (0 : F)) = τ • (w, (0 : F)) := by simp
        simp only [this, map_smul, smul_apply, smul_eq_mul]; ring
      set c := m.lin₁ A B (τ • w) + m.form A.2.1 B.2.1 (τ • w, 0) (τ • w, 0) with hc
      let A' : ℝ × ℝ × F := (A.1 - c / (B.2.1 - A.2.1), A.2.1, A.2.2 + τ • w)
      have f1 : m.Le A' B := by
        refine ⟨k2.le, ?_, fun k => absurd k k2.ne⟩
        rw [sep_move₁, s2]
        have : (A.1 - c / (B.2.1 - A.2.1) - A.1) * (B.2.1 - A.2.1) = -c := by field_simp; ring
        rw [this]; linarith
      have f2 := (hm.trans A' B C' hA hB hC' f1 h3).2.1
      rw [sep_move₁, s3] at f2
      have f3 : (A.1 - c / (B.2.1 - A.2.1) - A.1) * (C'.2.1 - A.2.1) * (B.2.1 - A.2.1) = -c * (C'.2.1 - A.2.1) := by
        field_simp; ring
      have f4 := mul_nonneg f2 hy.le
      rw [e1, e2] at f4 hc
      nlinarith
    linarith [eq_zero_of_le_sq key]
  -- a chain from `C` to a point a little before `C'`
  have hZ := sub_pos.2 hcc.1
  set δ := m.sep C C' / (C'.2.1 - C.2.1) with hδ
  have hδ0 : 0 < δ := div_pos hcc.2 hZ
  have g1 : m.Le C (C'.1 + -δ, C'.2) := by
    refine ⟨hcc.1.le, ?_, fun k => absurd k hcc.1.ne⟩
    rw [sep_add_right, neg_mul, hδ, div_mul_cancel₀ _ hZ.ne', add_neg_cancel]
  obtain ⟨Q, q0, q1, q2⟩ := hm.between C (C'.1 + -δ, C'.2) hC hC' g1 A.2.1 ⟨k1.le, (k2.trans k3).le⟩
  set w := Q.2.2 - A.2.2 with hw
  have e : Q = (Q.1, A.2.1, A.2.2 + w) := by rw [hw, add_sub_cancel, ← q0]
  have g2 := q1.2.1
  have g3 := q2.2.1
  rw [e, sep_move₂, s1] at g2
  rw [sep_add_right, e, sep_move₁, s3] at g3
  have hc : _ * m.lin₂ C A w + _ * m.lin₁ A B w = 0 := critical hm hC hA hB h1 h2 hCB k1 k2 w
  have ht := touch w
  have g4 : (C'.2.1 - A.2.1) * m.lin₂ C A w + (A.2.1 - C.2.1) * m.lin₁ A C' w = 0 := by
    refine mul_left_cancel₀ hy.ne' ?_
    linear_combination (C'.2.1 - A.2.1) * hc - (A.2.1 - C.2.1) * ht
  have p1 := (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2 / 2).trans (quad₂_ge hC hA w)
  have p2 := (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2 / 2).trans (quad₁_ge hA hC' w)
  simp only at g3
  nlinarith [mul_nonneg hY.le g2, mul_nonneg hx.le g3, mul_nonneg hY.le p1, mul_nonneg hx.le p2,
    mul_pos (mul_pos hδ0 hY) hx]

include hm hA hB hC hC' in
private theorem null_of_lt (h : m.Null A B) (hAB : A.2.1 < B.2.1) (a : m.Null A C) (b : m.Null B C) (a' : m.Null A C')
    (b' : m.Null B C') (hv : C.2.1 < C'.2.1) : m.Null C C' := by
  have h0 := h.le hAB
  -- a third point with the `v` of `A` or of `B` is this point
  rcases eq_or_ne C.2.1 A.2.1 with k | k
  · rwa [b.symm.eq_of_line h (a.line hA k.symm).symm (k ▸ hAB.ne)]
  rcases eq_or_ne C.2.1 B.2.1 with k' | k'
  · rwa [a.symm.eq_of_line h.symm (b.line hB k'.symm).symm (k' ▸ hAB.ne')]
  rcases eq_or_ne C'.2.1 A.2.1 with l | l
  · rw [b'.symm.eq_of_line h (a'.line hA l.symm).symm (l ▸ hAB.ne)]; exact a.symm
  rcases eq_or_ne C'.2.1 B.2.1 with l' | l'
  · rw [a'.symm.eq_of_line h.symm (b'.line hB l'.symm).symm (l' ▸ hAB.ne')]; exact b.symm
  rcases lt_or_gt_of_ne k with k | k
  · have c1 := a.symm.le k
    have c2 : ¬ m.Before C B := b.2.2
    rcases lt_or_gt_of_ne l with l | l
    · have c3 := a'.symm.le l
      obtain ⟨D, d1, d2, d3⟩ := hm.between C A hC hA c1 C'.2.1 ⟨hv.le, l.le⟩
      have hD : D.2.1 ∈ m.dom := by rwa [d1]
      have e : D = C' := eq_of_chain_left hm hA hB hD hC' h0 d3 (fun k => c2 (Le.trans_before hm hC hD hB d2 k)) c3
        b'.2.2 (by rwa [d1]) hAB d1
      exact null_of_le (e ▸ d2) fun k => a.2.2 (Before.trans_le hm hC hC' hA k c3)
    · have c3 := hm.trans _ _ _ hC hA hC' c1 (a'.le l)
      refine null_of_le c3 fun k => ?_
      rcases lt_or_gt_of_ne l' with l' | l'
      · exact c2 (Before.trans_le hm hC hC' hB k (b'.symm.le l'))
      · exact not_before_of_chain hm hA hB hC hC' c1 h0 (b'.le l') c2 a'.2.1 (by assumption) hAB l' k
  · have c1 := a.le k
    have c4 : ¬ m.Before C C' := fun k => a'.2.1 (Le.trans_before hm hA hC hC' c1 k)
    refine null_of_le ?_ c4
    rcases lt_or_gt_of_ne k' with k' | k'
    · rcases lt_or_gt_of_ne l' with l' | l'
      · obtain ⟨D, d1, d2, d3⟩ := hm.between A C' hA hC' (a'.le (k.trans hv)) C.2.1 ⟨k.le, hv.le⟩
        have hD : D.2.1 ∈ m.dom := by rwa [d1]
        have e : C = D := eq_of_between hm hA hB hC hD h.2.1 c1 (b.symm.le k') d2
          (hm.trans _ _ _ hD hC' hB d3 (b'.symm.le l')) k k' d1.symm
        exact e ▸ d3
      · exact hm.trans _ _ _ hC hB hC' (b.symm.le k') (b'.le l')
    · obtain ⟨D, d1, d2, d3⟩ := hm.between B C' hB hC' (b'.le (k'.trans hv)) C.2.1 ⟨k'.le, hv.le⟩
      have hD : D.2.1 ∈ m.dom := by rwa [d1]
      have hn : ¬ m.Before A D := fun k => a'.2.1 (Before.trans_le hm hA hD hC' k d3)
      have e : C.2 = D.2 := by
        rcases eq_of_chain hm hA hB hC hD h0 (fun k => hAB.ne (by rw [k])) (b.le k') a.2.1 d2 hn d1.symm with k | k
        · exact (k.eq_of_eq hC d1.symm).1
        · exact (k.eq_of_eq hD d1).1.symm
      have n : m.Null B D := null_of_le d2 fun k => hn (Le.trans_before hm hA hB hD h0 k)
      exact b.symm.eq_of_line n.symm e k'.ne' ▸ d3

include hm hA hB hC hC' in
private theorem null_of_lt' (h : m.Null A B) (hAB : A.2.1 < B.2.1) (a : m.Null A C) (b : m.Null B C) (a' : m.Null A C')
    (b' : m.Null B C') : m.Null C C' := by
  rcases lt_trichotomy C.2.1 C'.2.1 with hv | hv | hv
  · exact null_of_lt hm hA hB hC hC' h hAB a b a' b' hv
  · rcases eq_or_ne C.2.1 A.2.1 with k | k
    · exact null_of_line hC ((a.line hA k.symm).symm.trans (a'.line hA (k.symm.trans hv)))
    rcases eq_or_ne C.2.1 B.2.1 with k' | k'
    · exact null_of_line hC ((b.line hB k'.symm).symm.trans (b'.line hB (k'.symm.trans hv)))
    refine null_of_line hC ?_
    rcases lt_or_gt_of_ne k with k | k
    · rw [eq_of_chain_left hm hA hB hC hC' (h.le hAB) (a.symm.le k) b.2.2 (a'.symm.le (hv ▸ k)) b'.2.2 k hAB hv]
    · rcases lt_or_gt_of_ne k' with k' | k'
      · rw [eq_of_between hm hA hB hC hC' h.2.1 (a.le k) (b.symm.le k') (a'.le (hv ▸ k)) (b'.symm.le (hv ▸ k')) k k' hv]
      · rcases eq_of_chain hm hA hB hC hC' (h.le hAB) (fun k => hAB.ne (by rw [k])) (b.le k') a.2.1
          (b'.le (hv ▸ k')) a'.2.1 hv with k | k
        · exact (k.eq_of_eq hC hv).1
        · exact (k.eq_of_eq hC' hv.symm).1.symm
  · exact (null_of_lt hm hA hB hC' hC h hAB a' b' a b hv).symm

include hm hA hB hC hC' in
/-- Two different points determine a null line: all points that are null related to both are null related. -/
theorem Null.trans (hAB : A ≠ B) (h : m.Null A B) (a : m.Null A C) (b : m.Null B C) (a' : m.Null A C')
    (b' : m.Null B C') : m.Null C C' := by
  rcases lt_trichotomy A.2.1 B.2.1 with hv | hv | hv
  · exact null_of_lt' hm hA hB hC hC' h hv a b a' b'
  · have e := h.line hA hv
    have key : ∀ {C : ℝ × ℝ × F}, m.Null A C → m.Null B C → A.2 = C.2 := fun {C} a b =>
      a.line hA (by_contra fun k => hAB (a.eq_of_line b e k))
    exact null_of_line hC ((key a b).symm.trans (key a' b'))
  · exact null_of_lt' hm hB hA hC hC' h.symm hv b a b' a'

end Order

end WaveForm

end PhysicalMemory
