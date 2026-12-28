module

public import PhysicalMemory.ShortLoopPath

/-!
# Splitting a path budget

A budget bounds the distance between endpoints. Each shortest path gives
a budget equal to that distance, and we can cut any budget at any time.
-/

@[expose] public section

namespace PhysicalMemory.ShortLoop

open scoped unitInterval

variable {X : Type} [MetricSpace X] {x y : X} {p : Path.Homotopic.Quotient x y} {L : ℝ}

theorem shortest (hs : ShortestPaths X) (x y : X) :
    ∃ p : Path.Homotopic.Quotient x y, Cost p (dist x y) := by
  obtain ⟨γ, h₀, h₁, hγ⟩ := hs x y
  let f (s : I) := γ (dist x y * s)
  have mem (s : I) : dist x y * s ∈ Set.Icc 0 (dist x y) :=
    ⟨mul_nonneg dist_nonneg s.2.1, mul_le_of_le_one_right dist_nonneg s.2.2⟩
  have he (s t : I) : dist (f s) (f t) = dist x y * |(t : ℝ) - s| := by
    unfold f
    rw [hγ _ (mem s) _ (mem t), ← mul_sub, abs_mul, abs_of_nonneg dist_nonneg]
  have hc : Continuous f := LipschitzWith.continuous (K := ⟨dist x y, dist_nonneg⟩) <|
    .of_dist_le_mul fun s t => by rw [he, abs_sub_comm]; exact le_rfl
  let q : Path x y := ⟨⟨f, hc⟩, by simpa [f] using h₀, by simpa [f] using h₁⟩
  exact ⟨.mk q, .arc q _ dist_nonneg (fun s t => (he s t).le)⟩

theorem Cost.nonneg (h : Cost p L) : 0 ≤ L := by
  induction h with
  | arc _ _ h _ => exact h
  | join _ _ h₁ h₂ => exact add_nonneg h₁ h₂

theorem Cost.dist_le (h : Cost p L) : dist x y ≤ L := by
  induction h with
  | arc q _ _ hl => simpa using hl 0 1
  | join _ _ h₁ h₂ => exact (dist_triangle _ _ _).trans (add_le_add h₁ h₂)

private theorem reverse_join {z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) : (p.trans q).symm = q.symm.trans p.symm := by
  induction p, q using Path.Homotopic.Quotient.ind₂ with
  | mk p q => exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm p q)

theorem Cost.symm (h : Cost p L) : Cost p.symm L := by
  induction h with
  | arc q L hn hl =>
    refine .arc q.symm L hn (fun s t => ?_)
    have hh := hl (σ s) (σ t)
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
      sub_sub_sub_cancel_left, abs_sub_comm] at hh
    exact hh
  | join _ _ h₁ h₂ =>
    rw [reverse_join, add_comm]
    exact .join h₂ h₁

/-- Restriction to a subinterval scales the budget by its length. -/
private theorem subarc (q : Path x y) (hn : 0 ≤ L)
    (hl : ∀ s t : I, dist (q s) (q t) ≤ L * |(t : ℝ) - s|) (a b : I) (hab : a ≤ b) :
    Cost (.mk (q.subpath a b)) (L * ((b : ℝ) - a)) := by
  have h : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr hab
  refine .arc _ _ (mul_nonneg hn h) (fun s t => ?_)
  have he : (Set.Icc.convexComb a b t : ℝ) - Set.Icc.convexComb a b s =
      ((b : ℝ) - a) * ((t : ℝ) - s) := by
    rw [Set.Icc.coe_convexComb, Set.Icc.coe_convexComb]
    ring
  have hst := hl (Set.Icc.convexComb a b s) (Set.Icc.convexComb a b t)
  rw [he, abs_mul, abs_of_nonneg h, ← mul_assoc] at hst
  exact hst

/-- Split one path class at two prescribed times. -/
def Cuts (p : Path.Homotopic.Quotient x y) (a b : X) (s t L : ℝ) : Prop :=
  ∃ (u : Path.Homotopic.Quotient x a) (v : Path.Homotopic.Quotient a b)
    (w : Path.Homotopic.Quotient b y),
    Cost u s ∧ Cost v (t - s) ∧ Cost w (L - t) ∧ u.trans (v.trans w) = p

private theorem uncast {x' y' a b : X} {s t : ℝ} (hx : x' = x) (hy : y' = y)
    (h : Cuts (p.cast hx hy) a b s t L) : Cuts p a b s t L := by
  subst x' y'
  simpa using h

private theorem cuts_arc (q : Path x y) (hn : 0 ≤ L)
    (hl : ∀ s t : I, dist (q s) (q t) ≤ L * |(t : ℝ) - s|)
    (s t : I) (hst : s ≤ t) : Cuts (.mk q) (q s) (q t) (L * s) (L * t) L := by
  apply uncast q.source q.target
  refine ⟨.mk (q.subpath 0 s), .mk (q.subpath s t), .mk (q.subpath t 1), ?_, ?_, ?_, ?_⟩
  · simpa using subarc q hn hl 0 s s.2.1
  · rw [← mul_sub]
    exact subarc q hn hl _ _ hst
  · simpa [mul_sub] using subarc q hn hl t 1 t.2.2
  · rw [Path.Homotopic.mk_subpath_trans_mk_subpath, Path.Homotopic.mk_subpath_trans_mk_subpath,
      Path.subpath_zero_one]
    rfl

/-- One choice of points along the path works for every pair of cuts.
Only values on the closed interval from zero to L matter. -/
theorem Cost.parameter (h : Cost p L) :
    ∃ f : ℝ → X, ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → Cuts p (f s) (f t) s t L := by
  induction h with
  | arc q L hn hl =>
    let u (s : ℝ) : I := Set.projIcc 0 1 zero_le_one (s / L)
    have hu (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ L) : (u s : ℝ) = s / L := by
      have h₀ := div_nonneg hs hn
      have h₁ : s / L ≤ 1 := by
        rcases hn.eq_or_lt with he | hp
        · rw [← he]; simp
        · exact (div_le_one hp).mpr hs'
      simp [u, Set.projIcc, max_eq_right h₀, min_eq_right h₁]
    have hv (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ L) : L * (u s : ℝ) = s := by
      rw [hu s hs hs']
      rcases hn.eq_or_lt with he | hp
      · rw [← he, zero_mul]; exact le_antisymm hs (hs'.trans_eq he.symm)
      · exact mul_div_cancel₀ _ hp.ne'
    refine ⟨fun s => q (u s), ?_⟩
    intro s t hs hst ht
    have hle : u s ≤ u t := by
      change (u s : ℝ) ≤ u t
      rw [hu _ hs (hst.trans ht), hu _ (hs.trans hst) ht]
      exact div_le_div_of_nonneg_right hst hn
    have h := cuts_arc q hn hl _ _ hle
    rw [hv _ hs (hst.trans ht), hv _ (hs.trans hst) ht] at h
    exact h
  | @join x y z p q A B hp hq ihp ihq =>
    obtain ⟨f, hf⟩ := ihp
    obtain ⟨g, hg⟩ := ihq
    refine ⟨fun s => if s ≤ A then f s else g (s - A), ?_⟩
    intro s t hs hst ht
    dsimp only
    by_cases h₁ : t ≤ A
    · rw [ite_eq_left h₁, ite_eq_left (hst.trans h₁)]
      obtain ⟨u, v, w, hu, hv, hw, he⟩ := hf s t hs hst h₁
      refine ⟨u, v, w.trans q, hu, hv, ?_, ?_⟩
      · rw [show A + B - t = (A - t) + B by ring]
        exact hw.join hq
      · rw [← he]; simp only [Path.Homotopic.Quotient.trans_assoc]
    by_cases h₂ : s ≤ A
    · rw [ite_eq_left h₂, ite_eq_right h₁]
      obtain ⟨u, v, w, hu, hv, hw, he⟩ := hf s s hs le_rfl h₂
      obtain ⟨a, b, c, ha, hb, hc, he'⟩ := hg (t-A) (t-A) (by linarith) le_rfl (by linarith)
      refine ⟨u.trans v, w.trans a, b.trans c, ?_, ?_, ?_, ?_⟩
      · simpa using hu.join hv
      · rw [show t - s = (A - s) + (t - A) by ring]
        exact hw.join ha
      · rw [show A + B - t = (t-A - (t-A)) + (B - (t-A)) by ring]
        exact hb.join hc
      · rw [← he, ← he']; simp only [Path.Homotopic.Quotient.trans_assoc]
    · rw [ite_eq_right h₂, ite_eq_right h₁]
      obtain ⟨u, v, w, hu, hv, hw, he⟩ := hg (s-A) (t-A) (by linarith) (by linarith) (by linarith)
      refine ⟨p.trans u, v, w, ?_, ?_, ?_, ?_⟩
      · simpa using hp.join hu
      · rwa [sub_sub_sub_cancel_right] at hv
      · rw [show A + B - t = B - (t-A) by ring]
        exact hw
      · rw [Path.Homotopic.Quotient.trans_assoc, he]

end PhysicalMemory.ShortLoop
