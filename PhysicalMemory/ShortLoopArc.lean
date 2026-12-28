module

public import PhysicalMemory.ShortLoopPolygon
public import PhysicalMemory.ShortLoopMin

/-!
# Distances on an almost shortest loop

Given a shortcut between two points of an essential loop, at least one
of the two loops that it closes is still essential. Comparing budgets
bounds how much shorter a chord can be than the shorter of the arcs.
-/

@[expose] public section

namespace PhysicalMemory.ShortLoop

open Path.Homotopic.Quotient

variable {X : Type} [MetricSpace X]

/-- At a suitable basepoint, no essential loop nearby is much shorter.
The hypothesis on the topology only concerns homotopies in small balls. -/
theorem select_loop [CompleteSpace X] [Nonempty X]
    (hs : ShortestPaths X) (hl : Local X) (ht : ¬ SimplyConnectedSpace X)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ x : X, ∃ L > 0, Essential x L ∧
      ∀ y, dist x y ≤ 3 * L → ∀ s, Essential y s → (1 - δ) * L ≤ s := by
  refine almost_shortest ?_ ?_ (sub_nonneg.mpr hδ') (sub_lt_self _ hδ)
  · by_contra! h
    apply ht
    apply simply_connected_iff_loops_nullhomotopic.mpr
    refine ⟨⟨inferInstance, fun x y => ?_⟩, ?_⟩
    · obtain ⟨p, _⟩ := shortest hs x y
      exact ⟨p.out⟩
    · intro x p
      obtain ⟨L, hp⟩ := polygon hs hl p
      exact eq.mp (by_contra fun hne => h x L ⟨.mk p, hp, hne⟩)
  · intro a
    obtain ⟨r, hr, h⟩ := short_trivial hl a
    refine ⟨r, hr, ?_⟩
    rintro x hx L ⟨p, hp, hne⟩
    exact le_of_not_gt fun hlt => hne (h x hx L hlt p hp)

/-- Cut the essential loop into paths p, q and r. The distance between
the ends of q is within δ times the budget of the shorter arc. -/
theorem arc_distance (hs : ShortestPaths X) {x a b : X} {L δ : ℝ} (hδ : 0 ≤ δ)
    (hl : ∀ y, dist x y ≤ 3 * L → ∀ s, Essential y s → (1 - δ) * L ≤ s)
    {p : Path.Homotopic.Quotient x a} {q : Path.Homotopic.Quotient a b}
    {r : Path.Homotopic.Quotient b x} {u v w : ℝ}
    (hp : Cost p u) (hq : Cost q v) (hr : Cost r w)
    (hne : p.trans (q.trans r) ≠ .refl x) (hL : u + v + w = L) :
    |dist a b - min v (u + w)| ≤ δ * L := by
  have pu := hp.nonneg
  have pv := hq.nonneg
  have pw := hr.nonneg
  have h₀ : 0 ≤ L := by linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := shortest hs a b
    by_cases he : q.trans s.symm = .refl a
    · have hq' : q = s := by
        have h := congrArg (fun z : Path.Homotopic.Quotient a a => z.trans s) he
        simpa using h
      have ess : Essential x (u + (dist a b + w)) :=
        ⟨_, hp.join (hs.join hr), hq' ▸ hne⟩
      have h := hl x (by rw [dist_self]; positivity) _ ess
      linarith [min_le_left v (u + w)]
    · have ess : Essential a (v + dist a b) := ⟨_, hq.join hs.symm, he⟩
      have h := hl a (by linarith [hp.dist_le]) _ ess
      linarith [min_le_right v (u + w)]
  · have h : dist a b ≤ min v (u + w) := le_min hq.dist_le (hp.symm.join hr.symm).dist_le
    exact (sub_nonpos.mpr h).trans (mul_nonneg hδ h₀)

/-- An almost isometric circle. Relative to its circumference, the
error in every chord distance can be made as small as desired. -/
theorem almost_circle [CompleteSpace X] [Nonempty X]
    (hs : ShortestPaths X) (hl : Local X) (ht : ¬ SimplyConnectedSpace X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L > 0, ∃ f : ℝ → X, f 0 = f L ∧ LipschitzOnWith 1 f (Set.Icc 0 L) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        |dist (f s) (f t) - min (t - s) (L - (t - s))| ≤ δ * L := by
  obtain ⟨x, L, hL, ⟨p, hp, hne⟩, h⟩ :=
    select_loop hs hl ht (lt_min hδ zero_lt_one) (min_le_right _ _)
  obtain ⟨f, hf⟩ := hp.parameter
  have le (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
      dist (f s) (f t) ≤ t - s := by
    obtain ⟨_, _, _, _, hv, _⟩ := hf s t hs hst ht
    exact hv.dist_le
  refine ⟨L, hL, f, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, hu, _, hw, _⟩ := hf 0 L le_rfl hL.le le_rfl
    exact (dist_le_zero.mp hu.dist_le).symm.trans (show f L = x by simpa using hw.dist_le).symm
  · refine LipschitzOnWith.of_dist_le_mul ?_
    intro s hs t ht
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact le s t hs.1 hst ht.2
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact le t s ht.1 hst hs.2
  · intro s t hs' hst ht'
    obtain ⟨u, v, w, hu, hv, hw, he⟩ := hf s t hs' hst ht'
    have h' := arc_distance hs (le_min hδ.le zero_le_one) h hu hv hw
      (he.trans_ne hne) (by ring)
    rw [show L - (t - s) = s + (L - t) by ring]
    exact h'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le)

end PhysicalMemory.ShortLoop
