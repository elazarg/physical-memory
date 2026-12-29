module

public import PhysicalMemory.RoundTest.Nearby
public import PhysicalMemory.RoundTest.Zoom
public import PhysicalMemory.RoundTest.Deficit
public import PhysicalMemory.RoundTest.Fan

/-!
# One distant target

Take 34 events from the flat construction into a small polar chart. The
remaining target tests which diagonal lies on minimizing rays. Its time
includes a small allowance for the displacements of the sources.
-/

@[expose] public section

noncomputable section

namespace PhysicalMemory.RoundTest

open Filter Topology Source

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {X : Type} [MetricSpace X] {k h : ℝ} {p q : X} {D : E → ℝ → X}

private def scale (D : E → ℝ → X) (t : ℝ) (P : ℝ × E) : ℝ × X :=
  (t*P.1, zoom D t P.2)

private def distant (p q : X) (c t : ℝ) : ℝ × X :=
  (dist p q + t*(c-1), q)

private theorem later (hpq : 0 < dist p q) (c s : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < dist p q + t*(c-1) - t*s := by
  have ht : Continuous (fun t : ℝ => dist p q + t*(c-1) - t*s) := by fun_prop
  exact ((ht.tendsto 0).eventually_const_lt (by simpa using hpq)).filter_mono nhdsWithin_le_nhds

private theorem scale_close (H : Polar k p h D) (hs : Short k h) {x y : E} {b : ℝ}
    (hb : dist x y < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, dist (zoom D t x) (zoom D t y) < b*t := by
  filter_upwards [(zoom_dist H hs x y).eventually_lt_const hb, self_mem_nhdsWithin] with t ht ht'
  exact (div_lt_iff₀ ht').mp ht

private theorem scale_spacelike (H : Polar k p h D) (hs : Short k h) {P Q : ℝ × E}
    (hPQ : Spacelike P Q) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Spacelike (scale D t P) (scale D t Q) := by
  filter_upwards [(zoom_dist H hs P.2 Q.2).eventually_const_lt hPQ, self_mem_nhdsWithin] with t ht ht'
  simp only [Spacelike, scale, ← mul_sub, abs_mul, abs_of_pos (show 0 < t from ht')]
  rw [mul_comm]
  exact (lt_div_iff₀ ht').mp ht

private theorem scale_before (H : Polar k p h D) (hs : Short k h) {P Q : ℝ × E}
    (hPQ : Before P Q) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Before (scale D t P) (scale D t Q) := by
  filter_upwards [scale_close H hs hPQ] with t ht
  simp only [Before, scale, ← mul_sub]
  rwa [mul_comm]

private theorem distant_target (H : Polar k p h D) (hs : Short k h) (hpq : 0 < dist p q)
    {c : ℝ} {Q : ℝ × E} (hQ : ‖Q.2‖ < 1-c+Q.1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Spacelike (scale D t Q) (distant p q c t) := by
  rw [← dist_zero_left] at hQ
  filter_upwards [scale_close H hs hQ, later hpq c Q.1] with t ht hl
  rw [zoom_zero H] at ht
  simp only [Spacelike, scale, distant, abs_of_pos hl]
  linarith only [ht, dist_triangle p (zoom D t Q.2) q]

/-- A gap for the unperturbed source leaves room on both sides of the
deadline, even after moving the source in space and time. -/
private def Gap (D : E → ℝ → X) (p q : X) (w : E) (b : Bool) (c : ℝ) : Prop :=
  ∀ᶠ t : ℝ in 𝓝[>] 0, if b then dist (zoom D t w) q ≤ dist p q - t
    else dist p q - t + 2*c*t < dist (zoom D t w) q

private theorem distant_source (H : Polar k p h D) (hs : Short k h) (hpq : 0 < dist p q)
    {w : E} {b : Bool} {c : ℝ} {P : ℝ × E}
    (hP : |P.1| + dist P.2 w < c) (hg : Gap D p q w b c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, if b then Before (scale D t P) (distant p q c t)
      else Spacelike (scale D t P) (distant p q c t) := by
  have he : dist P.2 w < c - |P.1| := by linarith
  unfold Gap at hg
  filter_upwards [scale_close H hs he, later hpq c P.1, hg, self_mem_nhdsWithin] with t ht hl hgap ht'
  have hp : 0 < t := ht'
  split_ifs at hgap ⊢
  · simp only [Before, scale, distant]
    linarith only [ht, hgap, dist_triangle (zoom D t P.2) (zoom D t w) q,
      mul_le_mul_of_nonneg_right (le_abs_self P.1) hp.le]
  · simp only [Spacelike, scale, distant, abs_of_pos hl]
    rw [dist_comm] at ht
    linarith only [ht, hgap, dist_triangle (zoom D t w) (zoom D t P.2) q,
      mul_le_mul_of_nonneg_right (neg_le_abs P.1) hp.le]

private theorem transfer (H : Polar k p h D) (hs : Short k h) (hpq : 0 < dist p q)
    {P : Source → ℝ × E} {Q : Target → ℝ × E} (hn : Nearby P Q)
    {A : Source → E} {c : ℝ}
    (hx : ∀ x, |(P x).1| + dist (P x).2 (A x) < c)
    (hy : ∀ y, ‖(Q y).2‖ < 1-c+(Q y).1)
    (hg : ∀ x, Gap D p q (A x) (hit x far) c) :
    OccursOver X before := by
  let L (t : ℝ) (x : Source) := scale D t (P x)
  let R (t : ℝ) (y : Target) := if y = far then distant p q c t else scale D t (Q y)
  have hl : ∀ᶠ t in 𝓝[>] 0, ∀ x z, x ≠ z → Spacelike (L t x) (L t z) := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun z => ?_
    by_cases he : x = z
    · simp [he]
    exact (scale_spacelike H hs (hn.left x z he)).mono fun _ hr _ => hr
  have hr : ∀ᶠ t in 𝓝[>] 0, ∀ y w, y ≠ w → Spacelike (R t y) (R t w) := by
    refine eventually_all.mpr fun y => eventually_all.mpr fun w => ?_
    by_cases he : y = w
    · simp [he]
    simp only [Ne, he, not_false_eq_true, true_implies, R]
    by_cases h₁ : y = far
    · have h₂ : w ≠ far := fun e => he (h₁.trans e.symm)
      simp only [ite_eq_left h₁, ite_eq_right h₂]
      exact (distant_target H hs hpq (hy w)).mono fun _ h => h.symm
    by_cases h₂ : w = far
    · simp only [ite_eq_right h₁, ite_eq_left h₂]
      exact distant_target H hs hpq (hy y)
    simp only [ite_eq_right h₁, ite_eq_right h₂]
    exact scale_spacelike H hs (hn.right y w h₁ h₂ he)
  have hc : ∀ᶠ t in 𝓝[>] 0, ∀ x y,
      if hit x y then Before (L t x) (R t y) else Spacelike (L t x) (R t y) := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases he : y = far
    · subst y
      simp only [R, ↓reduceIte]
      exact distant_source H hs hpq (hx x) (hg x)
    simp only [R, ite_eq_right he]
    have h := hn.cross x y he
    split_ifs at h ⊢
    · exact scale_before H hs h
    · exact scale_spacelike H hs h
  obtain ⟨t,h₁,h₂,h₃⟩ := (hl.and (hr.and hc)).exists
  exact occurs_of (L t) (R t) h₁ h₂ h₃

private theorem gap_hit (H : Polar k p h D) {w : E} (hw : ‖w‖ = 1)
    (he : dist (D w h) q = dist p q - h) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, Gap D p q w true c := by
  apply Eventually.of_forall
  intro c
  unfold Gap
  filter_upwards [eventually_lt_nhds H.pos |>.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
  have hp : 0 < t := ht'
  have hr := H.ray w hw t ⟨by linarith [H.pos], ht.le⟩ h ⟨by linarith [H.pos],le_rfl⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ht.le)] at hr
  simp only [↓reduceIte, zoom_unit D t w hw]
  linarith only [dist_triangle (D w t) (D w h) q, he, hr]

private theorem gap_miss [CompactSpace X] (H : Polar k p h D) (hs : Short k h)
    (hlt : h < dist p q) (hp : ShortestPaths X) {w : E} (hw : ‖w‖ = 1)
    (hn : dist (D w h) q ≠ dist p q - h) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, Gap D p q w false c := by
  obtain ⟨d,hd,hg⟩ := deficit H hs hlt hp w hw hn
  filter_upwards [(eventually_lt_nhds (half_pos hd)).filter_mono nhdsWithin_le_nhds] with c hc
  unfold Gap
  filter_upwards [hg, self_mem_nhdsWithin] with t ht ht'
  simp only [Bool.false_eq_true, ↓reduceIte, zoom_unit D t w hw]
  exact lt_trans (add_lt_add_right (mul_lt_mul_of_pos_right (by linarith : 2*c < d) ht') _) ht

/-- Two minimizing routes before the first focus supply the one
comparison pattern missing from the flat square. -/
theorem two_paths {r e : ℝ} (H : ConstantSpace X k r e 3)
    (ht : TwoPaths p q) (hs : Short k (dist p q)) : OccursOver X before := by
  have := H.compact
  obtain ⟨h,D,u,v,hd,h₀,hlt,hu,hv,huv,hdu,hdv,hclosest⟩ := fan H ht hs
  obtain ⟨f,a,ha,hf,h₁,h₂,h₃,h₄,hpeak⟩ := chord u v hu hv huv
  have miss (w : E) (hw : ‖w‖ = 1 ∧ w ≠ u ∧ ‖u-w‖ < ‖u-v‖) :
      ∀ᶠ c : ℝ in 𝓝[>] 0, Gap D p q w false c :=
    gap_miss hd h₀ hlt H.shortest hw.1 fun he =>
      (hclosest w hw.1 he).elim hw.2.1 hw.2.2.not_ge
  have hg : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ x, Gap D p q (f (foot x)) (hit x far) c := by
    apply eventually_all.mpr
    rintro (_|b|b|b)
    · rw [h₁]
      exact gap_hit hd hu hdu
    · rw [h₂]
      exact gap_hit hd hv hdv
    · exact miss _ (h₃ b)
    · exact miss _ (h₄ b)
  have hy : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ y, ‖f (peak y)‖ < 1-c+a*time y := by
    refine eventually_all.mpr fun y => ?_
    have hh : Continuous (fun c : ℝ => 1-c+a*time y) := by fun_prop
    exact ((hh.tendsto 0).eventually_const_lt (by simpa using hpeak y)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,hc,hg',hy'⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and
    (hg.and hy)).exists
  obtain ⟨P,Q,hPQ,hP,hQ⟩ := Nearby.exists_near ha hf hc hy'
  exact transfer hd h₀ hs.1 hPQ (A := fun x => f (foot x)) hP hQ hg'

end PhysicalMemory.RoundTest
