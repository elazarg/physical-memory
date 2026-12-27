module

public import PhysicalMemory.Geometry.Minimal
public import PhysicalMemory.Geometry.Region
public import PhysicalMemory.Geometry.Strict

/-!
# A region that is embedded in a plane wave

Proposition 8.2 of the geometry paper, up to the statement that the limit map is conformal. The maps `φ n` preserve the
strict comparisons of a dense set of samples. If the margin of the images of two samples `p` and `q` tends to zero, then
a region between `p` and `q` has a continuous injective map to the points of a plane wave that preserves and reflects
the strict order.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff Bundle

theorem ExtendableIn.mono {X : Type*} [MetricSpace X] {B B' : Set X} (h : ExtendableIn B) (hB : B' ⊆ B) :
    ExtendableIn B' :=
  let ⟨r, hr, k⟩ := h; ⟨r, hr, fun x hx y hy => k x (hB hx) y (hB hy)⟩

theorem continuous_delay {X : Type*} [MetricSpace X] (s : ℝ) : Continuous (delay (X := X) s) := by
  unfold delay; fun_prop

/-- The translation of the time as a homeomorphism. -/
def delayHomeo (X : Type) [MetricSpace X] (s : ℝ) : ℝ × X ≃ₜ ℝ × X where
  toFun := delay s
  invFun := delay (-s)
  left_inv _ := delay_neg_delay
  right_inv _ := delay_delay_neg
  continuous_toFun := continuous_delay s
  continuous_invFun := continuous_delay (-s)

variable {d d' : ℕ} {W X : Type} [MetricSpace W] [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin d')) W] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X]
  [RiemannianBundle (fun x : W => TangentSpace (𝓡 d') x)] [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
  {S : Set (ℝ × W)} {φ : ℕ → ℝ × W → ℝ × X} {p q : ℝ × W}

/-- The assumptions of `Magnified.Setting` hold for a subsequence, close to an event between `p` and `q`. -/
theorem exists_setting (hd : 2 ≤ d') (hW : IsClosedRiemannian d' W) (hX : IsClosedRiemannian (d + 1) X)
    (hS : Dense S) (hrel : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Before p q ∨ Before q p ∨ Spacelike p q) (H : Preserves S φ)
    (hp : p ∈ S) (hq : q ∈ S) (hpq : Before p q) (hm : ∀ ε > 0, ∃ᶠ n in atTop, margin (φ n p) (φ n q) < ε)
    {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ (t₀ : ℝ) (x₀ : W) (h : ℝ), (∀ e ∈ core x₀ h, Before p (delay t₀ e) ∧ Before (delay t₀ e) q) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (o : X) (C : RayChart (EuclideanSpace ℝ (Fin (d + 1))) o)
        (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (v₀ : EuclideanSpace ℝ (Fin (d + 1)))
        (ρ K : ℝ) (N : Magnified C A v₀ ρ K) (τ : ℕ → ℝ) (D Z : Set (ℝ × W)) (f : ℝ × W → N.wave.Point) (ε : ℝ),
        N.Setting l (delay t₀ ⁻¹' S) D Z (fun n e => delay (τ n) (φ (ψ n) (delay t₀ e))) x₀ h ε f := by
  have := hX.compact
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  have := hX.connected
  have := hW.compact
  have := hW.connected
  have := nontrivial_of_chartedSpace (d := d + 1) (X := X) (by omega)
  have := nontrivial_of_chartedSpace (d := d') (X := W) (by omega)
  -- the number `β`
  obtain ⟨r, hr, e, he, hext⟩ := hX.locallyExtendable.exists_extends hX.shortestPaths
  obtain ⟨β, hβ, hβr, hmag⟩ := exists_magnified (E := EuclideanSpace ℝ (Fin (d + 1))) (X := X) (m := d)
    finrank_euclideanSpace_fin hX.shortestPaths (half_pos hr)
  obtain ⟨p', hp', q', hq', c1, hpq', c2, ψ₁, hψ₁, h1⟩ := exists_short hS H hp hq hpq hm
    (show 0 < β / 100 by positivity)
  -- the region
  obtain ⟨⟨t₀, x₀⟩, b1, b2⟩ := exists_after (hpq'.eventually_left)
  set D : Set (ℝ × W) := {e | Before p' (delay t₀ e) ∧ Before (delay t₀ e) q'} with hD
  have hDo : IsOpen D := ((isOpen_before.preimage (by fun_prop : Continuous fun y : ℝ × W => (p', y))).inter
    (isOpen_before.preimage (by fun_prop : Continuous fun y : ℝ × W => (y, q')))).preimage (continuous_delay t₀)
  have hD0 : ((0 : ℝ), x₀) ∈ D := by
    have k : delay t₀ ((0 : ℝ), x₀) = (t₀, x₀) := by simp [delay]
    rw [hD, mem_ofPred_eq, k]; exact ⟨b2, b1⟩
  obtain ⟨δ, hδ, hDδ⟩ := Metric.isOpen_iff.1 hDo _ hD0
  obtain ⟨r₁, hr₁, hr₁'⟩ := hW.locallyExtendable.exists_ball x₀
  obtain ⟨a, b, hab⟩ := exists_pair_ne W
  have hab := dist_pos.2 hab
  obtain ⟨h, hh, hhδ, hhr, hhab⟩ : ∃ h > 0, 4000 * h ≤ δ ∧ 1000 * h ≤ r₁ ∧ 1000 * h ≤ dist a b := by
    refine ⟨min (min (δ / 4000) (r₁ / 1000)) (dist a b / 1000), by positivity, ?_, ?_, ?_⟩
    · have := (min_le_left (min (δ / 4000) (r₁ / 1000)) (dist a b / 1000)).trans (min_le_left _ _); linarith
    · have := (min_le_left (min (δ / 4000) (r₁ / 1000)) (dist a b / 1000)).trans (min_le_right _ _); linarith
    · have := min_le_right (min (δ / 4000) (r₁ / 1000)) (dist a b / 1000); linarith
  have hcyl : ∀ e : ℝ × W, |e.1| ≤ 3000 * h → e.2 ∈ ball x₀ (1000 * h) → e ∈ D := fun e k1 k2 => hDδ (by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (by linarith) ((mem_ball.1 k2).trans_le (by linarith)))
  have hfar : ∃ x₁, dist x₀ x₁ = 500 * h := by
    have key : ∀ c : W, 500 * h ≤ dist x₀ c → ∃ x₁, dist x₀ x₁ = 500 * h := fun c hc => by
      obtain ⟨γ, γ0, γ1, γd⟩ := hW.shortestPaths x₀ c
      have := γd 0 ⟨le_rfl, dist_nonneg⟩ (500 * h) ⟨by positivity, hc⟩
      rw [γ0, sub_zero, abs_of_nonneg (by positivity)] at this
      exact ⟨_, this⟩
    have k1 := dist_triangle_left a b x₀
    rcases le_or_gt (500 * h) (dist x₀ a) with k | k
    · exact key a k
    · exact key b (by linarith)
  have hS₀ : Dense (delay t₀ ⁻¹' S) := hS.preimage (f := delay t₀) (delayHomeo W t₀).isOpenMap
  obtain ⟨Z, hZ⟩ := exists_slab hS₀ hh hfar
  have hcD : ∀ e ∈ core x₀ h, e ∈ D := fun e k => hcyl e (by
    rw [abs_le]; constructor <;> linarith [k.1.1, k.1.2]) k.2
  have hZD : ∀ e ∈ Z, e ∈ D := fun e k => hcyl e (by linarith [(hZ.time e k).2]) (hZ.place e k)
  have h0c : ((0 : ℝ), x₀) ∈ core x₀ h := ⟨⟨by linarith, hh⟩, mem_ball_self (by linarith)⟩
  obtain ⟨⟨z₁, hz₁, k1⟩, z₂, hz₂, k2⟩ := hZ.cover _ h0c
  have hz₁₂ : Before z₁ z₂ := k1.trans k2
  -- the images of the samples close to the region
  have hbt : ∀ e ∈ D, delay t₀ e ∈ S → ∀ᶠ n in atTop, Before (φ (ψ₁ n) p') (φ (ψ₁ n) (delay t₀ e)) ∧
      Before (φ (ψ₁ n) (delay t₀ e)) (φ (ψ₁ n) q') := fun e k1 k2 =>
    (((H.comp hψ₁).before _ hp' _ k2 k1.1).and ((H.comp hψ₁).before _ k2 _ hq' k1.2))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (((Set.Finite.eventually_all hZ.finite).2 fun w hw =>
    hbt w (hZD w hw) (hZ.subset hw)).and ((H.comp hψ₁).before _ (hZ.subset hz₁) _ (hZ.subset hz₂)
      (before_delay.2 hz₁₂)))
  -- the pairs with the least distance
  set y : ℕ → ℝ × W → ℝ × X := fun n e => φ (ψ₁ (n + n₀)) (delay t₀ e)
  set P : ℕ → ℝ × X := fun n => φ (ψ₁ (n + n₀)) p'
  set Q : ℕ → ℝ × X := fun n => φ (ψ₁ (n + n₀)) q'
  have hy : ∀ n, ∀ w ∈ Z, Before (P n) (y n w) ∧ Before (y n w) (Q n) := fun n =>
    (hn₀ (n + n₀) (by omega)).1
  have hy' : ∀ n, Before (y n z₁) (y n z₂) := fun n => (hn₀ (n + n₀) (by omega)).2
  have hPQ : ∀ n, Before (P n) (Q n) ∧ (Q n).1 - (P n).1 < β / 100 ∧
      margin (P n) (Q n) < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨k1, k2, k3⟩ := h1 (n + n₀)
    refine ⟨k1, k2, k3.trans_le (one_div_le_one_div_of_le (by positivity) ?_)⟩
    push_cast; linarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
  choose a₁ b₁ m1 m2 m3 m4 using fun n => exists_minimal_pair (T := y n '' Z) (p := P n) (a := P n) (b := Q n)
    (r := β / 50) (by rw [dist_self]; positivity) (by
      have := dist_le_of_between (hPQ n).1.causal (.refl _); linarith [(hPQ n).2.1]) (by
      rintro _ ⟨w, hw, rfl⟩; exact ⟨(hy n w hw).1.causal, (hy n w hw).2.causal⟩)
  have hab₁ : ∀ n, Before (a₁ n) (b₁ n) := fun n =>
    ((m3 n _ ⟨z₁, hz₁, rfl⟩).1.trans_before (hy' n)).trans_causal (m3 n _ ⟨z₂, hz₂, rfl⟩).2
  have hgap : ∀ n, (b₁ n).1 - (a₁ n).1 ≤ β / 25 := fun n => by
    have k1 := (le_max_left _ _).trans (Prod.dist_eq (x := a₁ n) (y := P n) ▸ m1 n)
    have k2 := (le_max_left _ _).trans (Prod.dist_eq (x := b₁ n) (y := P n) ▸ m2 n)
    rw [Real.dist_eq, abs_le] at k1 k2
    linarith
  have hlim : Tendsto (fun n => ((b₁ n).1 - (a₁ n).1) ^ 2 - dist (a₁ n).2 (b₁ n).2 ^ 2) atTop (𝓝 0) := by
    have k0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * (β / 50)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (β / 50)
    refine squeeze_zero (fun n => (lorentz_pos (hab₁ n)).le) (fun n => ?_) k0
    refine (m4 n (P n) (Q n) (by rw [dist_self]; positivity) (by
      have := dist_le_of_between (hPQ n).1.causal (.refl _); linarith [(hPQ n).2.1]) (by
      rintro _ ⟨w, hw, rfl⟩; exact ⟨(hy n w hw).1.causal, (hy n w hw).2.causal⟩)).trans ?_
    obtain ⟨k1, k2, k3⟩ := hPQ n
    have k4 := dist_nonneg (x := (P n).2) (y := (Q n).2)
    have k5 : lorentz (P n) (Q n) = margin (P n) (Q n) * ((Q n).1 - (P n).1 + dist (P n).2 (Q n).2) := by
      simp only [lorentz, margin]; ring
    have k6 : 0 < margin (P n) (Q n) := sub_pos.2 k1
    have k1 : dist (P n).2 (Q n).2 < (Q n).1 - (P n).1 := k1
    rw [k5]
    exact mul_le_mul k3.le (by linarith) (by linarith) (by positivity)
  obtain ⟨ψ₂, hψ₂, o, C, A, v₀, ρ, K, N, τ, hNβ, hτ⟩ := hmag a₁ b₁ hab₁ (fun n => (hgap n).trans (by linarith)) hlim
  set P₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) := (-1 / 2, -1 / 2, 0)
  set Q₀ : ℝ × ℝ × EuclideanSpace ℝ (Fin d) := (1 / 2, 1 / 2, 0)
  set y' : ℕ → ℝ × W → ℝ × X := fun n e => delay (-τ n) (y (ψ₂ n) e) with hy'def
  set P' : ℕ → ℝ × X := fun n => delay (-τ n) (P (ψ₂ n))
  have ha₁ : ∀ n, N.event n P₀ = delay (-τ n) (a₁ (ψ₂ n)) := fun n => by
    rw [(hτ n).1]; exact (delay_neg_delay (p := N.event n P₀)).symm
  have hb₁ : ∀ n, N.event n Q₀ = delay (-τ n) (b₁ (ψ₂ n)) := fun n => by
    rw [(hτ n).2]; exact (delay_neg_delay (p := N.event n Q₀)).symm
  have hν : N.ν₀ ≤ 2 * (β / 25) := by
    refine le_of_tendsto N.tendsto_ν (Eventually.of_forall fun n => ?_)
    obtain ⟨k1, k2⟩ := hτ n
    have k3 : (b₁ (ψ₂ n)).1 - (a₁ (ψ₂ n)).1 = (N.μ n + N.ν n) / 2 := by
      rw [k1, k2]; simp only [Magnified.event, Magnified.t, P₀, Q₀]; ring
    linarith [hgap (ψ₂ n), N.μ_pos n]
  have hdom : ∀ {v : ℝ}, |v| = 1 / 2 → v ∈ N.dom := fun {v} hv => by
    change |N.ν₀ * v| < N.β
    rw [abs_mul, abs_of_nonneg N.ν₀_nonneg, hv, hNβ]; linarith
  have hP₀ : P₀.2.1 ∈ N.dom := hdom (by norm_num [P₀, abs_div])
  have hQ₀ : Q₀.2.1 ∈ N.dom := hdom (by norm_num [Q₀])
  -- the facts about the images in the coordinates
  have e1 : ∀ n, ∀ w ∈ Z, Causal (N.event n P₀) (y' n w) ∧ Causal (y' n w) (N.event n Q₀) := fun n w hw => by
    rw [ha₁, hb₁, causal_delay, causal_delay]; exact m3 _ _ ⟨w, hw, rfl⟩
  have e2 : ∀ {n : ℕ} {w : ℝ × W}, Before (P (ψ₂ n)) (y (ψ₂ n) w) → Before (y (ψ₂ n) w) (Q (ψ₂ n)) →
      dist (y' n w) (P' n) ≤ β / 100 := fun {n w} k1 k2 => by
    rw [dist_delay]; exact (dist_le_of_between k1.causal k2.causal).trans (hPQ _).2.1.le
  have e3 : ∀ n, dist (N.event n P₀) (P' n) ≤ β / 50 := fun n => by rw [ha₁, dist_delay]; exact m1 _
  have e4 : ∀ᶠ n in atTop, N.a n ^ 2 = lorentz (N.event n P₀) (N.event n Q₀) := by
    filter_upwards [N.eventually_mem le_rfl tendsto_const_nhds tendsto_const_nhds hP₀ hQ₀] with n k
    have k2 : N.val n P₀ Q₀ = 0 := (map_zero (C.form A (N.args n P₀ Q₀) (0, 0)))
    rw [N.lorentz_event k, k2]; norm_num [P₀, Q₀]
  have hmem : ∀ e ∈ D, delay t₀ e ∈ S → ∀ᶠ n in atTop, Before (P (ψ₂ n)) (y (ψ₂ n) e) ∧
      Before (y (ψ₂ n) e) (Q (ψ₂ n)) := fun e k1 k2 =>
    (tendsto_add_atTop_nat n₀ |>.comp hψ₂.tendsto_atTop).eventually (hbt e k1 k2)
  set ψ : ℕ → ℕ := fun n => ψ₁ (ψ₂ n + n₀) with hψdef
  have hψ : StrictMono ψ := fun i j hij => hψ₁ (by have := hψ₂ hij; omega)
  have hsam : N.Samples l (delay t₀ ⁻¹' S) D y' :=
    { before := fun a ha b hb k => hl (((H.comp hψ).before _ ha _ hb (before_delay.2 k)).mono fun n k =>
        before_delay.2 k)
      spacelike := fun a ha b hb k => hl (((H.comp hψ).spacelike _ ha _ hb (spacelike_delay.2 k)).mono fun n k =>
        spacelike_delay.2 k)
      near := fun e ⟨he, heD⟩ => hl (by
        have k0 : (0 : ℝ) ∈ N.dom := N.zero_mem_dom
        filter_upwards [hmem e heD he, N.eventually_mem le_rfl (tendsto_const_nhds (x := ((0, 0, 0) : ℝ × ℝ × _)))
          tendsto_const_nhds k0 hP₀] with n k1 k2
        have k3 := e2 k1.1 k1.2
        have k4 := e3 n
        have k5 := (N.lorentz_event k2)
        have k6 : N.val n (0, 0, 0) P₀ = 0 := map_zero (C.form A (N.args n (0, 0, 0) P₀) (0, 0))
        have k7 : (N.event n ((0, 0, 0) : ℝ × ℝ × EuclideanSpace ℝ (Fin d))).2 =
            (extChartAt (𝓡 (d + 1)) o).symm (C.axis (N.θ n) 0) := by
          simp [Magnified.event, Magnified.s, RayChart.point_zero]
        have k8 : (N.event n ((0, 0, 0) : ℝ × ℝ × EuclideanSpace ℝ (Fin d))).1 = 0 := by
          simp [Magnified.event, Magnified.t]
        have k9 : |(N.event n P₀).1| ≤ β / 50 := by
          have i1 : (N.event n Q₀).1 = -(N.event n P₀).1 := by
            simp only [Magnified.event, Magnified.t, P₀, Q₀]; ring
          have i2 := hgap (ψ₂ n)
          have i3 : (N.event n Q₀).1 - (N.event n P₀).1 = (b₁ (ψ₂ n)).1 - (a₁ (ψ₂ n)).1 := by
            rw [ha₁, hb₁]; exact add_sub_add_left_eq_sub _ _ _
          have i4 := (hab₁ (ψ₂ n)).lt
          rw [abs_le]; constructor <;> linarith
        rw [k6] at k5
        simp only [lorentz, k7, k8, sub_zero] at k5
        have k10 : dist ((extChartAt (𝓡 (d + 1)) o).symm (C.axis (N.θ n) 0)) (N.event n P₀).2 ≤ β / 50 := by
          refine le_trans ?_ k9
          rw [← sq_le_sq₀ dist_nonneg (abs_nonneg _), sq_abs]
          have := pow_pos (N.a_pos n) 2
          simp only [P₀] at k5 ⊢
          linarith
        rw [Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at k3 k4
        obtain ⟨⟨i1, i2⟩, i3⟩ := k3
        obtain ⟨⟨i4, i5⟩, i6⟩ := k4
        obtain ⟨i7, i8⟩ := abs_le.1 k9
        refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩
        · rw [hNβ]; linarith
        · rw [hNβ]; linarith
        · rw [hNβ]
          have j1 := dist_triangle ((extChartAt (𝓡 (d + 1)) o).symm (C.axis (N.θ n) 0)) (N.event n P₀).2 (y' n e).2
          have j2 := dist_triangle_right (N.event n P₀).2 (y' n e).2 (P' n).2
          linarith) }
  -- the limits
  have hlimit : ∀ w ∈ delay t₀ ⁻¹' S, w ∈ core x₀ h ∨ w ∈ Z → ∃ R : N.wave.Point, N.TendsTo l y' w R := by
    intro w hw hwc
    have k : ∀ᶠ n in (l : Filter ℕ), Causal (N.event n P₀) (y' n w) ∧ Causal (y' n w) (N.event n Q₀) := by
      rcases hwc with k | k
      · obtain ⟨⟨a, a1, a2⟩, b, b1, b2⟩ := hZ.cover w k
        filter_upwards [hsam.before _ (hZ.subset a1) _ hw a2, hsam.before _ hw _ (hZ.subset b1) b2] with n i1 i2
        exact ⟨(e1 n a a1).1.trans i1.causal, i2.causal.trans (e1 n b b1).2⟩
      · exact Eventually.of_forall fun n => e1 n w k
    obtain ⟨R, b, k1, k2, -⟩ := N.exists_tendsto_event (P := ⟨P₀, hP₀⟩) (Q := ⟨Q₀, hQ₀⟩) hl k
    exact ⟨R, fun n => (b n).1, WaveForm.isInducing_val.tendsto_nhds_iff.1 k1, k2⟩
  classical
  let f : ℝ × W → N.wave.Point := fun w => if k : ∃ R : N.wave.Point, N.TendsTo l y' w R then k.choose else ⟨P₀, hP₀⟩
  have hf : ∀ w ∈ delay t₀ ⁻¹' S, w ∈ core x₀ h ∨ w ∈ Z → N.TendsTo l y' w (f w) := fun w hw hwc => by
    have k := hlimit w hw hwc
    simp only [f, dite_eq_left k]
    exact k.choose_spec
  refine ⟨t₀, x₀, h, fun e k => ⟨c1.trans_before (hcD e k).1, (hcD e k).2.trans_causal c2⟩, ψ, hψ, o, C, A, v₀, ρ, K, N,
    fun n => -τ n, D, Z, f, e, ?_⟩
  exact
    { target := hX.shortestPaths
      le_atTop := hl
      e_pos := he
      extends_target := hext.mono (by rw [hNβ]; linarith)
      source := hW.shortestPaths
      nonBranching := hW.locallyNonBranching.nonBranching hW.shortestPaths
      threePoints := threePoints_of_chartedSpace hd
      dense := hS₀
      related := fun a ha b hb hne => by
        have k := hrel _ ha _ hb fun k => hne (by
          simpa only [delay_neg_delay] using congrArg (delay (-t₀)) k)
        simpa only [before_delay, spacelike_delay] using k
      extendable := hr₁'.mono (ball_subset_ball hhr)
      samples := hsam
      slab := hZ
      mem_nhds := fun e k1 k2 => hDo.mem_nhds (hcyl e k1 k2)
      lim := hf
      not_null := by
        refine N.not_null_of_minimal hX.shortestPaths hl hZ.finite ⟨z₁, hz₁⟩ (y := y')
          (fun w hw => hf w (hZ.subset hw) (.inr hw)) (show 0 < β / 100 by positivity) ?_
        filter_upwards [hl e4] with n k1 a b ⟨w, hw, k2⟩ ⟨w', hw', k3⟩ k4
        have i1 := e2 (hy (ψ₂ n) w hw).1 (hy (ψ₂ n) w hw).2
        have i2 := e2 (hy (ψ₂ n) w' hw').1 (hy (ψ₂ n) w' hw').2
        have i3 := dist_triangle a (y' n w) (P' n)
        have i4 := dist_triangle b (y' n w') (P' n)
        have k5 := m4 (ψ₂ n) (delay (τ n) a) (delay (τ n) b) (by
          rw [← dist_delay (s := -τ n), delay_neg_delay]; linarith) (by
          rw [← dist_delay (s := -τ n), delay_neg_delay]; linarith) (by
          rintro _ ⟨w, hw, rfl⟩
          rw [← causal_delay (s := -τ n), ← causal_delay (s := -τ n) (q := delay (τ n) b), delay_neg_delay,
            delay_neg_delay]
          exact k4 w hw)
        rw [k1, ha₁, hb₁, lorentz_delay]
        rwa [lorentz_delay] at k5 }

/-- The limit map of the samples in the slab satisfies the assumptions of Proposition 6.3. -/
theorem Magnified.Setting.data {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {X : Type} [MetricSpace X] [ChartedSpace E X] {o : X} {C : RayChart E o} {A : F →L[ℝ] E}
    {v₀ : E} {ρ K : ℝ} [FiniteDimensional ℝ F] {W : Type} [MetricSpace W] [CompactSpace W] {N : Magnified C A v₀ ρ K}
    {l : Ultrafilter ℕ} {S D Z : Set (ℝ × W)} {φ : ℕ → ℝ × W → ℝ × X} {x₀ : W} {h e : ℝ} {f : ℝ × W → N.wave.Point}
    (G : N.Setting l S D Z φ x₀ h e f) :
    Extension.Data (@Magnified.order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N (FiniteDimensional.proper ℝ F) G.target) f
      (S ∩ core x₀ h) (core x₀ h) where
  isOpen := isOpen_core
  subset := inter_subset_right
  dense := by
    rw [inter_comm]; exact G.dense.open_subset_closure_inter isOpen_core
  before a ha b hb k := G.before ha.1 ha.2 hb.1 hb.2 k
  spacelike a ha b hb k k' := by
    obtain ⟨a', a1, a2⟩ := G.lim a ha.1 (.inl ha.2)
    obtain ⟨b', b1, b2⟩ := G.lim b hb.1 (.inl hb.2)
    obtain ⟨n, c1, c2, c3, c4⟩ := ((N.eventually_before G.le_atTop a1 b1 (f a).2 (f b).2 k').and (a2.and (b2.and
      (G.samples.spacelike a ha.1 b hb.1 k)))).exists
    rw [c2, c3] at c1
    exact c4.not_causal c1.causal

/-- Proposition 8.2 without the statement that the map is conformal. The function `χ n` gives the event with given
coordinates. The images of the samples in the region converge to the values of `Ψ`, along an ultrafilter. -/
theorem exists_embedding (hd : 2 ≤ d') (hW : IsClosedRiemannian d' W) (hX : IsClosedRiemannian (d + 1) X)
    (hS : Dense S) (hrel : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Before p q ∨ Before q p ∨ Spacelike p q) (H : Preserves S φ)
    (hp : p ∈ S) (hq : q ∈ S) (hpq : Before p q) (hm : ∀ ε > 0, ∃ᶠ n in atTop, margin (φ n p) (φ n q) < ε)
    {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ O : Set (ℝ × W), IsOpen O ∧ O.Nonempty ∧ _root_.IsPreconnected O ∧ (∀ e ∈ O, Before p e ∧ Before e q) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (o : X) (C : RayChart (EuclideanSpace ℝ (Fin (d + 1))) o)
        (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (v₀ : EuclideanSpace ℝ (Fin (d + 1)))
        (ρ K : ℝ) (N : Magnified C A v₀ ρ K) (τ : ℕ → ℝ) (Ψ : ℝ × W → N.wave.Point),
        ContinuousOn Ψ O ∧ InjOn Ψ O ∧ (∀ a ∈ O, ∀ b ∈ O, Before a b ↔ N.wave.Before (Ψ a) (Ψ b)) ∧
        ∀ e ∈ S, e ∈ O → N.TendsTo l (fun n e => delay (τ n) (φ (ψ n) e)) e (Ψ e) := by
  have := hW.compact
  obtain ⟨t₀, x₀, h, h1, ψ, hψ, o, C, A, v₀, ρ, K, N, τ, D, Z, f, ε, G⟩ :=
    exists_setting hd hW hX hS hrel H hp hq hpq hm hl
  have := FiniteDimensional.proper ℝ (EuclideanSpace ℝ (Fin d))
  obtain ⟨Ψ, k1, k2, k3, k4, -⟩ := G.data.exists_extension (hW.wide hd)
  have hh := G.slab.pos
  have hc := continuous_delay (X := W) (-t₀)
  refine ⟨delay (-t₀) ⁻¹' core x₀ h, isOpen_core.preimage hc, ⟨delay t₀ (0, x₀), ?_⟩, ?_, fun e he => ?_, ψ, hψ, o, C,
    A, v₀, ρ, K, N, τ, fun e => Ψ (delay (-t₀) e), k2.comp hc.continuousOn fun _ k => k, fun a ha b hb k => ?_,
    fun a ha b hb => ?_, fun e he heO => ?_⟩
  · rw [mem_preimage, delay_neg_delay]; exact ⟨⟨by linarith, hh⟩, mem_ball_self (by linarith)⟩
  · have k : _root_.IsPreconnected (core x₀ h) := isPreconnected_Ioo.prod (isPreconnected_ball' G.source _ _)
    exact k.preimage_of_isOpenMap (delayHomeo W (-t₀)).injective (delayHomeo W (-t₀)).isOpenMap fun e _ =>
      ⟨delay t₀ e, delay_neg_delay⟩
  · have k := h1 _ he; rwa [delay_delay_neg] at k
  · simpa only [delay_delay_neg] using congrArg (delay t₀) (k3 ha hb k)
  · rw [← before_delay (s := -t₀)]; exact k4 _ ha _ hb
  · have he' : delay (-t₀) e ∈ delay t₀ ⁻¹' S := by rwa [mem_preimage, delay_delay_neg]
    obtain ⟨a, a1, a2⟩ := G.lim _ he' (.inl heO)
    rw [← k1 ⟨he', heO⟩] at a1
    exact ⟨a, a1, by simpa only [delay_delay_neg] using a2⟩

end PhysicalMemory
