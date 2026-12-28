module

public import PhysicalMemory.CATGrid
public import PhysicalMemory.CATStraighten
public import PhysicalMemory.GeodesicSegment
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Homotopic shortest paths coincide under local comparison

A homotopy gives a continuous family of polygons of uniformly bounded
length, with arbitrarily short edges. On each of the two shortest paths
the polygon is already straight. The two sampled paths therefore agree,
which rules out any positive distance between them at a given time.
-/

@[expose] public section

namespace PhysicalMemory.LocalCATZero

open Set Metric

variable {X : Type} [MetricSpace X] {L : ℝ} {γ δ : ℝ → X} {N : ℕ}

private theorem path {p q : X} (hγ : IsRay γ 0 L) (hL : 0 ≤ L)
    (a : γ 0 = p) (b : γ L = q) : ∃ c : Path p q, ∀ s : unitInterval, c s = γ (s*L) := by
  have hc : Continuous (fun s : unitInterval => γ (s*L)) :=
    hγ.continuousOn.comp_continuous (f := fun s : unitInterval => s*L) (by fun_prop)
      fun s => ⟨mul_nonneg s.2.1 hL, mul_le_of_le_one_left hL s.2.2⟩
  exact ⟨⟨⟨_, hc⟩, by simpa using a, by simpa using b⟩, fun s => rfl⟩

private theorem straight (hγ : IsRay γ 0 L) (hL : 0 ≤ L) (hn : 0 < N)
    {P : ℕ → X} (e : ∀ i ≤ N, P i = γ (i*L/N)) (i : ℕ) (hi : i+2 ≤ N) :
    Divides (P i) (P (i+2)) (1/2) (P (i+1)) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  rw [e i (by omega), e _ hi, e (i+1) (by omega),
    show ↑(i+1 : ℕ)*L/N = (i*L/N + ↑(i+2 : ℕ)*L/N)/2 by push_cast; ring]
  apply divides_ray hγ (by positivity)
  · gcongr
    omega
  · rw [div_le_iff₀ hn', mul_comm L]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hL

/-- Every parameter is within the maximum edge length of a sampled point. -/
private theorem near (hγ : IsRay γ 0 L) (hL : 0 ≤ L) (hn : 0 < N)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ i < N, dist (γ (i*L/N)) (γ (↑(i+1 : ℕ)*L/N)) ≤ ε)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    ∃ s ∈ Icc 0 L, |t-s| ≤ ε ∧ ∃ i ≤ N, s = i*L/N := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  let u (i : ℕ) := i*L/N
  have last : u N = L := by unfold u; field_simp
  have mem (i) (hi : i ≤ N) : u i ∈ Icc 0 L := by
    refine ⟨by unfold u; positivity, ?_⟩
    rw [← last]
    unfold u
    gcongr
  suffices ∀ n ≤ N, t ≤ u n → ∃ i ≤ n, |t-u i| ≤ ε by
    obtain ⟨i, hi, h⟩ := this N le_rfl (last.symm ▸ ht.2)
    exact ⟨u i, mem i hi, h, i, hi, rfl⟩
  intro n
  induction n with
  | zero =>
    intro _ h
    have hz : u 0 = 0 := by simp [u]
    exact ⟨0, le_rfl, by rw [le_antisymm h (hz.symm ▸ ht.1), sub_self, abs_zero]; exact hε.le⟩
  | succ n ih =>
    intro hi h
    rcases le_total t (u n) with h' | h'
    · obtain ⟨i, hi, e⟩ := ih (by omega) h'
      exact ⟨i, by omega, e⟩
    · have d := he n hi
      rw [hγ _ (mem n (by omega)) _ (mem (n+1) hi)] at d
      refine ⟨n, by omega, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr h')]
      exact (sub_le_sub h (le_refl (u n))).trans ((le_abs_self _).trans d)

theorem unique [ProperSpace X] [SimplyConnectedSpace X] (h : LocalCATZero X)
    (hs : ShortestPaths X) (p q : X) : ¬ TwoPaths p q := by
  intro htwo
  obtain ⟨γ, δ, hγ, hδ, a, a', b, b', t, ht, ne⟩ := htwo.exists_rays hs
  have hL : 0 ≤ dist p q := dist_nonneg
  obtain ⟨α, hα⟩ := path hγ hL a b
  obtain ⟨β, hβ⟩ := path hδ hL a' b'
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic α β
  obtain ⟨R, _, grid⟩ := h.grid hs hγ hδ H.toContinuousMap H.source H.target
    (fun s => (H.apply_zero s).trans (hα s)) (fun s => (H.apply_one s).trans (hβ s)) hL
  obtain ⟨r, hr, cmp⟩ := h.uniform p R
  obtain ⟨N, ε, P, hn, hε, hsmall, hR, G⟩ :=
    grid _ (lt_min (show 0 < r/5 by positivity) (half_pos (dist_pos.mpr ne)))
  obtain ⟨hr', hd⟩ := lt_min_iff.mp hsmall
  have loc : ∀ x ∈ closedBall p (N*ε), CATOn (ball x (5*ε)) := fun x hx =>
    (cmp x (closedBall_subset_closedBall hR hx)).mono (ball_subset_ball (by linarith))
  have same := CATOn.straighten hs hε loc P G.start G.finish G.cont G.step (by
    rintro _ (rfl | rfl)
    · exact straight hγ hL hn G.left
    · exact straight hδ hL hn G.right)
  obtain ⟨s, hs', hts, i, hi, rfl⟩ := near hγ hL hn hε (by
    intro i hi
    rw [← G.left i hi.le, ← G.left (i+1) hi]
    exact G.step 0 i hi) ht
  have e := (G.left i hi).symm.trans ((same i hi).trans (G.right i hi))
  have d := dist_triangle (γ t) (γ (i*dist p q/N)) (δ t)
  rw [hγ _ ht _ hs', abs_sub_comm, e, hδ _ hs' _ ht] at d
  linarith

end PhysicalMemory.LocalCATZero
