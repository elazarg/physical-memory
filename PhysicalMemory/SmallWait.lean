module

public import PhysicalMemory.ModelPtolemy
public import PhysicalMemory.SmallComparison
public import PhysicalMemory.WaitDiagonals

/-!
# A uniform bound on small waits

The model square with diagonals D and side s satisfies
vs k D = 2 * vs k s. For a successful wait the mean of each
opposite pair of sides is strictly below D − h/2. The product
identity and Ptolemy give the strict comparison with the square
without solving for s.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real Set Filter Topology Metric Manifold Bundle

variable {k : ℝ}

private theorem pair_bound {a b s : ℝ} (hp : 0 ≤ a+b) (hl : (a+b)/2 < s)
    (hs : Short k s) : 2 * (sn k (a/2) * sn k (b/2)) < vs k s := by
  have h := vs_strictMono (k := k) (by positivity) hl (fun hk => (hs.2 hk).le)
  rw [add_div, vs_add] at h
  have h' := vs_nonneg (k := k) (a/2-b/2)
  rw [vs_sub] at h'
  linarith only [h,h']

private theorem square_identity (k D : ℝ) : vs k D = 2 * (sn k (D/2) * sn k (D/2)) := by
  have h := vs_add (k := k) (D/2) (D/2)
  rw [add_halves] at h
  linarith only [h, sq_sn (k := k) (D/2)]

variable {X : Type} [MetricSpace X] [Nonempty X] {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

/-- Every placement is covered by the same radius. Only the two diagonal
distances are restricted in the experiment. The strict inequalities
on the side sums put the other distances inside the comparison ball. -/
theorem small_wait (hX : IsClosedRiemannian d X) (hk : k ≠ 0)
    (hK : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ k) :
    ∀ᶠ D in 𝓝[>] (0:ℝ), ∀ h, 0 ≤ h → Bounded X D h → vs k D < 2 * vs k (D-h/2) := by
  have := hX.compact
  obtain ⟨r, hr, hshort, hchord⟩ := hX.small_chords hK
  obtain ⟨δ, hδ, hu⟩ := hX.locallyUniquePaths.uniform
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hr) hδ)] with D hD
  obtain ⟨hDr,hDδ⟩ := lt_min_iff.mp hD.2
  intro h hh he
  have hs : Short k (D-h/2) := hshort.mono (by linarith [bounded_lt hh he]) (by linarith)
  obtain ⟨A, B, C, x, hab, hcx, h₁, h₂⟩ :=
    he.diagonals hX.toComplete (fun p q ht => hu p q (ht.trans hDδ)) hh
  have ha : A ∈ ball C r := mem_ball.mpr (by linarith [dist_nonneg (x := B) (y := x)])
  have hb : B ∈ ball C r := mem_ball'.mpr (by linarith [dist_nonneg (x := A) (y := x)])
  have hx : x ∈ ball C r := mem_ball'.mpr (by linarith)
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (m : X) (hm : Divides C x t m) : m ∈ ball C r :=
    mem_ball'.mpr (by linarith [hm.add_eq, dist_nonneg (x := m) (y := x)])
  have hp := (hchord C).ptolemy hk hX.shortestPaths ha hb (mem_ball_self hr) hx hm
    (fun a ha b hb h => hshort.mono h (by
      linarith [dist_triangle_right a b C, mem_ball.mp ha, mem_ball.mp hb]))
  rw [hab, hcx] at hp
  have upper {a b : ℝ} (hn : 0 ≤ a+b) (h' : a+b < 2*(D - h/2)) :=
    pair_bound hn (by linarith only [h']) hs
  rw [square_identity]
  linarith only [hp, upper (a := dist A C) (b := dist B x) (by positivity) (by linarith),
    upper (a := dist C B) (b := dist A x) (by positivity) (by linarith)]

end PhysicalMemory.FourPoint
