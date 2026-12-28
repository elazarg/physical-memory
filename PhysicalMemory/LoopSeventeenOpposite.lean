module

public import PhysicalMemory.LoopSeventeenCut
public import PhysicalMemory.SeventeenScheduleRing

/-!
# Seventeen operations when distinct midpoints are opposite

Fix p and choose a nearest point q with two shortest paths from p.
Put A and z at their midpoints, B at p, and C halfway from q to z. Moving y from q
to a nearby point on the sphere about B keeps By fixed. It strictly
increases Ay, since only q can extend the segment from B through A.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory.LoopSeventeen

open Bundle Manifold

variable {X : Type} [MetricSpace X] {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

theorem opposite [Nonempty X] (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X)
    (hop : ∀ p q a b : X, Divides p q (1/2) a → Divides p q (1/2) b → a ≠ b → dist a b = dist p q)
    {p q : X} (ht : TwoPaths p q) :
    Possible (World.rest X) Seventeen.program Seventeen.values := by
  obtain ⟨q,a,z,ha,hz,hn,hpq⟩ := radius_attained hX hop ht
  let r := radius X p / 4
  have hr : 0 < r := div_pos (radius_pos hX ht) (by norm_num)
  have hr' : radius X p = 4*r := by unfold r; ring
  have haz : dist a z = 4*r := (hop p q a z ha hz hn).trans (hpq.trans hr')
  have hpa : dist p a = 2*r := by linarith [ha.1]
  have haq : dist a q = 2*r := by linarith [ha.2]
  have hpz : dist p z = 2*r := by linarith [hz.1]
  have hqz : dist q z = 2*r := by rw [dist_comm]; linarith [hz.2]
  obtain ⟨c,hc⟩ := hX.shortestPaths.exists_divides q z (show (1/2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  have hcz : dist c z = r := by linarith [hc.2]
  have hcq : dist c q = r := by rw [dist_comm]; linarith [hc.1]
  have hca : dist c a = 3*r := by
    rw [dist_comm]
    linarith [dist_triangle a c z, dist_triangle_right a c q]
  obtain ⟨y,hpy,hne,hclose⟩ := nearby_sphere hd hX hop ht q hpq (show 0 < r / 4 by positivity)
  have hay : 2*r < dist a y := by
    by_contra! h
    have he : dist p a + dist a y = dist p y := by linarith [dist_triangle p a y]
    have huniq := extend_unique hX (x := p) (y := a) (by linarith) (dist_pos.1 (by linarith))
    exact hne (huniq.unique ⟨hpy,he⟩ ⟨hpq,ha.add_eq⟩)
  have close (w : X) : |dist w y - dist w q| < r / 4 :=
    (dist_dist_dist_le_right w y q).trans_lt hclose
  apply Seventeen.ring_possible a p c y z hr haz hpa hpz hca hcz
  · linarith
  · simpa only [haq] using close a
  · simpa only [hpq, hr'] using close p
  · simpa only [hcq] using close c

end PhysicalMemory.LoopSeventeen
