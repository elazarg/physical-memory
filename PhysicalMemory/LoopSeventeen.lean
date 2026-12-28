module

public import PhysicalMemory.LoopSeventeenBigon
public import PhysicalMemory.LoopSeventeenDerivative
public import PhysicalMemory.LoopSeventeenOpposite
public import PhysicalMemory.LoopSeventeenSimply
public import PhysicalMemory.SeventeenScheduleGeneral

/-!
# The seventeen operations on complete manifolds of dimension at least two

We use two shortest paths with the same endpoints. Such a pair exists
if the manifold is closed or has nontrivial fundamental group.
If their midpoints are closer than the full length, shortening one
path gives a placement. Otherwise the first distance at which shortest
paths from a fixed point split is attained. The midpoints are then
opposite and we can perturb one register off the circle. Neither case
requires a curvature hypothesis.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Bundle

variable {X : Type} [MetricSpace X]

namespace LoopSeventeen

private theorem through_middle (hS : ShortestPaths X) {p q m : X} (hm : Divides p q (1/2) m) :
    ∃ α : ℝ → X, α 0 = p ∧ α (dist p q) = q ∧ α (dist p q/2) = m ∧ IsRay α 0 (dist p q) := by
  obtain ⟨γ,h₀,h₁,hγ⟩ := hS p m
  have h : dist p q = dist p m + dist m q := by rw [hm.1, hm.2]; ring
  obtain ⟨α,hp,hq,he,hα⟩ := hS.exists_extension h h₀ h₁ hγ
  refine ⟨α,hp,hq,?_,hα⟩
  rw [show dist p q / 2 = dist p m by rw [hm.1]; ring]
  exact (he ⟨dist_nonneg,le_rfl⟩).trans h₁

private theorem distinct (hN : NonBranching X) {α β : ℝ → X} {L a : ℝ}
    (ha : 0 < a) (hb : 2*a < L) (hα : IsRay α 0 L) (hβ : IsRay β 0 L)
    (hp : α 0 = β L) (hne : α (L/2) ≠ β (L/2)) : α a ≠ β (L-a) := by
  intro he
  have e : dist (α 0) (α a) = a := by rw [arc hα le_rfl ha.le (by linarith), sub_zero]
  have ne : α 0 ≠ α a := dist_pos.mp (e.symm ▸ ha)
  apply hne
  have h := hN (α 0) (α a) (α (L/2)) (β (L/2)) ne (by
    rw [e, arc hα le_rfl (by linarith) (by linarith), arc hα ha.le (by linarith) (by linarith)]
    ring) (by
    rw [e, hp, he, dist_comm (β L), dist_comm (β (L-a)),
      arc hβ (by linarith) (by linarith) le_rfl, arc hβ (by linarith) (by linarith) (by linarith)]
    ring)
  apply dist_eq_zero.mp
  rw [← h, arc hα ha.le (by linarith) (by linarith), he, dist_comm (β (L-a)),
    arc hβ (by linarith) (by linarith) (by linarith), show L/2-a-(L-a-L/2) = 0 by ring, abs_zero]

end LoopSeventeen

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] [Nonempty X]

open LoopSeventeen

namespace Seventeen

/-- A pair of distinct midpoints whose distance is strictly shorter
than the distance between the endpoints suffices. -/
theorem of_close_midpoints (hX : IsCompleteRiemannian d X)
    {p q m n : X} (hm : Divides p q (1/2) m) (hn : Divides p q (1/2) n)
    (hne : m ≠ n) (hlt : dist m n < dist p q) :
    Possible (World.rest X) program values := by
  have hn' : Divides q p (1/2) n := by
    unfold Divides
    rw [dist_comm q n, dist_comm q p, dist_comm n p, hn.1, hn.2]
    constructor <;> ring
  obtain ⟨α,hα₀,hα₁,hαm,hα⟩ := through_middle hX.shortestPaths hm
  obtain ⟨β,hβ₀,hβ₁,hβn,hβ⟩ := through_middle hX.shortestPaths hn'
  rw [dist_comm q p] at hβ₁ hβn hβ
  let a := dist p q/2 - (dist p q - dist m n)/32
  have ha : 0 < a := by unfold a; linarith [dist_nonneg (x := m) (y := n)]
  have hb : 2*a < dist p q := by unfold a; linarith
  have hpa : dist p (α a) = a := by
    simpa only [hα₀,sub_zero] using arc hα le_rfl ha.le (by linarith)
  have haq : dist (α a) q = dist p q - a := by
    simpa only [hα₁] using arc hα ha.le (by linarith) le_rfl
  have hpb : dist p (α (2*a)) = 2*a := by
    simpa only [hα₀,sub_zero] using arc hα le_rfl (by positivity) hb.le
  have hbq : dist (α (2*a)) q = dist p q - 2*a := by
    simpa only [hα₁] using arc hα (by positivity) hb.le le_rfl
  have hab : dist (α a) (α (2*a)) = 2*a - a := arc hα ha.le (by linarith) hb.le
  have hp := hα₀.trans hβ₁.symm
  have hq := hα₁.trans hβ₀.symm
  have hnA : α a ≠ β (dist (α a) q) := by
    rw [haq]
    exact distinct (hX.locallyNonBranching.nonBranching hX.shortestPaths)
      ha hb hα hβ hp (by rwa [hαm, hβn])
  have hA : dist p (α a) + dist (α a) q = dist p q := by linarith
  obtain ⟨c,hc,h₁⟩ := angle hX hA (by linarith) (by linarith) hβ hβ₀ hnA
  have h₂ := angle_eq hX hA (B := α (2*a)) (by linarith) (by linarith) (by linarith)
    (by linarith) hβ hβ₀ h₁
  have hclose : dist (α (dist p q/2)) (β (dist p q/2)) + 16*(dist p q/2-a) < dist p q := by
    rw [hαm,hβn]
    unfold a
    linarith
  obtain ⟨A,B,C,y,z,h⟩ := bigon ha hb hα hβ hp hq hclose hc h₁ h₂
  exact sufficient h

/-- On any complete manifold of dimension at least two, it suffices
that one pair of points admits two different shortest paths. -/
theorem of_two_paths (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X)
    {x w : X} (ht : TwoPaths x w) :
    Possible (World.rest X) program values := by
  by_cases hop : ∀ p q m n : X, Divides p q (1/2) m → Divides p q (1/2) n →
      m ≠ n → dist m n = dist p q
  · exact opposite hd hX hop ht
  push Not at hop
  obtain ⟨p,q,m,n,hm,hn,hne,hdist⟩ := hop
  apply of_close_midpoints hX hm hn hne
  exact lt_of_le_of_ne (by linarith [dist_triangle m q n, dist_comm q n, hm.2, hn.2]) hdist

/-- For a closed connected manifold no topological hypothesis is needed.
All parts stay at rest. Only the values of reads are observed. -/
theorem closed (hd : 2 ≤ d) (hX : IsClosedRiemannian d X) :
    Possible (World.rest X) program values := by
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨q,ht⟩ := exists_two (by omega) hX p
  exact of_two_paths hd hX.toComplete ht

/-- If the outcome is impossible, contraction to any base point is
given by moving along the unique shortest paths to that point. -/
theorem contractible_of_impossible (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X)
    (h : ¬ Possible (World.rest X) program values) : ContractibleSpace X := by
  have := hX.proper
  obtain ⟨p⟩ := ‹Nonempty X›
  exact contractible_of_unique hX.shortestPaths p (fun _ ht => h (of_two_paths hd hX ht))

/-- The same test works on a complete manifold with a loop that cannot
be contracted, without assuming a shortest such loop exists. -/
theorem of_not_simplyConnected (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X)
    (ht : ¬ SimplyConnectedSpace X) :
    Possible (World.rest X) program values := by
  have := hX.proper
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨q,h⟩ := two_of_not_simplyConnected hX.shortestPaths ht p
  exact of_two_paths hd hX h

end Seventeen

end PhysicalMemory
