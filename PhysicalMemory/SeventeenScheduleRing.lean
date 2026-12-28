module

public import PhysicalMemory.SeventeenScheduleReads

/-!
# The seventeen operations with one register off a circle

Use the positions 0, 2, 5 for A, B, C on a circle of length eight,
with x at A and z at 4. A unit of arc has length d. Moving y away
from position 6 can increase Ay + By above six units. The excess
provides nine equal gaps in the time comparisons through x and y.
-/

@[expose] public section

namespace PhysicalMemory.Seventeen

/-- Here a, b, c are distances to y. The bounds include a branch of
length exactly d/4 attached at position 6. -/
theorem ring_schedule {d a b c : ℝ} (hd : 0 < d) (hgap : 6*d < a + b)
    (ha : |a - 2*d| ≤ d/4) (hb : |b - 4*d| ≤ d/4) (hc : |c - d| ≤ d/4) :
    ∃ t, Schedule 0 a (4*d) (2*d) b (2*d) (3*d) c d t := by
  -- Each comparison on the loop 0, 1, 7, 8, 2, 3, 9, 10, 11, 0 has gap δ.
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, 9*δ = a+b-6*d := ⟨(a+b-6*d)/9, by ring⟩
  have pos : 0 < δ := by linarith
  have small : δ < d/10 := by linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]
  refine ⟨![0, δ, 4*d+4*δ, 4*d+5*δ, 45*d/8, 23*d/4,
    0, 2*d+2*δ, 2*d+3*δ, 6*d+6*δ, 6*d+7*δ, 6*d+8*δ,
    7*d/8, 2*d, 3*d+2*δ, 3*d+3*δ, 3*d+4*δ], ?_⟩
  dsimp [Schedule]
  repeat' apply And.intro
  all_goals
    linarith only [hd, pos, small, hδ, (abs_le.mp ha).2, (abs_le.mp hc).1, (abs_le.mp hc).2]

/-- Keeping x at A, any such perturbation of y realizes the specified reads. -/
theorem ring_possible {X : Type} [MetricSpace X] [Nonempty X] (A B C y z : X)
    {d : ℝ} (hd : 0 < d) (haz : dist A z = 4*d)
    (hba : dist B A = 2*d) (hbz : dist B z = 2*d)
    (hca : dist C A = 3*d) (hcz : dist C z = d)
    (hgap : 6*d < dist A y + dist B y)
    (hay : |dist A y - 2*d| < d/4) (hby : |dist B y - 4*d| < d/4)
    (hcy : |dist C y - d| < d/4) : Possible (World.rest X) program values := by
  obtain ⟨t, ht⟩ := ring_schedule hd hgap hay.le hby.le hcy.le
  have hs : Schedule (dist A A) (dist A y) (dist A z) (dist B A) (dist B y) (dist B z)
      (dist C A) (dist C y) (dist C z) t := by
    rw [dist_self, haz, hba, hbz, hca, hcz]
    exact ht
  obtain ⟨E, -, -, he⟩ := hs.at_sites
  exact ⟨E, he⟩

end PhysicalMemory.Seventeen
