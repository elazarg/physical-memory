module

public import PhysicalMemory.DimensionFortyProgram
public import PhysicalMemory.DimensionTestThree

/-!
# Forty operations in Euclidean space

Place Z at (20,−20,0). At issue times 7, 30, 69 and 83 in the original
quarter-unit ticks, its four writes have the same rounded landing bounds
as the separate singleton writers in the 35-operation test. Put w far
enough away that the last reads still see zero.
-/

@[expose] public section

namespace PhysicalMemory.DimensionForty

open DimensionTest

def threads : Fin 8 → Space.Point :=
  Fin.cons ![20,-20,0] (fun i : Fin 7 => Space.threads (i.addNat 4))

def cells : Fin 11 → Space.Point := Fin.snoc Space.cells ![300,0,0]

private def oldTime (i : Fin 35) : ℕ :=
  if h : i.val < 4 then (![7,30,69,83] : Fin 4 → ℕ) ⟨i.val,h⟩ else Space.times i

private def base : Fin 40 → ℕ := extend 0 oldTime ![511,494,479,854]

-- Subdivide each tick into eight. Delay each read by half a tick and
-- allow an extra eighth of a tick of error on each one-way distance.
private def times (i : Fin 40) : ℕ :=
  8 * base i + match program.act i with
    | .read _ => 4
    | .write _ _ => 0

private def lo (i : Fin 8) (r : Fin 11) := 8 * Space.ticks (threads i) (cells r) - 1
private def hi (i : Fin 8) (r : Fin 11) := 8 * (Space.ticks (threads i) (cells r) + 1) + 1

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
private theorem valid : IntegerSchedule.Valid program lo hi times values := by
  unfold IntegerSchedule.Valid ReadsValue Program.Before
  decide +kernel

noncomputable def threadSite : Fin 8 → EuclideanSpace ℝ (Fin 3) := Space.place ∘ threads

noncomputable def cellSite : Fin 11 → EuclideanSpace ℝ (Fin 3) := Space.place ∘ cells

/-- The same times work after rescaling and allowing a distance error
of up to 1/32 of the scale, including at coincident sites. -/
theorem at_approximate_sites {X : Type} [MetricSpace X] [Nonempty X]
    (a : Fin 8 → X) (b : Fin 11 → X) {s : ℝ} (hs : 0 < s)
    (h : ∀ i r, |dist (a i) (b r) - s * dist (threadSite i) (cellSite r)| ≤ s/32) :
    ∃ E : Execution program (World.rest X), E.line = a ∧ E.regLine = b ∧ E.Produces values := by
  refine IntegerSchedule.at_sites program lo hi times values valid a b
    (show 0 < s/32 by positivity) ?_
  intro i r
  let n := Space.ticks (threads i) (cells r)
  have h₀ : (n : ℝ) * (1/4) ≤ dist (threadSite i) (cellSite r) ∧
      dist (threadSite i) (cellSite r) ≤ ((n+1 : ℕ) : ℝ) * (1/4) :=
    Space.bounds (threads i) (cells r)
  obtain ⟨hl, hu⟩ := abs_le.mp (h i r)
  push_cast at h₀
  change ((8*n-1 : ℕ) : ℝ) * (s/32) ≤ dist (a i) (b r) ∧
    dist (a i) (b r) ≤ ((8*(n+1)+1 : ℕ) : ℝ) * (s/32)
  constructor
  · by_cases hz : n = 0
    · simp [hz]
    rw [Nat.cast_sub (by omega : 1 ≤ 8*n)]
    push_cast
    linarith only [hl, mul_le_mul_of_nonneg_left h₀.1 hs.le]
  · push_cast
    linarith only [hu, mul_le_mul_of_nonneg_left h₀.2 hs.le]

theorem possible_three : Possible (World.rest (EuclideanSpace ℝ (Fin 3))) program values := by
  obtain ⟨E, -, -, he⟩ := at_approximate_sites threadSite cellSite one_pos
    (by intro i r; norm_num)
  exact ⟨E, he⟩

theorem possible_euclidean {d : ℕ} (hd : 3 ≤ d) :
    Possible (World.rest (EuclideanSpace ℝ (Fin d))) program values :=
  DimensionTest.possible_of_le hd possible_three

end PhysicalMemory.DimensionForty
