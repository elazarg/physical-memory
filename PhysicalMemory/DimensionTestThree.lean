module

public import PhysicalMemory.DimensionTestProgram
public import PhysicalMemory.ClockShift
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Sqrt

/-!
# The thirty-five operations at rest in Euclidean three-space

Use the integer coordinates `SPACE` of `checks/compact_check.py`, with four
ticks per unit of distance. Rounding each travel time either way to a whole
tick leaves all the required comparisons intact.
-/

@[expose] public section

namespace PhysicalMemory.DimensionTest

private abbrev Point := Fin 3 → ℤ

private def threads : Fin 11 → Point :=
  ![![26,95,34], ![0,0,0], ![-60,20,-35], ![0,0,0], ![16,10,-10],
    ![-5,-4,-13], ![-10,3,5], ![1,2,9], ![-1,11,1], ![2,-11,-1], ![100,-11,39]]

private def cells : Fin 10 → Point :=
  ![![14,36,27], ![13,-27,-47], ![-28,8,-13], ![-26,-20,17], ![17,9,-8],
    ![-2,-2,-12], ![-7,1,-1], ![1,2,9], ![-1,11,1], ![2,-11,-1]]

private def square (p q : Point) : ℕ :=
  ((p 0 - q 0)^2 + (p 1 - q 1)^2 + (p 2 - q 2)^2).toNat

private def ticks (p q : Point) : ℕ := Nat.sqrt (16 * square p q)

private noncomputable def place (p : Point) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, p 2]

private theorem bounds (p q : Point) :
    (ticks p q : ℝ) * (1/4) ≤ dist (place p) (place q) ∧
    dist (place p) (place q) ≤ ((ticks p q + 1 : ℕ) : ℝ) * (1/4) := by
  have sq : dist (place p) (place q) = Real.sqrt (square p q) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp only [place, square, Real.dist_eq, sq_abs]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by positivity)]
    push_cast
    rfl
  have lo : (ticks p q : ℝ)^2 ≤ 16 * square p q := by
    exact_mod_cast Nat.sqrt_le' (16 * square p q)
  have hi : 16 * (square p q : ℝ) < ((ticks p q + 1 : ℕ) : ℝ)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (16 * square p q)
  rw [sq]
  exact ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩⟩

private def lower (i : Fin 11) (r : Fin 10) := ticks (threads i) (cells r)
private def upper (i : Fin 11) (r : Fin 10) := lower i r + 1

private def times : Fin 35 → ℕ :=
  ![14,0,135,132, 440,441,442,507,509,510, 404,405,406,491,492,493,
    403,404,405,476,477,478, 421,424,425, 415,422,423, 424,425,426, 843,845,852,853]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
private theorem valid : IntegerSchedule.Valid program lower upper times values := by
  unfold IntegerSchedule.Valid ReadsValue Program.Before
  decide +kernel

/-- With fixed threads and registers the indicated read outcome occurs in three-space. -/
theorem possible_three : Possible (World.rest (EuclideanSpace ℝ (Fin 3))) program values :=
  IntegerSchedule.possible program lower upper times values valid
    (place ∘ threads) (place ∘ cells) (show (0 : ℝ) < 1/4 by norm_num)
    (fun i r => bounds (threads i) (cells r))

/-- Use the first m coordinate vectors in dimension n. -/
theorem euclidean_embedding {m n : ℕ} (h : m ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n), Isometry f := by
  let a := EuclideanSpace.basisFun (Fin m) ℝ
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let f := a.toBasis.constr ℝ (b ∘ Fin.castLE h)
  have h₁ : Orthonormal ℝ a.toBasis := a.orthonormal
  have h₂ : Orthonormal ℝ (f ∘ a.toBasis) := by
    have eq : f ∘ a.toBasis = b ∘ Fin.castLE h := by
      ext i : 1
      exact a.toBasis.constr_basis ℝ _ _
    rw [eq]
    exact b.orthonormal.comp _ (Fin.castLE_injective h)
  exact ⟨_, (f.isometryOfOrthonormal h₁ h₂).isometry⟩

/-- Increasing the ambient Euclidean dimension preserves every stationary outcome. -/
theorem possible_of_le {m n : ℕ} (h : m ≤ n) {P : Program} {v : P.Op → ℕ}
    (hp : Possible (World.rest (EuclideanSpace ℝ (Fin m))) P v) :
    Possible (World.rest (EuclideanSpace ℝ (Fin n))) P v := by
  obtain ⟨f, hf⟩ := euclidean_embedding h
  obtain ⟨E, he⟩ := hp
  obtain ⟨F, _, _, _, hagree⟩ := Delays.transport (D := Delays.metric (EuclideanSpace ℝ (Fin m)))
    (D' := Delays.metric (EuclideanSpace ℝ (Fin n))) f (fun _ => 0) zero_lt_one
    (fun x y => by rw [one_mul, add_zero, sub_zero]; exact hf.dist_eq x y) E
  exact ⟨F, (hagree.reads _).mp he⟩

theorem possible_euclidean {d : ℕ} (hd : 3 ≤ d) :
    Possible (World.rest (EuclideanSpace ℝ (Fin d))) program values :=
  possible_of_le hd possible_three

end PhysicalMemory.DimensionTest
