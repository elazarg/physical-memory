module

public import PhysicalMemory.EchoSlots

/-!
# Fitting m round trips into the echo interval

The gap δ leaves room for m round trips of length one between the first
and last landings of 2 on x. V sends all m+1 copies of 2, and its final
write to y lands before the first write from U.
-/

@[expose] public section

namespace PhysicalMemory.Echo

/-- When K exceeds m, positive issue times realize both the thread orders
and the proposed orders on the two registers. -/
theorem schedule {m : ℕ} {K : ℝ} (hm : 0 < m) (hk : 1 < K) (h : (m : ℝ) < K) :
    ∃ t : Op m → ℝ, (∀ i, 0 < t i) ∧
      (∀ i j, thread i = thread j → rank i < rank j → t i < t j) ∧
      ∀ i j, reg i = reg j → slot i < slot j → mark K t i < mark K t j := by
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  have kp : 0 < K := by linarith
  -- The last write to y must satisfy (5K + 3m)δ < K - m.
  -- Choose δ to use half of this margin.
  obtain ⟨δ, d, eq⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (10*K+6*m) = K-m :=
    ⟨(K-m)/(10*K+6*m), div_pos (by linarith) (by linarith), div_mul_cancel₀ _ (by linarith)⟩
  have small : 2*δ < 1 := by nlinarith [mul_pos mp d]
  -- Copy i lands on x at tick i. U then reads after δ and resets after
  -- another δ. The reset takes one unit to land, leaving δ until copy i+1.
  let tick (i : ℕ) := K*(1+2*δ) + i*(1+3*δ)
  have step (i j : ℕ) (hij : i < j) : tick i + 1 + 3*δ ≤ tick j := by
    have u : (i : ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hij)
    unfold tick
    linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ 1+3*δ by linarith)]
  have inc : StrictMono tick := by
    intro i j hij
    linarith only [step i j hij, d]
  have first (i : ℕ) : 1+2*δ < tick i := by
    refine lt_of_lt_of_le ?_ (inc.monotone (Nat.zero_le i))
    simp only [tick, Nat.cast_zero, zero_mul, add_zero]
    exact lt_mul_of_one_lt_left (by linarith) hk
  have firstV (i : ℕ) : 1+δ < tick i/K := by
    rw [lt_div_iff₀ kp]
    refine lt_of_lt_of_le ?_ (inc.monotone (Nat.zero_le i))
    simp only [tick, Nat.cast_zero, zero_mul, add_zero, mul_comm (1+δ)]
    exact mul_lt_mul_of_pos_left (by linarith) kp
  have lastV (i : Fin (m+1)) : tick i/K ≤ tick m/K :=
    div_le_div_of_nonneg_right (inc.monotone (Nat.le_of_lt_succ i.isLt)) kp.le
  have last : tick m/K+δ < 1-2*δ+1 := by
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ kp]
    unfold tick
    nlinarith only [eq, h]
  let t : Op m → ℝ
    | .helper => 1
    | .start => 1-2*δ
    | .miss => 1-δ
    | .hit i => tick i+δ
    | .reset i => tick i+2*δ
    | .flash => 1+δ
    | .tag i => tick i/K
    | .stop => tick m/K+δ
    | .done => 2+δ
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i
    cases i <;> dsimp only [t]
    all_goals first
      | rename_i i; linarith only [d, first i, firstV i]
      | linarith only [d, small, firstV m]
  · intro i j a b
    cases i <;> cases j <;> simp [thread, rank] at a b <;>
      first | omega | dsimp only [t]
    case hit.hit i j => linarith only [inc (show i.val < j.val by omega)]
    case hit.reset i j => linarith only [d, inc.monotone (show i.val ≤ j.val by omega)]
    case reset.hit i j => linarith only [d, step i j (by omega)]
    case reset.reset i j => linarith only [inc (show i.val < j.val by omega)]
    case tag.tag i j => exact div_lt_div_of_pos_right (inc (by omega)) kp
    case tag.stop i => linarith only [lastV i, d]
    case tag.done i => linarith only [lastV i, d, last]
    all_goals first
      | rename_i i; linarith only [d, first i, firstV i]
      | linarith only [d, firstV m, last]
  · intro i j a b
    cases i <;> cases j <;> simp [reg, slot] at a b <;>
      first | omega | simp only [mark, t, mul_div_cancel₀ _ kp.ne']
    all_goals first
      | rename_i i j; linarith only [d, step i j (by omega)]
      | rename_i i j; linarith only [d, inc.monotone (show i.val ≤ j.val by omega)]
      | rename_i i; linarith only [d, first i]
      | linarith only [d, last]

end PhysicalMemory.Echo
