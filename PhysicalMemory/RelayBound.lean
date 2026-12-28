module

public import PhysicalMemory.Speed

/-!
# Comparing repeated echoes

In the three-line world after the pass, compare a echoes via U after
one via V with b echoes via U before one via V. If the route with
more echoes returns earlier, then a < K b. This implication holds for
every placement of the three roles.
-/

@[expose] public section

namespace PhysicalMemory.Speed

noncomputable def echo (K : ℝ) (x y : Fin 3) (t : ℝ) :=
  arrive K y x (arrive K x y t)

variable {K s : ℝ}

private theorem le_echo (hk : 1 < K) (hs : 0 < s) (x y : Fin 3) : s ≤ echo K x y s := by
  have h := le_arrive hk x y hs
  exact h.trans (le_arrive hk y x (hs.trans_le h))

private theorem echo_mono (hk : 1 < K) (x y : Fin 3) : Monotone (echo K x y) := by
  have inc (i j : Fin 3) : Monotone (arrive K i j) := by
    intro t t' h
    unfold arrive
    split_ifs <;> first | exact h | exact add_le_add_left h 1 | exact mul_le_mul_of_nonneg_left h (by linarith)
  exact (inc y x).comp (inc x y)

private theorem repeats_mono (hk : 1 < K) (hs : 0 < s) (x u : Fin 3) :
    Monotone (fun n => (echo K x u)^[n] s) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply]
  exact (echo_mono hk x u).iterate n (le_echo hk hs x u)

/-- A successful comparison requires V after U to delay the return
more than U after V for some starting time. -/
private theorem order_needed {a b : ℕ} (hab : b < a) (hk : 1 < K) (hs : 0 < s)
    (x u v : Fin 3)
    (h : (echo K x u)^[a] (echo K x v s) < echo K x v ((echo K x u)^[b] s)) :
    ¬ ∀ t, echo K x v (echo K x u t) ≤ echo K x u (echo K x v t) := by
  intro swap
  have rearrange (n : ℕ) :
      echo K x v ((echo K x u)^[n] s) ≤ (echo K x u)^[n] (echo K x v s) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (swap _).trans (echo_mono hk x u ih)
  have inc := repeats_mono hk (hs.trans_le (le_echo hk hs x v)) x u
  exact h.not_ge ((rearrange b).trans (inc hab.le))

private theorem add_echoes (n : ℕ) (t : ℝ) :
    (fun z : ℝ => z + 1)^[n] t = t + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [add_assoc]

theorem relay_bound {a b : ℕ} (hab : b < a) {K s : ℝ} (hk : 1 < K) (hs : 0 < s)
    (x u v : Fin 3)
    (h : (echo K x u)^[a] (echo K x v s) < echo K x v ((echo K x u)^[b] s)) :
    (a : ℝ) < K*b := by
  have order := order_needed hab hk hs x u v h
  by_cases hxu : x = u
  · subst u
    exact (order (by simp [echo, arrive])).elim
  by_cases hxv : x = v
  · subst v
    exact (order (by simp [echo, arrive])).elim
  by_cases huv : u = v
  · subst v
    exact (order (fun _ => le_rfl)).elim
  fin_cases x <;> fin_cases u <;> fin_cases v <;>
    simp at hxu hxv huv
  all_goals try (apply (order _).elim; intro t; simp [echo, arrive]; linarith only [hk])
  · change (fun z : ℝ => z + 1)^[a] (K*s) < K * ((fun z : ℝ => z + 1)^[b] s) at h
    rw [add_echoes, add_echoes] at h
    linarith
  · change (fun z : ℝ => z + 1)^[a] (K*(s+1)) < K * ((fun z : ℝ => z + 1)^[b] s + 1) at h
    rw [add_echoes, add_echoes] at h
    linarith
  · -- With x on the moving line, P(t) = Kt+1 and Q(t) = Kt.
    -- P^(b+1)(s) already exceeds Q(P^b(s)) by one.
    have inc := repeats_mono hk hs 2 1 (show b + 1 ≤ a from hab)
    have later := (echo_mono hk 2 1).iterate a (le_echo hk hs 2 0)
    have bound : (echo K 2 1)^[b+1] s < echo K 2 0 ((echo K 2 1)^[b] s) :=
      (inc.trans later).trans_lt h
    rw [Function.iterate_succ_apply'] at bound
    exact False.elim (not_lt_of_ge (le_add_of_nonneg_right zero_le_one) bound)

end PhysicalMemory.Speed
