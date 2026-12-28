module

public import PhysicalMemory.RelayPattern

/-!
# One schedule for the two echo routes

Take the first flash late enough for all the stationary exchanges on
the slow route to precede those on the fast route. This keeps the
same order on each chain for every echo factor above the threshold.
Make every early arrival earlier by h, every late one later by h.
Only the last comparison uses the remaining slack.
-/

@[expose] public section

namespace PhysicalMemory.Relay

open Speed

variable {a b : ℕ} {s h K : ℝ}

private noncomputable def time (K s h : ℝ) : Event a b → ℝ
  | .inl (.inl i) => s + i.val * (1 - 2*h)
  | .inl (.inr i) => s + i.val * (1 - 2*h) - h
  | .inr (.inl false) => s + h
  | .inr (.inl true) => s + b * (1 - 2*h) - h
  | .inr (.inr (.inl i)) => K * (s+h) + h + i.val * (1 + 2*h)
  | .inr (.inr (.inr i)) => K * (s+h) + 2*h + i.val * (1 + 2*h)

private theorem parameters (hk : 1 < K) (hgap : (a : ℝ) < K * b) :
    ∃ s h : ℝ, 1 < s ∧ s + b < K * s ∧ 0 < h ∧ h < 1/4 ∧
      K * (s+h) + h + a * (1 + 2*h) < K * (s + b * (1 - 2*h) - h) := by
  obtain ⟨s, hs⟩ := exists_gt (max 1 ((b : ℝ)/(K-1)))
  obtain ⟨hs, hc⟩ := max_lt_iff.mp hs
  have hu : 0 < K * b - a := sub_pos.mpr hgap
  have hd : 0 < 2*K + 1 + 2*a + 2*K*b := by
    have : 0 < K := by linarith
    positivity
  obtain ⟨h,hp,hl⟩ := exists_between (lt_min (show (0 : ℝ) < 1/4 by norm_num) (div_pos hu hd))
  refine ⟨s,h,hs,?_,hp,(lt_min_iff.mp hl).1,?_⟩
  · linarith [(div_lt_iff₀ (sub_pos.mpr hk)).mp hc]
  · linarith [(lt_div_iff₀ hd).mp (lt_min_iff.mp hl).2]

private theorem pos (hk : 1 < K) (hs : 1 < s) (hp : 0 < h) (hh : h < 1/4) :
    ∀ e : Event a b, 0 < time K s h e := by
  have ht : 0 < 1 - 2*h := by linarith
  have : 0 < K := by linarith
  have : 0 < s := by linarith
  rintro ((i|i)|((_ | _)|i|i)) <;> simp only [time]
  · positivity
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) ht.le]
  · positivity
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) ht.le]
  · positivity
  · positivity

private theorem ordered (hb : 0 < b) (hk : 1 < K) (hc : s + b < K * s)
    (hp : 0 < h) (hh : h < 1/4) : ∀ e f : Event a b,
    chain e = chain f → index e < index f → time K s h e < time K s h f := by
  have lt₁ (i j : ℕ) (hij : i < j) : (i : ℝ)*(1-2*h) < j*(1-2*h) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) (by linarith)
  have lt₂ (i j : ℕ) (hij : i < j) : (i : ℝ)*(1+2*h) < j*(1+2*h) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) (by linarith)
  have sep (i j : ℕ) (hi : i ≤ b) :
      s + i*(1-2*h) < K*(s+h) + j*(1+2*h) := by
    have hi' : (i : ℝ) ≤ b := by exact_mod_cast hi
    have hk' : 0 < K := by linarith
    linarith [mul_pos hk' hp, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hp.le,
      show 0 ≤ (j : ℝ)*(1+2*h) by positivity]
  intro e f he hlt
  have hr : rank e < rank f := by simpa [index, Prod.Lex.toLex_lt_toLex, he] using hlt
  clear hlt
  rcases e with ((i|i)|((_ | _)|i|i)) <;> rcases f with ((j|j)|((_ | _)|j|j)) <;>
    simp [chain, rank, time] at he hr ⊢ <;> try omega
  all_goals first
    | linarith [lt₁ i.val j.val (by omega)]
    | linarith [lt₂ i.val j.val (by omega)]
    | linarith [sep i.val j.val (by omega)]
    | have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
      linarith [mul_le_mul_of_nonneg_right hb' (show 0 ≤ 1-2*h by linarith)]

theorem sufficient (hb : 0 < b) (hk : 1 < K) (hgap : (a : ℝ) < K * b) :
    Occurs (pattern a b) (world hk) := by
  obtain ⟨s,h,hs,hc,hp,hh,hf⟩ := parameters hk hgap
  refine ⟨fun i => i, fun e => ⟨time K s h e, pos hk hs hp hh e⟩,
    ordered hb hk hc hp hh, ?_, ?_⟩
  · intro e f hr
    apply WithTop.coe_lt_coe.mpr
    change arrive K (chain e) (chain f) (time K s h e) < time K s h f
    rcases hr with ⟨⟨(_|i), (_|_)⟩, he⟩ <;> cases he <;>
      simp [start, finish, early, mirror, chain, arrive, time] <;> linarith
  · intro e f hr
    apply WithTop.coe_lt_coe.mpr
    change time K s h f < arrive K (chain e) (chain f) (time K s h e)
    rcases hr with ⟨⟨(_|i), (_|_)⟩, he⟩ <;> cases he <;>
      simp [start, finish, late, mirror, chain, arrive, time] <;> linarith

end PhysicalMemory.Relay
