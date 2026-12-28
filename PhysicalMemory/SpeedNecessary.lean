module

public import PhysicalMemory.Speed

/-!
# Two echoes force the speed threshold

Necessity for the tagged test of `notes/SHORT.md`. All three threads
and both registers may use any of the three lines. Starting at the
landing of the helper's write, compare two paths back to the cell.
-/

@[expose] public section

namespace PhysicalMemory.Speed

open Action

variable {K : ℝ}

private theorem inc_arrive (hk : 1 < K) (i j : Fin 3) : StrictMono (arrive K i j) := by
  intro x y h
  unfold arrive
  split_ifs <;> first | exact h | exact add_lt_add_left h 1 | exact mul_lt_mul_of_pos_left h (by linarith)

private noncomputable def routeEcho (K : ℝ) (x u : Fin 3) (s : ℝ) : ℝ :=
  arrive K u x (arrive K x u s)

private theorem echo_later (hk : 1 < K) (x u : Fin 3) {s : ℝ} (hs : 0 < s) :
    s ≤ routeEcho K x u s := by
  have hx := le_arrive hk x u hs
  exact hx.trans (le_arrive hk u x (hs.trans_le hx))

/-- Coincident roles cannot work, and neither outer line can be the
cell. Of the two remaining orientations only one permits the comparison. -/
private theorem route (hk : 1 < K) (x u v : Fin 3) {s : ℝ} (hs : 0 < s)
    (h : routeEcho K x u (routeEcho K x u (routeEcho K x v s)) <
      arrive K v x (arrive K u v (arrive K x u s))) : 2 < K := by
  have q := echo_later hk x v hs
  have p := echo_later hk x u (hs.trans_le q)
  have r := echo_later hk x u ((hs.trans_le q).trans_le p)
  have first := r.trans_lt h
  have second := p.trans_lt first
  by_cases hxu : x = u
  · subst u
    simp [routeEcho, arrive] at second
  by_cases huv : u = v
  · subst v
    simp [routeEcho, arrive] at second
  by_cases hxv : x = v
  · subst v
    simp [routeEcho, arrive] at first
  by_cases hu : u = 0
  · subst u
    simp [routeEcho, arrive, hxu, hxv] at second
  by_cases hv : v = 0
  · subst v
    have back := ((inc_arrive hk u x).monotone ((inc_arrive hk x u).monotone q)).trans_lt first
    simp [arrive, Ne.symm hxu] at back
  fin_cases x <;> fin_cases u <;> fin_cases v <;>
    simp [routeEcho, arrive] at hu hv hxu huv hxv h first ⊢
  · linarith
  · nlinarith

variable {hk : 1 < K} {E : Execution program (world hk)}

private noncomputable def landsAt (E : Execution program (world hk)) (r : Bool) (w : Fin 14) : ℝ :=
  arrive K (E.line (program.thread w)) (E.regLine r) (E.time w)

private theorem known (r : Bool) (w i : Fin 14) :
    E.Known r w i ↔ arrive K (E.regLine r) (E.line (program.thread i)) (landsAt E r w) ≤ E.time i := by
  let l := signal hk (E.line (program.thread w)) (E.regLine r) (E.time w)
  constructor
  · rintro ⟨u, hu, h⟩
    have he : l = u := WithTop.coe_injective hu
    subst u
    exact (WithTop.coe_le_coe (α := Clock)).mp h
  · exact fun h => ⟨l, rfl, WithTop.coe_le_coe.mpr h⟩

/-- When a read returns another thread's tag, every earlier local write
must have landed by that tag. This is where forwarding matters. -/
private theorem remote (r : Bool) (w i : Fin 14) (v : ℕ)
    (h : E.Returns r i v) (hv : v ≠ 0) (hn : ¬ program.Before w i)
    (hu : ∀ j, program.act j = write r v → j = w) :
    arrive K (E.regLine r) (E.line (program.thread i)) (landsAt E r w) ≤ E.time i ∧
    ∀ u, program.IsWrite u r → program.Before u i → landsAt E r u ≤ landsAt E r w := by
  rcases h with ⟨j, hj, hb, -⟩ | ⟨ho, ⟨j, hj, hk', hl⟩ | ⟨h0, -⟩⟩
  · exact False.elim (hn (hu _ hj ▸ hb))
  · obtain rfl := hu _ hj
    exact ⟨(known _ _ _).mp hk', fun u hu hb =>
      (WithTop.coe_le_coe (α := Clock)).mp (hl _ hu (ho _ hu hb))⟩
  · exact False.elim (hv h0)

private theorem misses (h : E.Returns false 2 0) : ¬ E.Known false 0 2 := by
  have hw : ∀ j, program.act j ≠ write false 0 := by
    intro j hj
    fin_cases j <;> cases hj
  rcases h with ⟨j, hj, -⟩ | ⟨-, ⟨j, hj, -⟩ | ⟨-, hm⟩⟩
  exacts [False.elim (hw _ hj), False.elim (hw _ hj), hm 0 ⟨1, rfl⟩]

/-- No placement of the helper, U, V and the two cells on the three
lines works unless the echo factor exceeds two. -/
theorem necessary (hk : 1 < K) (hp : Possible (world hk) program values) : 2 < K := by
  obtain ⟨E, hr⟩ := hp
  let x : Fin 3 := E.regLine false
  let y : Fin 3 := E.regLine true
  let u : Fin 3 := E.line 1
  let v : Fin 3 := E.line 2
  let t : Fin 14 → ℝ := fun i => E.time i
  let L := landsAt E false
  let s := L 0
  have hs : 0 < s := (signal hk (E.line 0) x (E.time 0)).property
  have g (i j : Fin 14) (h : program.Before i j) : t i < t j := E.time_lt i j h
  -- V sees the helper's 1. Each of U's three hits sees a distinct tag from V.
  have flash := (remote false 0 8 1 (hr 8 false rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)).1
  have hit₂ := (remote false 9 3 2 (hr 3 false rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)).1
  obtain ⟨hit₄, order₄⟩ := remote false 10 5 4 (hr 5 false rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)
  have order₆ := (remote false 11 7 6 (hr 7 false rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)).2
  -- The last landing from V must allow two intervening echoes through U.
  have h₁ : routeEcho K x v s < L 9 :=
    inc_arrive hk v x (flash.trans_lt (g 8 9 ⟨rfl, by decide⟩))
  have h₂ : routeEcho K x u (L 9) < L 10 :=
    (inc_arrive hk u x (hit₂.trans_lt (g 3 4 ⟨rfl, by decide⟩))).trans_le
      (order₄ 4 ⟨3, rfl⟩ ⟨rfl, by decide⟩)
  have h₃ : routeEcho K x u (L 10) < L 11 :=
    (inc_arrive hk u x (hit₄.trans_lt (g 5 6 ⟨rfl, by decide⟩))).trans_le
      (order₆ 6 ⟨5, rfl⟩ ⟨rfl, by decide⟩)
  have mono : StrictMono (routeEcho K x u) := (inc_arrive hk u x).comp (inc_arrive hk x u)
  have lower := (mono ((mono h₁).trans h₂)).trans h₃
  -- U writes to y before the flash reaches U. V's write to y lands
  -- first, so V sent the last tag before the flash could reach V via U.
  have miss : t 2 < arrive K x u s :=
    lt_of_not_ge (mt (known (E := E) false 0 2).2 (misses (hr 2 false rfl)))
  have order := (remote true 1 13 1 (hr 13 true rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)).2 12 ⟨0, rfl⟩ ⟨rfl, by decide⟩
  have relay : arrive K u y (t 1) ≤ arrive K v y (arrive K u v (t 1)) :=
    (WithTop.coe_le_coe (α := Clock)).mp ((world hk).relay u v y (E.time 1)
      (signal hk u v (E.time 1)) rfl)
  have early : t 12 ≤ arrive K u v (t 1) :=
    (inc_arrive hk v y).le_iff_le.mp (order.trans relay)
  have upper : t 11 < arrive K u v (arrive K x u s) :=
    ((g 11 12 ⟨rfl, by decide⟩).trans_le early).trans
      (inc_arrive hk u v ((g 1 2 ⟨rfl, by decide⟩).trans miss))
  exact route hk x u v hs (lower.trans (inc_arrive hk v x upper))

end PhysicalMemory.Speed
