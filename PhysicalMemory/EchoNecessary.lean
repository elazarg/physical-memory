module

public import PhysicalMemory.EchoSlots

/-!
# A lower bound on the echo factor for every placement

From the helper's landing, compare the path through V and then m
round trips through U with the path through U and V. The sources of
the successive reads of 2 need not be identified. Each intervening
reset forces the next source to land after one more round trip.
-/

@[expose] public section

namespace PhysicalMemory.Echo

open Action
open Speed (arrive world signal Clock le_arrive)

variable {m : ℕ} {K : ℝ}

private theorem inc_arrive (hk : 1 < K) (i j : Fin 3) : StrictMono (arrive K i j) := by
  intro x y h
  unfold arrive
  split_ifs <;> first | exact h | exact add_lt_add_left h 1 | exact mul_lt_mul_of_pos_left h (by linarith)

private noncomputable def roundTrip (K : ℝ) (x u : Fin 3) (s : ℝ) : ℝ :=
  arrive K u x (arrive K x u s)

private theorem echo_later (hk : 1 < K) (x u : Fin 3) {s : ℝ} (hs : 0 < s) :
    s ≤ roundTrip K x u s := by
  have hx := le_arrive hk x u hs
  exact hx.trans (le_arrive hk u x (hs.trans_le hx))

private theorem echoes_later (hk : 1 < K) (x u : Fin 3) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    s ≤ (roundTrip K x u)^[n] s := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (echo_later hk x u (hs.trans_le ih))

private theorem unit_echoes (a : ℝ) (n : ℕ) :
    (roundTrip K 0 1)^[n] a = a + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [roundTrip, arrive, add_assoc]

/-- One echo suffices to rule out all but one placement of x, U and V.
In that placement each additional echo costs exactly one. -/
private theorem route (hm : 0 < m) (hk : 1 < K) (x u v : Fin 3) {s : ℝ} (hs : 0 < s)
    (h : (roundTrip K x u)^[m] (roundTrip K x v s) <
      arrive K v x (arrive K u v (arrive K x u s))) :
    x = 0 ∧ u = 1 ∧ v = 2 ∧ (m : ℝ) < K := by
  have q := echo_later hk x v hs
  have p := echo_later hk x u (hs.trans_le q)
  have first : roundTrip K x u (roundTrip K x v s) <
      arrive K v x (arrive K u v (arrive K x u s)) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Function.iterate_succ_apply] at h
    exact (echoes_later hk x u ((hs.trans_le q).trans_le p) n).trans_lt h
  have second := p.trans_lt first
  by_cases hxu : x = u
  · subst u
    simp [roundTrip, arrive] at second
  by_cases huv : u = v
  · subst v
    simp [roundTrip, arrive] at second
  by_cases hxv : x = v
  · subst v
    simp [roundTrip, arrive] at first
  by_cases hu : u = 0
  · subst u
    simp [roundTrip, arrive, hxu, hxv] at second
  by_cases hv : v = 0
  · subst v
    have back := ((inc_arrive hk u x).monotone ((inc_arrive hk x u).monotone q)).trans_lt first
    simp [arrive, Ne.symm hxu] at back
  fin_cases x <;> fin_cases u <;> fin_cases v <;>
    simp [roundTrip, arrive] at hu hv hxu huv hxv first ⊢
  · change (roundTrip K 0 1)^[m] (K * s) < K * (s + 1) at h
    rw [unit_echoes] at h
    linarith
  · nlinarith

variable {hk : 1 < K} {E : Execution (program m) (world hk)}

private noncomputable def landsAt (E : Execution (program m) (world hk)) (r : Bool) (w : Op m) : ℝ :=
  arrive K (E.line (thread w)) (E.regLine r) (E.time w)

private theorem known (r : Bool) (w i : Op m) :
    E.Known r w i ↔ arrive K (E.regLine r) (E.line (thread i)) (landsAt E r w) ≤ E.time i := by
  let l := signal hk (E.line (thread w)) (E.regLine r) (E.time w)
  constructor
  · rintro ⟨u, hu, h⟩
    have he : l = u := WithTop.coe_injective hu
    subst u
    exact (WithTop.coe_le_coe (α := Clock)).mp h
  · exact fun h => ⟨l, rfl, WithTop.coe_le_coe.mpr h⟩

/-- When a read returns another thread's value, every earlier local write
must have landed by the source write. This is where forwarding matters. -/
private theorem remote (r : Bool) (i : Op m) (v : ℕ)
    (h : E.Returns r i v) (hv : v ≠ 0)
    (hn : ∀ w, act w = write r v → ¬ (program m).Before w i) :
    ∃ w, act w = write r v ∧
      arrive K (E.regLine r) (E.line (thread i)) (landsAt E r w) ≤ E.time i ∧
      ∀ u, (program m).IsWrite u r → (program m).Before u i → landsAt E r u ≤ landsAt E r w := by
  rcases h with ⟨j, hj, hb, -⟩ | ⟨ho, ⟨j, hj, hk', hl⟩ | ⟨h0, -⟩⟩
  · exact False.elim (hn j hj hb)
  · exact ⟨j, hj, (known _ _ _).mp hk', fun u hu hb =>
      (WithTop.coe_le_coe (α := Clock)).mp (hl _ hu (ho _ hu hb))⟩
  · exact False.elim (hv h0)

/-- At U's initial read, every reset is still in the future. The zero
must be the initial value, so U cannot yet know of the helper's write. -/
private theorem misses (h : E.Returns false Op.miss 0) : ¬ E.Known false Op.helper Op.miss := by
  have later (j : Op m) (hj : act j = write false 0) : (program m).Before Op.miss j := by
    cases j <;> simp [act] at hj
    rw [before_iff]
    simp [thread, rank]
    omega
  rcases h with ⟨j, hj, hb, -⟩ | ⟨-, ⟨j, hj, hknown, -⟩ | ⟨-, hm⟩⟩
  · exact False.elim (lt_asymm hb.2 (later j hj).2)
  · have h₁ := le_arrive hk (E.line (thread j)) (E.regLine false) (E.time j).property
    have h₂ := le_arrive hk (E.regLine false) (E.line 1)
      (show 0 < landsAt E false j from lt_of_lt_of_le (E.time j).property h₁)
    exact False.elim ((E.time_lt _ _ (later j hj)).not_ge
      (h₁.trans (h₂.trans ((known _ _ _).mp hknown))))
  · exact hm Op.helper ⟨1, rfl⟩

/-- In any successful execution, x, U and V admit m full echoes
through U before the deadline imposed by the two writes to y. -/
theorem forces_placement (hm : 0 < m) (E : Execution (program m) (world hk))
    (hr : E.Produces values) :
    E.regLine false = (0 : Fin 3) ∧ E.line 1 = (1 : Fin 3) ∧ E.line 2 = (2 : Fin 3) ∧
    (m : ℝ) < K := by
  let x : Fin 3 := E.regLine false
  let y : Fin 3 := E.regLine true
  let u : Fin 3 := E.line 1
  let v : Fin 3 := E.line 2
  let t : Op m → ℝ := fun i => E.time i
  let L := landsAt E false
  let s := L .helper
  have hs : 0 < s := (signal hk (E.line 0) x (E.time Op.helper)).property
  have g (i j : Op m) (h : (program m).Before i j) : t i < t j := E.time_lt i j h
  have flash : arrive K x v s ≤ t .flash := by
    obtain ⟨w,hw,hw',-⟩ := remote false .flash 1 (hr Op.flash false rfl) (by decide)
      (by intro w hw; cases w <;> simp [act, before_iff, thread] at hw ⊢)
    cases w <;> simp [act] at hw
    exact hw'
  -- Every hit sees a tag, and all earlier resets landed by that tag.
  have hits (i : Fin (m+1)) : ∃ j : Fin (m+1),
      arrive K x u (L (.tag j)) ≤ t (.hit i) ∧
      ∀ k : Fin m, (program m).Before (Op.reset k) (Op.hit i) → L (.reset k) ≤ L (.tag j) := by
    obtain ⟨w,hw,hw',hord⟩ := remote false (.hit i) 2 (hr (Op.hit i) false rfl) (by decide)
      (by intro w hw; cases w <;> simp [act, before_iff, thread] at hw ⊢)
    cases w <;> simp [act] at hw
    exact ⟨_,hw',fun k => hord (Op.reset k) ⟨0,rfl⟩⟩
  have lower (i : Fin (m+1)) : ∃ j : Fin (m+1),
      (roundTrip K x u)^[i.val] (roundTrip K x v s) < L (.tag j) ∧
      arrive K x u (L (.tag j)) ≤ t (.hit i) := by
    induction i using Fin.induction with
    | zero =>
      obtain ⟨j,hj,-⟩ := hits 0
      refine ⟨j, ?_, hj⟩
      exact inc_arrive hk v x (flash.trans_lt (g .flash (.tag j)
        (by rw [before_iff]; simp [thread,rank]; omega)))
    | succ i ih =>
      obtain ⟨j, hprev, hvert⟩ := ih
      obtain ⟨k, hk', hord⟩ := hits i.succ
      refine ⟨k, ?_, hk'⟩
      rw [Fin.val_succ, Function.iterate_succ_apply']
      have next := g (.hit i.castSucc) (.reset i) (by rw [before_iff]; simp [thread, rank])
      have bound := hord i (by rw [before_iff]; simp [thread,rank]; omega)
      exact (inc_arrive hk u x (((inc_arrive hk x u hprev).trans_le hvert).trans next)).trans_le bound
  obtain ⟨j, bound, -⟩ := lower (Fin.last m)
  -- V's write to y lands before U's, so the tag was sent before
  -- the helper's flash could reach V via U.
  have miss : t .miss < arrive K x u s :=
    lt_of_not_ge (mt (known (E := E) false .helper .miss).2 (misses (hr Op.miss false rfl)))
  have order : landsAt E true .stop ≤ landsAt E true .start := by
    obtain ⟨w,hw,-,hord⟩ := remote true .done 1 (hr Op.done true rfl) (by decide)
      (by intro w hw; cases w <;> simp [act, before_iff, thread] at hw ⊢)
    cases w <;> simp [act] at hw
    exact hord Op.stop ⟨0,rfl⟩ (by rw [before_iff]; simp [thread,rank])
  have relay : arrive K u y (t .start) ≤ arrive K v y (arrive K u v (t .start)) :=
    (WithTop.coe_le_coe (α := Clock)).mp ((world hk).relay u v y (E.time Op.start)
      (signal hk u v (E.time Op.start)) rfl)
  have early : t .stop ≤ arrive K u v (t .start) :=
    (inc_arrive hk v y).le_iff_le.mp (order.trans relay)
  have upper : t (.tag j) < arrive K u v (arrive K x u s) :=
    ((g (.tag j) .stop (by rw [before_iff]; simp [thread,rank]; omega)).trans_le early).trans
      (inc_arrive hk u v ((g .start .miss (by rw [before_iff]; simp [thread,rank])).trans miss))
  exact route hm hk x u v hs (bound.trans (inc_arrive hk v x upper))

theorem necessary (hm : 0 < m) (hk : 1 < K) (hp : Possible (world hk) (program m) values) :
    (m : ℝ) < K := by
  obtain ⟨E, hr⟩ := hp
  exact (forces_placement hm E hr).2.2.2

end PhysicalMemory.Echo
