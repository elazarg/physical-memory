module

public import PhysicalMemory.Speed
import PhysicalMemory.IntegerSchedule

/-!
# A schedule above the speed threshold

The tagged read test in `notes/SHORT.md`. Put x with the helper at the
middle station and y with V. The index of each write below records its
landing among the reads on that register. The indices let us check the
read rule once, independently of the echo factor.
-/

@[expose] public section

namespace PhysicalMemory.Speed

open Action

/-- Each register has its own order. A write is counted at landing and
a read when it is issued, since the return trip takes zero in these clocks. -/
private def slot : Fin 14 → Fin 11 := ![1,1,0,4,5,7,8,10,2,3,6,9,0,2]

set_option maxHeartbeats 800000 in
private theorem slot_reads : ∀ i r, program.act i = read r →
    ReadsValue program i r (values i) (fun w => slot w ≤ slot i) (fun u w => slot u ≤ slot w) := by
  unfold ReadsValue Program.Before
  decide +kernel

set_option maxHeartbeats 800000 in
private theorem slot_ne : ∀ r i j, program.IsWrite i r → program.IsWrite j r → i ≠ j → slot i ≠ slot j := by
  decide +kernel

private def site (r : Bool) : Fin 3 := if r then 2 else 0

private theorem back (K : ℝ) (i : Fin 14) (r : Bool) (hr : program.act i = read r) (s : ℝ) :
    arrive K (site r) (program.thread i) s = s := by
  fin_cases i <;> cases hr <;> rfl

/-- Transfer the finite order check to physical clocks. -/
private theorem realize {K : ℝ} (hk : 1 < K) (t : Fin 14 → ℝ) (f : Bool → Fin 11 → ℝ)
    (ht : ∀ i, 0 < t i) (hb : ∀ i j, program.Before i j → t i < t j)
    (hf : ∀ r, StrictMono (f r))
    (hw : ∀ r i, program.IsWrite i r → arrive K (program.thread i) (site r) (t i) = f r (slot i))
    (hr : ∀ i r, program.act i = read r → t i = f r (slot i)) :
    Possible (world hk) program values := by
  let E : Execution program (world hk) :=
    { line := id
      regLine := site
      time := fun i => ⟨t i,ht i⟩
      time_lt := hb
      land_ne := by
        intro r i j hi hj hn u h h'
        have eq : arrive K (program.thread i) (site r) (t i) = arrive K (program.thread j) (site r) (t j) :=
          congrArg Subtype.val (WithTop.coe_injective (h.trans h'.symm))
        rw [hw r i hi, hw r j hj] at eq
        exact slot_ne r i j hi hj hn ((hf r).injective eq) }
  refine ⟨E, fun i r hi => ?_⟩
  refine ReadsValue.congr ?_ ?_ (slot_reads i r hi)
  · intro w hwr
    let L := signal hk (program.thread w) (site r) ⟨t w,ht w⟩
    have visible : (signal hk (site r) (program.thread i) L : WithTop Clock) ≤ (⟨t i,ht i⟩ : Clock) ↔ slot w ≤ slot i := by
      refine WithTop.coe_le_coe.trans ?_
      change arrive K (site r) (program.thread i) (arrive K (program.thread w) (site r) (t w)) ≤ t i ↔ _
      rw [back K i r hi, hw r w hwr, hr i r hi, (hf r).le_iff_le]
    constructor
    · exact fun h => ⟨L,rfl,visible.2 h⟩
    · rintro ⟨u,hu,hk⟩
      have he : L = u := WithTop.coe_injective hu
      subst u
      exact visible.1 hk
  · intro u w hu hw' _ _ hle
    refine WithTop.coe_le_coe.mpr ?_
    change arrive K (program.thread u) (site r) (t u) ≤ arrive K (program.thread w) (site r) (t w)
    rw [hw _ _ hu, hw _ _ hw']
    exact (hf r).monotone hle

set_option maxHeartbeats 1400000 in
/-- X and the helper are on the middle line, U on the other stationary
line, V and y on the receding one. A small gap δ keeps V's final write
strictly before the landing of the first write to y. -/
theorem sufficient {K : ℝ} (hk : 1 < K) (h : 2 < K) : Possible (world hk) program values := by
  let δ := (K-2)/(10*K+12)
  have d : 0 < δ := div_pos (by linarith) (by linarith)
  have eq : δ * (10*K+12) = K-2 := div_mul_cancel₀ _ (by linarith)
  have small : 2*δ < 1 := by nlinarith
  let t₂ := K*(1+2*δ)
  let t₄ := t₂+1+3*δ
  let t₆ := t₄+1+3*δ
  have first : 1+2*δ < t₂ := lt_mul_of_one_lt_left (by linarith) hk
  have kp : 0 < K := by linarith
  have v₄ : 1+2*δ < t₄/K := by
    rw [lt_div_iff₀ kp, mul_comm]
    change t₂ < t₄
    unfold t₄; linarith
  have v₆ : t₄/K < t₆/K := by
    apply div_lt_div_of_pos_right _ kp
    unfold t₆; linarith
  have last : t₆/K+δ < 1-2*δ+1 := by
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ kp]
    unfold t₆ t₄ t₂
    nlinarith
  let t : Fin 14 → ℝ :=
    ![1, 1-2*δ, 1-δ, t₂+δ, t₂+2*δ, t₄+δ, t₄+2*δ, t₆+δ,
      1+δ, 1+2*δ, t₄/K, t₆/K, t₆/K+δ, 2+δ]
  let f : Bool → Fin 11 → ℝ := fun r => if r then
      ![t₆/K+δ, 1-2*δ+1, 2+δ, 3+δ, 4+δ, 5+δ, 6+δ, 7+δ, 8+δ, 9+δ, 10+δ]
    else ![1-δ, 1, 1+δ, t₂, t₂+δ, t₂+2*δ+1, t₄, t₄+δ, t₄+2*δ+1, t₆, t₆+δ]
  have e₄ : t₄ = t₂+1+3*δ := rfl
  have e₆ : t₆ = t₄+1+3*δ := rfl
  apply realize hk t f
  · intro i
    fin_cases i <;> dsimp [t] <;> linarith only [d, small, first, v₄, v₆, e₄, e₆]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by unfold Program.Before; decide)
            | dsimp [t]; linarith only [d, first, v₄, v₆, last, e₄, e₆]
  · intro r
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    cases r <;> fin_cases i <;> norm_num [f, Fin.castSucc, Fin.succ] <;>
      linarith only [d, first, last, e₄, e₆]
  · rintro r i ⟨v,hi⟩
    fin_cases i <;> cases hi <;> first | rfl | exact mul_div_cancel₀ _ kp.ne'
  · intro i r hi
    fin_cases i <;> cases hi <;> rfl

end PhysicalMemory.Speed
