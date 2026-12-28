module

public import PhysicalMemory.Delays
import Mathlib.Tactic.FieldSimp

/-!
# A clock and a receding observer

The tagged fourteen operations of `notes/SHORT.md`. The middle line 0
and line 1 are at rest, one round trip apart. Line 2 has passed 0 and
recedes with echo factor K. Both outer clocks show the emission time
of the flash from 0 that reaches them now, as in `notes/ECHOES.md`.
-/

@[expose] public section

namespace PhysicalMemory.Speed

open Action Set

abbrev program := Program.numbered (![0,1,1,1,1,1,1,1,2,2,2,2,2,2] : Fin 14 → Fin 3)
  (![write false 1, write true 1, read false, read false, write false 3, read false, write false 5,
    read false, read false, write false 2, write false 4, write false 6, write true 0, read true] :
    Fin 14 → Action Bool)

def values : Fin 14 → ℕ := ![0,0,0,2,0,4,0,6,1,0,0,0,0,1]

noncomputable def arrive (K : ℝ) (i j : Fin 3) (t : ℝ) : ℝ :=
  if i = j ∨ i = 0 then t else if i = 1 then t+1 else K*t

variable {K : ℝ}

theorem le_arrive (hk : 1 < K) (i j : Fin 3) {t : ℝ} (ht : 0 < t) :
    t ≤ arrive K i j t := by
  unfold arrive
  split_ifs
  · exact le_rfl
  · exact (lt_add_one _).le
  · exact le_mul_of_one_le_left ht.le hk.le

abbrev Clock := Ioi (0 : ℝ)

noncomputable def signal (hk : 1 < K) (i j : Fin 3) (s : Clock) : Clock :=
  ⟨arrive K i j s, (show 0 < (s : ℝ) from s.property).trans_le (le_arrive hk i j s.property)⟩

theorem arrival (hk : 1 < K) (i j : Fin 3) :
    IsArrival (fun s => (signal hk i j s : WithTop Clock)) := by
  obtain ⟨a,b,ha,e⟩ : ∃ a b : ℝ, 0 < a ∧ ∀ s : Clock, (signal hk i j s : ℝ) = a*s+b := by
    by_cases h : i = j ∨ i = 0
    · exact ⟨1,0,one_pos,fun s => by simp only [signal, arrive, ite_eq_left h, one_mul, add_zero]⟩
    by_cases g : i = 1
    · exact ⟨1,1,one_pos,fun s => by simp only [signal, arrive, ite_eq_right h, ite_eq_left g, one_mul]⟩
    exact ⟨K,0,zero_lt_one.trans hk,fun s => by simp only [signal, arrive, ite_eq_right h, ite_eq_right g, add_zero]⟩
  have hr : {t : Clock | ∃ s, (signal hk i j s : WithTop Clock) = t} =
      (Subtype.val ⁻¹' Ioi b : Set Clock) := by
    ext t
    change (∃ s, (signal hk i j s : WithTop Clock) = t) ↔ b < (t : ℝ)
    constructor
    · rintro ⟨s,hs⟩
      rw [← WithTop.coe_injective hs, e]
      exact lt_add_of_pos_left _ (mul_pos ha s.property)
    · intro h
      refine ⟨⟨((t : ℝ)-b)/a, div_pos (sub_pos.mpr h) ha⟩, congrArg _ (Subtype.ext ?_)⟩
      rw [e]
      simp [mul_div_cancel₀ _ ha.ne']
  refine ⟨fun _ _ _ _ => WithTop.coe_ne_top, by simp, fun s _ t _ h => ?_, ?_, ?_⟩
  · apply WithTop.coe_lt_coe.mpr
    change (signal hk i j s : ℝ) < (signal hk i j t : ℝ)
    rw [e,e]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (show (s : ℝ) < t from h) ha) _
  · rw [hr]
    exact fun _ _ h ht => lt_of_lt_of_le ht h
  · rw [hr]
    exact isOpen_Ioi.preimage continuous_subtypeVal

noncomputable def world (hk : 1 < K) : World where
  Line := Fin 3
  nonempty := inferInstance
  clock _ := Clock
  clock_isOpen _ := isOpen_Ioi
  clock_ordConnected _ := ordConnected_Ioi
  clock_nonempty _ := nonempty_Ioi
  arr i j s := signal hk i j s
  arr_self i s := congrArg _ (Subtype.ext (by simp [signal, arrive]))
  arr_isArrival := arrival hk
  relay i j k s t h := by
    obtain rfl := WithTop.coe_injective h
    apply WithTop.coe_le_coe.mpr
    change arrive K i k s ≤ arrive K j k (arrive K i j s)
    by_cases hij : i = j
    · subst j
      simp [arrive]
    have h' := le_arrive hk j k (show 0 < arrive K i j s from
      lt_of_lt_of_le s.property (le_arrive hk i j s.property))
    by_cases hik : i = k
    · exact le_trans (by simpa [arrive,hik] using le_arrive hk i j s.property) h'
    simpa only [arrive, hij, hik] using h'

end PhysicalMemory.Speed
