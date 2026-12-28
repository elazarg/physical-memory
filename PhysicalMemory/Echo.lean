module

public import PhysicalMemory.EchoCard
public import PhysicalMemory.EchoNecessary
public import PhysicalMemory.EchoReads
public import PhysicalMemory.EchoSchedule
public import PhysicalMemory.SpeedLine

/-!
# The full family of speed tests

For each positive m, a program of 3m+8 operations detects exactly
the speeds above (m−1)/(m+1) in the three-line world after the pass.
Only the read values are observed. All placements are allowed.
-/

@[expose] public section

namespace PhysicalMemory.Echo

open Action
open Speed (arrive world Clock signal factor factor_gt)

variable {m : ℕ} {K : ℝ}

private def site (r : Bool) : Fin 3 := if r then 2 else 0

private theorem write_mark (K : ℝ) (t : Op m → ℝ) (r : Bool) (i : Op m)
    (hi : (program m).IsWrite i r) :
    reg i = r ∧ arrive K (thread i) (site r) (t i) = mark K t i := by
  obtain ⟨v, h⟩ := hi
  cases i <;> cases h <;> exact ⟨rfl, rfl⟩

private theorem read_mark (K : ℝ) (t : Op m → ℝ) (r : Bool) (i : Op m)
    (hi : (program m).act i = read r) :
    reg i = r ∧ t i = mark K t i ∧ ∀ s, arrive K (site r) (thread i) s = s := by
  cases i <;> cases hi <;> exact ⟨rfl, rfl, fun _ => rfl⟩

/-- Put the helper and x on the middle line, U at rest, V receding,
and y with V. The schedule realizes the abstract read order. -/
private theorem witness (hm : 0 < m) (hk : 1 < K) (h : (m : ℝ) < K) :
    ∃ E : Execution (program m) (world hk), E.regLine false = (0 : Fin 3) ∧
      E.line 1 = (1 : Fin 3) ∧ E.line 2 = (2 : Fin 3) ∧ E.Produces values := by
  obtain ⟨t, ht, hb, hslot⟩ := schedule hm hk h
  have reflect (i j : Op m) (hr : reg i = reg j) :
      mark K t i ≤ mark K t j ↔ slot i ≤ slot j := by
    constructor
    · exact fun h => le_of_not_gt (fun hlt => (hslot j i hr.symm hlt).not_ge h)
    · intro hij
      rcases hij.eq_or_lt with he | hlt
      · rw [slot_inj hr he]
      · exact (hslot i j hr hlt).le
  let E : Execution (program m) (world hk) :=
    { line := id
      regLine := site
      time := fun i => ⟨t i, ht i⟩
      time_lt := fun i j hij => hb i j hij.1 hij.2
      land_ne := by
        intro r i j hi hj hn u h h'
        have eq : arrive K (thread i) (site r) (t i) = arrive K (thread j) (site r) (t j) :=
          congrArg Subtype.val (WithTop.coe_injective (h.trans h'.symm))
        obtain ⟨ri, wi⟩ := write_mark K t r i hi
        obtain ⟨rj, wj⟩ := write_mark K t r j hj
        rw [wi, wj] at eq
        have hr := ri.trans rj.symm
        exact hn (slot_inj hr (le_antisymm ((reflect i j hr).mp eq.le)
          ((reflect j i hr.symm).mp eq.ge))) }
  refine ⟨E, rfl, rfl, rfl, fun i r hi => ?_⟩
  refine ReadsValue.congr ?_ ?_ (slot_reads m i r hi)
  · intro w hwr
    obtain ⟨ri, ti, back⟩ := read_mark K t r i hi
    obtain ⟨rw', ww⟩ := write_mark K t r w hwr
    let L := signal hk (thread w) (site r) ⟨t w, ht w⟩
    have visible : (signal hk (site r) (thread i) L : WithTop Clock) ≤
        (⟨t i, ht i⟩ : Clock) ↔ slot w ≤ slot i := by
      refine WithTop.coe_le_coe.trans ?_
      change arrive K (site r) (thread i) (arrive K (thread w) (site r) (t w)) ≤ t i ↔ _
      rw [back, ww, ti, reflect w i (rw'.trans ri.symm)]
    constructor
    · exact fun h => ⟨L, rfl, visible.2 h⟩
    · rintro ⟨u, hu, hk⟩
      have he : L = u := WithTop.coe_injective hu
      subst u
      exact visible.1 hk
  · intro u w hu hw _ _ hle
    obtain ⟨ru, wu⟩ := write_mark K t r u hu
    obtain ⟨rw', ww⟩ := write_mark K t r w hw
    refine WithTop.coe_le_coe.mpr ?_
    change arrive K (thread u) (site r) (t u) ≤ arrive K (thread w) (site r) (t w)
    rw [wu, ww]
    exact (reflect u w (ru.trans rw'.symm)).2 hle

/-- Fixed sites for x, U and V. The helper and y may be placed anywhere.
Success identifies the middle line and distinguishes the two outer roles. -/
theorem placement_iff (hm : 0 < m) (hk : 1 < K) (x u v : Fin 3) :
    (∃ E : Execution (program m) (world hk), E.regLine false = x ∧
      E.line 1 = u ∧ E.line 2 = v ∧ E.Produces values) ↔
    x = 0 ∧ u = 1 ∧ v = 2 ∧ (m : ℝ) < K := by
  constructor
  · rintro ⟨E, rfl, rfl, rfl, hr⟩
    exact forces_placement hm E hr
  · rintro ⟨rfl, rfl, rfl, h⟩
    exact witness hm hk h

theorem sufficient (hm : 0 < m) (hk : 1 < K) (h : (m : ℝ) < K) :
    Possible (world hk) (program m) values := by
  obtain ⟨E, -, -, -, hr⟩ := witness hm hk h
  exact ⟨E, hr⟩

theorem possible_iff (hm : 0 < m) (hk : 1 < K) :
    Possible (world hk) (program m) values ↔ (m : ℝ) < K :=
  ⟨necessary hm hk, sufficient hm hk⟩

/-- The threshold expressed in speed, in units with signal speed one. -/
theorem speed_iff {v : ℝ} (hm : 0 < m) (hv : 0 < v) (hs : v < 1) :
    Possible (world (factor_gt hv hs)) (program m) values ↔
      ((m : ℝ) - 1) / (m + 1) < v := by
  rw [possible_iff hm, factor, lt_div_iff₀ (sub_pos.mpr hs), div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end PhysicalMemory.Echo
