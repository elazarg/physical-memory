module

public import PhysicalMemory.RelayCard
public import PhysicalMemory.RelayTest
public import PhysicalMemory.RelaySchedule
public import PhysicalMemory.SpeedLine
import PhysicalMemory.Ratio

/-!
# Programs deciding every rational speed threshold

The two echo routes of `notes/ECHOES.md` give a single finite program
for each threshold, with no prescribed placement. Rational cuts then
recover the speed itself from the collection of possible read outcomes.
-/

@[expose] public section

namespace PhysicalMemory.Relay

open Speed

theorem possible_iff {a b : ℕ} (hb : 0 < b) (hab : b < a) {K : ℝ} (hk : 1 < K) :
    Possible (world hk) (pattern a b).program (pattern a b).intended ↔ (a : ℝ) < K * b :=
  Pattern.possible_iff_occurs.trans ⟨necessary hab hk, sufficient hb hk⟩

/-- The slow route takes q-p stationary trips. The fast one takes q+p. -/
def test (p q : ℕ) := pattern (q+p) (q-p)

theorem size {p q : ℕ} (hpq : p < q) :
    Nat.card (test p q).program.Op = 10*q - 2*p + 10 := by
  rw [test, card]
  omega

theorem speed_iff {p q : ℕ} (hp : 0 < p) (hpq : p < q) {v : ℝ} (hv : 0 < v) (hs : v < 1) :
    Possible (world (factor_gt hv hs)) (test p q).program (test p q).intended ↔
      (p : ℝ) / q < v := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast hp.trans hpq
  rw [test, possible_iff (by omega) (by omega), factor, Nat.cast_add, Nat.cast_sub hpq.le,
    div_mul_eq_mul_div, lt_div_iff₀ (sub_pos.mpr hs), div_lt_iff₀ hq]
  constructor <;> intro h <;> linarith

theorem separates {v w : ℝ} (hv : 0 < v) (hvw : v < w) (hw : w < 1) :
    ∃ p q, 0 < p ∧ p < q ∧
      Possible (world (factor_gt (hv.trans hvw) hw)) (test p q).program (test p q).intended ∧
      ¬ Possible (world (factor_gt hv (hvw.trans hw))) (test p q).program (test p q).intended := by
  obtain ⟨p, q, hq, hl, hu⟩ := Fixed.fraction hv hvw
  have hp : 0 < p := by
    have h : 0 < (p : ℝ) := (mul_pos hv hq).trans ((lt_div_iff₀ hq).mp hl)
    exact_mod_cast h
  have hpq : p < q := by
    have h := (div_lt_iff₀ hq).mp (hu.trans hw)
    rw [one_mul] at h
    exact_mod_cast h
  exact ⟨p,q,hp,hpq,(speed_iff hp hpq (hv.trans hvw) hw).mpr hu,
    mt (speed_iff hp hpq hv (hvw.trans hw)).mp hl.not_gt⟩

/-- Free placements and read values alone determine the receding speed. -/
theorem recover {v w : ℝ} (hv : 0 < v) (hs : v < 1) (hw : 0 < w) (ht : w < 1) :
    (∀ (P : Program) (z : P.Op → ℕ),
      Possible (world (factor_gt hv hs)) P z ↔ Possible (world (factor_gt hw ht)) P z) ↔ v = w := by
  constructor
  · intro h
    rcases lt_trichotomy v w with hlt | he | hgt
    · obtain ⟨_, _, _, _, yes, no⟩ := separates hv hlt ht
      exact (no ((h _ _).mpr yes)).elim
    · exact he
    · obtain ⟨_, _, _, _, yes, no⟩ := separates hw hgt hs
      exact (no ((h _ _).mp yes)).elim
  · rintro rfl P z
    exact Iff.rfl

end PhysicalMemory.Relay
