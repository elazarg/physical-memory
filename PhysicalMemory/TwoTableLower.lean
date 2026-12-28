module

public import PhysicalMemory.TwoTableTest

/-!
# Lower bound for the two-by-two test

Every read at x returns a remote tag, so any preceding local write
has already landed by the time the remote write lands. Each such
local write therefore forces one more round trip.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two.Test

private theorem remote_tag {C : Code Bool Bool} (h : C.Tagged)
    {r w : C.Op} {D : Table Bool Bool} {t : C.Op → ℝ}
    (hr : C.Returns D t r (C.tag w)) (hw : C.write w = true) (hn : C.thread w ≠ C.thread r) :
    C.mark D t w ≤ C.mark D t r ∧
    ∀ j, C.write j = true → C.reg j = C.reg r → C.thread j = C.thread r → j < r →
      C.mark D t j ≤ C.mark D t w := by
  have unique (k : C.Op) (hk : C.program.act k = .write (C.reg r) (C.tag w)) : k = w :=
    h.2 k w (C.write_iff.mp hk).1 hw (C.write_iff.mp hk).2.2
  rcases hr with ⟨k, hk, hb, _⟩ | ⟨ho, ⟨k, hk, know, hmax⟩ | ⟨h0, _⟩⟩
  · obtain rfl := unique k hk
    exact False.elim (hn hb.1)
  · obtain rfl := unique k hk
    refine ⟨know, fun j hj hreg hthread hlt => ?_⟩
    have hj' := C.isWrite.mpr ⟨hj, hreg⟩
    exact hmax j hj' (ho j hj' ⟨hthread, hlt⟩)
  · exact False.elim (h.1 _ hw h0)

private theorem miss_zero {C : Code Bool Bool} (h : C.Tagged)
    {r w : C.Op} {D : Table Bool Bool} {t : C.Op → ℝ}
    (hr : C.Returns D t r 0) (hw : C.write w = true) (hreg : C.reg w = C.reg r) :
    C.mark D t r < C.mark D t w := by
  have nz (k : C.Op) (hk : C.program.act k = .write (C.reg r) 0) : False :=
    h.1 k (C.write_iff.mp hk).1 (C.write_iff.mp hk).2.2
  rcases hr with ⟨k, hk, _⟩ | ⟨_, ⟨k, hk, _⟩ | ⟨_, hm⟩⟩
  · exact False.elim (nz k hk)
  · exact False.elim (nz k hk)
  · exact lt_of_not_ge (hm w (C.isWrite.mpr ⟨hw, hreg⟩))

theorem necessary {n : ℕ} {D : Table Bool Bool} {t : Op n → ℝ}
    (ht : (code n).Valid D t) (hv : (code n).Produces D t values) :
    (n + 1 : ℝ) * short D < budget D := by
  have remote (i : Fin (n+1)) := remote_tag (tagged n) (r := Op.readX i) (w := Op.b i)
    (hv (.readX i) rfl) rfl (by intro h; cases h)
  have hit (i : Fin (n+1)) :
      t (.b i) + D.send true false ≤ t (.readX i) + -D.back false false :=
    (remote i).1
  have land (j : Fin n) :
      t (.a j) + D.send false false ≤ t (.b j.succ) + D.send true false :=
    (remote j.succ).2 (.a j) rfl rfl rfl (by apply rank_lt.mpr; simp [rank]; omega)
  have early (j : Fin n) : t (.readX j.castSucc) < t (.a j) :=
    ht.ordered _ _ rfl (by apply rank_lt.mpr; simp [rank])
  have chain (i : Fin (n+1)) : t .first + (i.val : ℝ) * short D < t (.b i) := by
    induction i using Fin.induction with
    | zero =>
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
      exact ht.ordered _ _ rfl (by apply rank_lt.mpr; simp [rank])
    | succ j ih =>
      simp only [Fin.val_succ, Nat.cast_succ, Fin.val_castSucc, short] at ih ⊢
      linarith only [hit j.castSucc, early j, land j, ih]
  have late : t (.readX (Fin.last n)) < t .last :=
    ht.ordered _ _ rfl (by apply rank_lt.mpr; simp [rank])
  have miss : t .last + -D.back false true < t .first + D.send true true :=
    miss_zero (tagged n) (r := Op.last) (w := Op.first) (hv .last rfl) rfl rfl
  have last := chain (Fin.last n)
  simp only [Fin.val_last, short] at last
  unfold short budget offset
  linarith only [last, late, miss, hit (Fin.last n)]

end PhysicalMemory.Fixed.Two.Test
