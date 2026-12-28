module

public import PhysicalMemory.SparseTable
public import PhysicalMemory.Reconstruction

/-!
# Detecting the active directions of a sparse table

In the sparse case of `notes/INVERSE.md` at most one thread-register
pair has a nonzero delay. Message passing compares routes through two
registers. With a spare row and column these comparisons detect the
position of every positive delay, including its direction.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

variable {I R : Type} {D E : Table I R}

/-- Thread i writes x and then y. Thread j sees the new y while still
missing x. This witnesses a strict comparison of the two travel times. -/
theorem Transfers.route (h : Transfers D E) {i j : I} (ij : i ≠ j) (x y : R)
    (hd : D.send i y + D.back j y < D.send i x + D.back j x) :
    E.send i y + E.back j y < E.send i x + E.back j x := by
  let e := (D.send i x + D.back j x - (D.send i y + D.back j y)) / 4
  have pos : 0 < e := by unfold e; linarith
  let p : Probe I R := ⟨i, x, true, 0⟩
  let q : Probe I R := ⟨i, y, true, e⟩
  let r : Probe I R := ⟨j, y, false, D.send i y + D.back j y + 2*e⟩
  let s : Probe I R := ⟨j, x, false, D.send i y + D.back j y + 3*e⟩
  let S : Set (Probe I R) := {p,q,r,s}
  have role (u : Probe I R) (hu : u ∈ S) :
      (u.i = i ∧ u.wr = true) ∨ (u.i = j ∧ u.wr = false) := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [.inl ⟨rfl,rfl⟩, .inl ⟨rfl,rfl⟩, .inr ⟨rfl,rfl⟩, .inr ⟨rfl,rfl⟩]
  have roles : Roles S (fun _ => False) (fun _ => j) := by
    constructor
    · intro u hu v hv _ h₁
      rcases role u hu with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases role v hv with ⟨c,d⟩ | ⟨c,d⟩
      · exact b.trans d.symm
      · exact False.elim (ij (a.symm.trans (h₁.trans c)))
      · exact False.elim (ij (c.symm.trans (h₁.symm.trans a)))
      · exact b.trans d.symm
    · intro u hu _ hw
      rcases role u hu with ⟨a,_⟩ | ⟨_,b⟩
      · exact fun eq => ij (a.symm.trans eq)
      · simp [hw] at b
    · exact fun _ _ h => h.elim
  obtain ⟨t, ht⟩ := h S (by simp [S]) _ _ roles
  have hp : p ∈ S := by simp [S]
  have hq : q ∈ S := by simp [S]
  have hr : r ∈ S := by simp [S]
  have hs : s ∈ S := by simp [S]
  have h₁ := ht.issue p hp q hq rfl pos
  have h₂ := ht.issue r hr s hs rfl (by dsimp [r,s]; linarith)
  have hit := ht.ordinary q hq r hr rfl id (.inl rfl) (by
    simp [Probe.eff, Probe.shift, q, r]; linarith)
  have miss := ht.ordinary s hs p hp rfl id (.inr rfl) (by
    simp [Probe.eff, Probe.shift, p, s]; unfold e; linarith)
  change t q + E.send i y ≤ t r + -E.back j y at hit
  change t s + -E.back j x ≤ t p + E.send i x at miss
  linarith

variable [Finite I] [Finite R]

/-- Avoid the only potentially active row of E when selecting the partner
thread. Avoid the corresponding column of D for the reference register. -/
private theorem positive_direction (hi : 3 ≤ Nat.card I) (hr : 3 ≤ Nat.card R)
    (hd : ∃ i x, D.Only i x) (he : ∃ i x, E.Only i x) (h : Includes D E) (i : I) (x : R) :
    (0 < D.send i x → 0 < E.send i x) ∧ (0 < D.back i x → 0 < E.back i x) := by
  obtain ⟨u, a, hd⟩ := hd
  obtain ⟨v, b, he⟩ := he
  obtain ⟨j, ji, jv⟩ := third hi i v
  obtain ⟨y, _, ya⟩ := third hr x a
  obtain ⟨hs,hb⟩ := he j x (.inl jv)
  constructor
  · intro hpos
    have cmp := h.transfers.route ji.symm x y (by
      rw [(hd i y (.inr ya)).1, (hd j y (.inr ya)).2]
      linarith [D.back_nonneg j x])
    linarith [E.send_nonneg i y, E.back_nonneg j y]
  · intro hpos
    have cmp := h.transfers.route ji x y (by
      rw [(hd j y (.inr ya)).1, (hd i y (.inr ya)).2]
      linarith [D.send_nonneg j x])
    linarith [E.send_nonneg j y, E.back_nonneg i y]

/-- Either the one nonzero direction determines a scale or the same
single connection in each table has delays in both directions. This
also includes the zero table, for which scale one suffices. -/
theorem sparse_compare (hi : 3 ≤ Nat.card I) (hr : 3 ≤ Nat.card R)
    (hd : ∃ i x, D.Only i x) (he : ∃ i x, E.Only i x) (h : Includes D E) (g : Includes E D) :
    Affine D E ∨ ∃ i x, D.Single i x ∧ E.Single i x := by
  have forward := positive_direction hi hr hd he h
  have reverse := positive_direction hi hr he hd g
  have zs (j : I) (y : R) (hz : D.send j y = 0) : E.send j y = 0 := by
    apply le_antisymm _ (E.send_nonneg j y)
    exact le_of_not_gt fun hp => hz.le.not_gt ((reverse j y).1 hp)
  have zb (j : I) (y : R) (hz : D.back j y = 0) : E.back j y = 0 := by
    apply le_antisymm _ (E.back_nonneg j y)
    exact le_of_not_gt fun hp => hz.le.not_gt ((reverse j y).2 hp)
  obtain ⟨i,x,hd⟩ := hd
  have same : E.Only i x := by
    intro j y hn
    exact ⟨zs j y (hd j y hn).1, zb j y (hd j y hn).2⟩
  have scale (a : ℝ) (ha : 0 < a) (hs : E.send i x = a * D.send i x)
      (hb : E.back i x = a * D.back i x) : Affine D E := by
    refine ⟨a, fun _ => 0, fun _ => 0, ha, fun j y => ?_⟩
    by_cases hn : j ≠ i ∨ y ≠ x
    · simp [(hd j y hn).1, (hd j y hn).2, (same j y hn).1, (same j y hn).2]
    · push Not at hn
      rw [hn.1, hn.2]
      simp [hs,hb]
  obtain ⟨s,b⟩ := forward i x
  rcases (D.send_nonneg i x).eq_or_lt with hs | hs <;>
    rcases (D.back_nonneg i x).eq_or_lt with hb | hb
  · exact .inl (scale 1 one_pos (by rw [zs i x hs.symm, ← hs, mul_zero])
      (by rw [zb i x hb.symm, ← hb, mul_zero]))
  · exact .inl (scale _ (div_pos (b hb) hb) (by rw [zs i x hs.symm, ← hs, mul_zero])
      (div_mul_cancel₀ _ hb.ne').symm)
  · exact .inl (scale _ (div_pos (s hs) hs) (div_mul_cancel₀ _ hs.ne').symm
      (by rw [zb i x hb.symm, ← hb, mul_zero]))
  · exact .inr ⟨i, x, ⟨hd, hs, hb⟩, same, s hs, b hb⟩

end PhysicalMemory.Fixed
