module

public import PhysicalMemory.Reconstruction
public import PhysicalMemory.SparseTable

/-!
# Overlapping fixed tables with zero round trips

Use one active connection as a reference. Every other active connection
shares a calibrated pair of rows or columns with it. This fixes the time
unit even when most of the table vanishes. To determine the clock offsets,
compare each row with the reference row. If those two rows are supported
on just one column, a second active row supplies the comparison in the
other direction. See `notes/INVERSE.md`.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

variable {I R : Type} {D E : Table I R}

noncomputable def Table.trip (D : Table I R) (i : I) (x : R) := D.send i x + D.back i x

def Table.Two (D : Table I R) : Prop :=
  ∃ i x j y, 0 < D.trip i x ∧ 0 < D.trip j y ∧ (i ≠ j ∨ x ≠ y)

theorem Table.trip_nonneg (D : Table I R) (i : I) (x : R) : 0 ≤ D.trip i x :=
  add_nonneg (D.send_nonneg i x) (D.back_nonneg i x)

theorem Table.inactive (D : Table I R) {i : I} {x : R} (h : ¬ 0 < D.trip i x) :
    D.send i x = 0 ∧ D.back i x = 0 := by
  unfold Table.trip at h
  constructor <;> linarith [D.send_nonneg i x, D.back_nonneg i x]

theorem Table.sparse [Nonempty I] [Nonempty R] (h : ¬ D.Two) : ∃ i x, D.Only i x := by
  by_cases hp : ∃ i x, 0 < D.trip i x
  · obtain ⟨i,x,hp⟩ := hp
    exact ⟨i, x, fun j y he => D.inactive (fun hj => h ⟨j,y,i,x,hj,hp,he⟩)⟩
  · obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨x⟩ := ‹Nonempty R›
    exact ⟨i, x, fun j y _ => D.inactive (fun hj => hp ⟨j,y,hj⟩)⟩

variable [Finite I] [Finite R]

omit [Finite R] in
/-- Calibrate the column pair x,y using two wide rows. -/
private theorem across (h : Transfers D E) (hi : 3 ≤ Nat.card I) {i j : I} {x y : R}
    (hij : i ≠ j) (hxy : x ≠ y) (hx : 0 < D.trip i x)
    (hy : 0 < D.trip j x ∨ 0 < D.trip j y) :
    ∃ a b : ℝ, 0 < a ∧ ∀ k,
      E.trip k x = a * D.trip k x ∧ E.trip k y = a * D.trip k y ∧
      E.send k x - a * D.send k x = E.send k y - a * D.send k y + b := by
  have hi' : 0 < D.trip i x + D.trip i y := add_pos_of_pos_of_nonneg hx (D.trip_nonneg _ _)
  have hj' : 0 < D.trip j x + D.trip j y := by
    rcases hy with h | h <;> linarith [D.trip_nonneg j x, D.trip_nonneg j y]
  unfold Table.trip at hi' hj'
  rw [← add_assoc] at hi' hj'
  obtain ⟨a,b,ha,hs⟩ := h.row_pair (third hi) x y hxy ⟨i,j,hij,hi',hj'⟩
  refine ⟨a,b,ha,fun k => ?_⟩
  obtain ⟨hl,hm,hu⟩ := hs k
  unfold Table.trip
  exact ⟨by linarith, by linarith, by linarith⟩

omit [Finite I] in
/-- Calibrate the row pair i,j using two wide columns. -/
private theorem down (h : Transfers D E) (hr : 3 ≤ Nat.card R) {i j : I} {x y : R}
    (hij : i ≠ j) (hxy : x ≠ y) (hx : 0 < D.trip i x)
    (hy : 0 < D.trip i y ∨ 0 < D.trip j y) :
    ∃ a b : ℝ, 0 < a ∧ ∀ z,
      E.trip i z = a * D.trip i z ∧ E.trip j z = a * D.trip j z ∧
      E.send i z - a * D.send i z = E.send j z - a * D.send j z + b := by
  have hx' : 0 < D.trip i x + D.trip j x := add_pos_of_pos_of_nonneg hx (D.trip_nonneg _ _)
  have hy' : 0 < D.trip i y + D.trip j y := by
    rcases hy with h | h <;> linarith [D.trip_nonneg i y, D.trip_nonneg j y]
  unfold Table.trip at hx' hy'
  rw [← add_assoc] at hx' hy'
  obtain ⟨a,b,ha,hs⟩ := h.col_pair (third hr) i j hij ⟨x,y,hxy,hx',hy'⟩
  refine ⟨a,b,ha,fun z => ?_⟩
  obtain ⟨hl,hm,hu⟩ := hs z
  unfold Table.trip
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Any two distinct active connections occur together in a calibrated
pair. They may be in the same row or in the same column. -/
private theorem pair (h : Transfers D E) (hi : 3 ≤ Nat.card I) (hr : 3 ≤ Nat.card R)
    {i j : I} {x y : R} (hx : 0 < D.trip i x) (hy : 0 < D.trip j y) (hne : i ≠ j ∨ x ≠ y) :
    ∃ a : ℝ, 0 < a ∧ E.trip i x = a * D.trip i x ∧ E.trip j y = a * D.trip j y := by
  by_cases hij : i = j
  · subst j
    obtain ⟨k,hk,_⟩ := third hi i i
    obtain ⟨a,_,ha,hc⟩ := down h hr hk.symm (hne.resolve_left (not_not.mpr rfl)) hx (.inl hy)
    exact ⟨a,ha,(hc x).1,(hc y).1⟩
  by_cases hxy : x = y
  · subst y
    obtain ⟨z,hz,_⟩ := third hr x x
    obtain ⟨a,_,ha,hc⟩ := across h hi hij hz.symm hx (.inl hy)
    exact ⟨a,ha,(hc i).1,(hc j).1⟩
  obtain ⟨a,_,ha,hc⟩ := across h hi hij hxy hx (.inr hy)
  exact ⟨a,ha,(hc i).1,(hc j).2.1⟩

/-- Inclusion preserves active connections as soon as there are two. -/
theorem Transfers.active (h : Transfers D E) (hi : 3 ≤ Nat.card I) (hr : 3 ≤ Nat.card R)
    (hd : D.Two) {i : I} {x : R} (hx : 0 < D.trip i x) : 0 < E.trip i x := by
  obtain ⟨j,y,k,z,hy,hz,ne⟩ := hd
  have other : ∃ l w, 0 < D.trip l w ∧ (i ≠ l ∨ x ≠ w) := by
    by_cases hij : i = j
    · subst j
      by_cases hxy : x = y
      · subst y; exact ⟨k,z,hz,ne⟩
      exact ⟨i,y,hy,.inr hxy⟩
    exact ⟨j,y,hy,.inl hij⟩
  obtain ⟨l,w,hw,hl⟩ := other
  obtain ⟨a,ha,e,_⟩ := pair h hi hr hx hw hl
  rw [e]
  exact mul_pos ha hx

theorem Transfers.two (h : Transfers D E) (hi : 3 ≤ Nat.card I) (hr : 3 ≤ Nat.card R)
    (hd : D.Two) : E.Two := by
  have pos : ∀ {i x}, 0 < D.trip i x → 0 < E.trip i x := fun hpos => h.active hi hr hd hpos
  obtain ⟨i,x,j,y,hx,hy,hne⟩ := hd
  exact ⟨i,x,j,y,pos hx,pos hy,hne⟩

/-- Choose an active connection (i,x) and a second one (k,z). All
round trips have the same scale, obtained by comparison with (i,x). -/
theorem Transfers.overlap (h : Transfers D E) (g : Transfers E D) (hi : 3 ≤ Nat.card I)
    (hr : 3 ≤ Nat.card R) (hd : D.Two) : Affine D E := by
  have he := h.two hi hr hd
  obtain ⟨i,x,k,z,hx,hz,hne⟩ := hd
  obtain ⟨a,ha,base,_⟩ := pair h hi hr hx hz hne
  have unique (c : ℝ) (hc : E.trip i x = c * D.trip i x) : c = a :=
    mul_right_cancel₀ hx.ne' (hc.symm.trans base)
  have zero (j : I) (y : R) (hn : ¬ 0 < D.trip j y) :
      E.send j y - a * D.send j y = 0 ∧ E.trip j y = a * D.trip j y := by
    obtain ⟨d₁,d₂⟩ := D.inactive hn
    obtain ⟨e₁,e₂⟩ := E.inactive (mt (g.active hi hr he) hn)
    simp [Table.trip,d₁,d₂,e₁,e₂]
  have rounds (j : I) (y : R) : E.trip j y = a * D.trip j y := by
    by_cases hy : 0 < D.trip j y
    · by_cases neq : i ≠ j ∨ x ≠ y
      · obtain ⟨c,_,hc,hy⟩ := pair h hi hr hx hy neq
        rwa [unique c hc] at hy
      · push Not at neq
        rw [← neq.1, ← neq.2]
        exact base
    exact (zero j y hy).2
  let B := fun j y => E.send j y - a * D.send j y
  have diff (j : I) : ∃ b : ℝ, ∀ y, B i y = B j y + b := by
    by_cases hij : i = j
    · exact ⟨0, fun y => by simp [hij]⟩
    by_cases wide : ∃ y, x ≠ y ∧ (0 < D.trip i y ∨ 0 < D.trip j y)
    · obtain ⟨y,hxy,hy⟩ := wide
      obtain ⟨c,b,_,hc⟩ := down h hr hij hxy hx hy
      obtain rfl := unique c (hc x).1
      exact ⟨b,fun y => (hc y).2.2⟩
    -- Both rows vanish off x. Calibrate the column x against another
    -- column, using the second active connection to get two wide rows.
    have off (y : R) (hxy : x ≠ y) : B i y = 0 ∧ B j y = 0 :=
      ⟨(zero i y (fun hy => wide ⟨y,hxy,.inl hy⟩)).1,
       (zero j y (fun hy => wide ⟨y,hxy,.inr hy⟩)).1⟩
    have hik : i ≠ k := by
      rintro rfl
      exact wide ⟨z,hne.resolve_left (not_not.mpr rfl),.inl hz⟩
    obtain ⟨w,hw⟩ : ∃ w, x ≠ w ∧ (0 < D.trip k x ∨ 0 < D.trip k w) := by
      by_cases hxz : x = z
      · subst z
        obtain ⟨w,hw,_⟩ := third hr x x
        exact ⟨w,hw.symm,.inl hz⟩
      exact ⟨z,hxz,.inr hz⟩
    obtain ⟨c,b,_,hc⟩ := across h hi hik hw.1 hx hw.2
    have eq := unique c (hc i).1
    subst c
    refine ⟨0, fun y => ?_⟩
    by_cases hxy : x = y
    · subst y
      have e (l) : B l x = B l w + b := (hc l).2.2
      rw [e, e j, (off w hw.1).1, (off w hw.1).2, add_zero]
    simp only [(off y hxy).1, (off y hxy).2, add_zero]
  choose p hp using diff
  refine ⟨a,p,B i,ha,fun j y => ?_⟩
  have hb := hp j y
  have ht := rounds j y
  unfold Table.trip at ht
  unfold B at hb ⊢
  constructor <;> linarith

end PhysicalMemory.Fixed
