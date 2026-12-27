module

public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.WithBot

/-!
# Worlds

Worldlines with clocks and arrival maps (Section 2 of the memory paper), and the few consequences of
the definition that all later proofs use. After this file nothing refers to the topology of a clock.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-- Condition (2) on an arrival map: an increasing bijection from an open initial segment of the clock
`C` onto an open final segment of the clock `D`, and `⊤` ("never") elsewhere. -/
structure IsArrival {C D : Set ℝ} (α : C → WithTop D) : Prop where
  isLowerSet_dom : IsLowerSet {s | α s ≠ ⊤}
  isOpen_dom : IsOpen {s | α s ≠ ⊤}
  strictMonoOn : StrictMonoOn α {s | α s ≠ ⊤}
  isUpperSet_ran : IsUpperSet {t : D | ∃ s, α s = t}
  isOpen_ran : IsOpen {t : D | ∃ s, α s = t}

/-- A world. A signal sent from the line `p` at time `s` arrives at the line `q` at `arr p q s`. -/
structure World where
  Line : Type
  nonempty : Nonempty Line
  clock : Line → Set ℝ
  clock_isOpen : ∀ p, IsOpen (clock p)
  clock_ordConnected : ∀ p, (clock p).OrdConnected
  clock_nonempty : ∀ p, (clock p).Nonempty
  arr : ∀ p q, clock p → WithTop (clock q)
  arr_self : ∀ p s, arr p p s = s
  arr_isArrival : ∀ p q, IsArrival (arr p q)
  /-- The relay condition. If the signal never arrives at `q`, nothing is required. -/
  relay : ∀ p q r s t, arr p q s = (t : clock q) → arr p r s ≤ arr q r t

namespace World

variable (M : World) {p q r : M.Line}

instance : Nonempty (M.clock p) := (M.clock_nonempty p).to_subtype

theorem exists_mem_gt {C : Set ℝ} (h : IsOpen C) {x : ℝ} (hx : x ∈ C) : ∃ y ∈ C, x < y := by
  obtain ⟨u, hu, hs⟩ := exists_Ico_subset_of_mem_nhds (h.mem_nhds hx) ⟨x + 1, by linarith⟩
  obtain ⟨y, hy⟩ := exists_between hu
  exact ⟨y, hs ⟨hy.1.le, hy.2⟩, hy.1⟩

theorem exists_mem_lt {C : Set ℝ} (h : IsOpen C) {x : ℝ} (hx : x ∈ C) : ∃ y ∈ C, y < x := by
  obtain ⟨u, hu, hs⟩ := exists_Ioc_subset_of_mem_nhds (h.mem_nhds hx) ⟨x - 1, by linarith⟩
  obtain ⟨y, hy⟩ := exists_between hu
  exact ⟨y, hs ⟨hy.1, hy.2.le⟩, hy.2⟩

instance : NoMaxOrder (M.clock p) :=
  ⟨fun ⟨_, hx⟩ => let ⟨y, hy, h⟩ := exists_mem_gt (M.clock_isOpen p) hx; ⟨⟨y, hy⟩, h⟩⟩

instance : NoMinOrder (M.clock p) :=
  ⟨fun ⟨_, hx⟩ => let ⟨y, hy, h⟩ := exists_mem_lt (M.clock_isOpen p) hx; ⟨⟨y, hy⟩, h⟩⟩

instance : DenselyOrdered (M.clock p) :=
  ⟨fun a b h => let ⟨y, h1, h2⟩ := exists_between (show (a : ℝ) < b from h)
    ⟨⟨y, (M.clock_ordConnected p).out a.2 b.2 ⟨h1.le, h2.le⟩⟩, h1, h2⟩⟩

/-- Later signals arrive later, if the earlier one arrives. -/
theorem arr_lt {s t : M.clock p} (h : s < t) (hs : M.arr p q s ≠ ⊤) : M.arr p q s < M.arr p q t := by
  by_cases ht : M.arr p q t = ⊤
  · rw [ht]; exact lt_top_iff_ne_top.2 hs
  · exact (M.arr_isArrival p q).strictMonoOn hs ht h

theorem arr_mono : Monotone (M.arr p q) := by
  intro s t h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  by_cases hs : M.arr p q s = ⊤
  · by_cases ht : M.arr p q t = ⊤
    · rw [hs, ht]
    · exact absurd hs ((M.arr_isArrival p q).isLowerSet_dom h.le ht)
  · exact (M.arr_lt h hs).le

/-- At no moment have all signals from another line arrived. -/
theorem exists_lt_arr (p : M.Line) (t : M.clock q) : ∃ s, t < M.arr p q s := by
  by_cases ht : ∃ s, M.arr p q s = t
  · obtain ⟨s, hs⟩ := ht
    obtain ⟨s', h⟩ := exists_gt s
    exact ⟨s', hs ▸ M.arr_lt h (by simp [hs])⟩
  · obtain ⟨s⟩ : Nonempty (M.clock p) := inferInstance
    refine ⟨s, lt_of_not_ge fun h => ht ?_⟩
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    exact (M.arr_isArrival p q).isUpperSet_ran (WithTop.coe_le_coe.1 (hu ▸ h)) ⟨s, hu.symm⟩

/-- Continuity from the right. -/
theorem exists_gt_arr_lt {s : M.clock p} {t : M.clock q} (h : M.arr p q s < t) :
    ∃ s' > s, M.arr p q s' < t := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
  obtain ⟨v, h1, h2⟩ := exists_between (WithTop.coe_lt_coe.1 (hu ▸ h))
  obtain ⟨s', hs'⟩ := (M.arr_isArrival p q).isUpperSet_ran h1.le ⟨s, hu.symm⟩
  refine ⟨s', lt_of_not_ge fun hle => ?_, hs' ▸ WithTop.coe_lt_coe.2 h2⟩
  have := M.arr_mono (q := q) hle
  rw [hs', ← hu] at this
  exact absurd (WithTop.coe_le_coe.1 this) h1.not_ge

/-- Continuity from the left, also where the signal never arrives. -/
theorem exists_lt_lt_arr {s : M.clock p} {t : M.clock q} (h : t < M.arr p q s) :
    ∃ s' < s, t < M.arr p q s' := by
  by_cases ht : ∃ s, M.arr p q s = t
  · obtain ⟨s₀, hs₀⟩ := ht
    have h0 : s₀ < s := lt_of_not_ge fun hle => (h.trans_le (M.arr_mono hle)).ne hs₀.symm
    obtain ⟨s', h1, h2⟩ := exists_between h0
    exact ⟨s', h2, hs₀ ▸ M.arr_lt h1 (by simp [hs₀])⟩
  · obtain ⟨s', hs'⟩ := exists_lt s
    refine ⟨s', hs', lt_of_not_ge fun h => ht ?_⟩
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    exact (M.arr_isArrival p q).isUpperSet_ran (WithTop.coe_le_coe.1 (hu ▸ h)) ⟨s', hu.symm⟩

/-- If a signal arrives before `t`, a slightly later one arrives before some earlier moment. -/
theorem exists_arr_lt_window {s : M.clock p} {t : M.clock q} (h : M.arr p q s < t) :
    ∃ u > s, ∃ l < t, M.arr p q u < l := by
  obtain ⟨u, hu, hut⟩ := M.exists_gt_arr_lt h
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hut.ne_top
  obtain ⟨l, h1, h2⟩ := exists_between (WithTop.coe_lt_coe.1 (hv ▸ hut))
  exact ⟨u, hu, l, h2, hv ▸ WithTop.coe_lt_coe.2 h1⟩

/-- If a signal has not arrived at `t`, a slightly earlier one has not arrived at some later moment. -/
theorem exists_lt_arr_window {s : M.clock p} {t : M.clock q} (h : t < M.arr p q s) :
    ∃ l < s, ∃ u > t, u < M.arr p q l := by
  obtain ⟨l, hl, htl⟩ := M.exists_lt_lt_arr h
  by_cases hv : M.arr p q l = ⊤
  · obtain ⟨u, hu⟩ := exists_gt t
    exact ⟨l, hl, u, hu, hv ▸ WithTop.coe_lt_top u⟩
  · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hv
    obtain ⟨u, h1, h2⟩ := exists_between (WithTop.coe_lt_coe.1 (hv ▸ htl))
    exact ⟨l, hl, u, h1, hv ▸ WithTop.coe_lt_coe.2 h2⟩

/-- A relayed signal is not faster: what `p` sends at `s` and reaches `q` by `t` reaches `r` before
anything sent from `q` at `t` does. -/
theorem arr_le_of_arr_le {s : M.clock p} {t : M.clock q} (h : M.arr p q s ≤ t) (r : M.Line) :
    M.arr p r s ≤ M.arr q r t := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  exact (M.relay p q r s u hu.symm).trans (M.arr_mono (WithTop.coe_le_coe.1 (hu ▸ h)))

/-- Equal lines and equal times give equal arrivals. This moves statements between threads or chains
that are only provably equal. -/
theorem arr_congr {p' : M.Line} (h : p = p') {s : M.clock p} {s' : M.clock p'}
    (hs : (s : ℝ) = s') (q : M.Line) : M.arr p q s = M.arr p' q s' := by
  subst h; rw [Subtype.ext hs]

end World

end PhysicalMemory
