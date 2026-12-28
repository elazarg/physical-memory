module

public import PhysicalMemory.SeventeenScheduleRing
public import PhysicalMemory.Torus

/-!
# Seventeen operations on flat cylinders and tori

Move register y normally away from a loop of length `8*d`.
This increases its distances to both A and B, providing the
strict excess required by the schedule.
-/

@[expose] public section

namespace PhysicalMemory.Seventeen

local instance {L : ℝ} {Y : Type} [Nonempty Y] : Nonempty (WithLp 2 (AddCircle L × Y)) :=
  ⟨WithLp.toLp 2 (0, Classical.arbitrary Y)⟩

/-- Two parallel copies of an intrinsic circle suffice, at arbitrarily
small positive separation in the Euclidean product metric. -/
theorem possible_circle_product {Y : Type} [MetricSpace Y] [Nonempty Y]
    {L : ℝ} (hL : 0 < L) (u v : Y) (hh : 0 < dist u v) (hs : dist u v < L/32) :
    Possible (World.rest (WithLp 2 (AddCircle L × Y))) program values := by
  let d := L/8
  have hd : 0 < d := by unfold d; positivity
  have he : 8*d = L := by unfold d; ring
  let q (r : ℝ) (w : Y) := WithLp.toLp 2 ((r : AddCircle L), w)
  let p (r : ℝ) := q r u
  let y := q (6*d) v
  have wrap : p (8*d) = p 0 := by simp [p, q, he]
  have calcDist (r s : ℝ) (w : Y) (h : |r-s| ≤ 4*d) :
      dist (p r) (q s w) = Real.sqrt ((r-s)^2 + dist u w ^ 2) := by
    have eq : dist (r : AddCircle L) (s : AddCircle L) = |r-s| := by
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      exact (AddCircle.norm_coe_eq_abs_iff L hL.ne').2 (by rw [abs_of_pos hL]; linarith)
    rw [WithLp.prod_dist_eq_add (by norm_num)]
    change (dist (r : AddCircle L) (s : AddCircle L) ^ (2 : ENNReal).toReal +
      dist u w ^ (2 : ENNReal).toReal) ^ ((1 : ℝ) / (2 : ENNReal).toReal) = _
    norm_num [eq, Real.sqrt_eq_rpow, sq_abs]
  have arc (r s : ℝ) (h : |r-s| ≤ 4*d) : dist (p r) (p s) = |r-s| := by
    change dist (p r) (q s u) = _
    rw [calcDist _ _ _ h, dist_self, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
  have bounds (r : ℝ) (hr : |r-6*d| ≤ 4*d) :
      |r-6*d| < dist (p r) y ∧ dist (p r) y ≤ |r-6*d| + dist u v := by
    unfold y
    rw [calcDist _ _ _ hr]
    constructor
    · exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith [sq_pos_of_pos hh])
    · apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [abs_nonneg (r-6*d), sq_abs (r-6*d)]⟩
  have ha := bounds (8*d) (by rw [abs_of_pos (by linarith)]; linarith)
  have hb := bounds (2*d) (by rw [abs_of_neg (by linarith)]; linarith)
  have hc := bounds (5*d) (by rw [abs_of_neg (by linarith)]; linarith)
  rw [wrap, abs_of_pos (by linarith)] at ha
  rw [abs_of_neg (by linarith)] at hb hc
  apply ring_possible (p 0) (p (2*d)) (p (5*d)) y (p (4*d)) hd
  case' hca => rw [← wrap]
  case hgap => linarith
  case hay | hby | hcy => rw [abs_lt]; constructor <;> linarith
  all_goals
    rw [arc _ _ (abs_le.mpr (by constructor <;> linarith))]
    first | rw [abs_of_pos (by linarith)]; linarith | rw [abs_of_neg (by linarith)]; linarith

/-- A cylindrical band of any positive width. -/
theorem possible_cylinder {L w : ℝ} (hL : 0 < L) (hw : 0 < w) :
    letI : Nonempty (Set.Icc (0 : ℝ) w) := ⟨⟨0, le_rfl, hw.le⟩⟩
    Possible (World.rest (WithLp 2 (AddCircle L × Set.Icc (0 : ℝ) w))) program values := by
  let t := min w (L/64)
  have ht : 0 < t := lt_min hw (by positivity)
  let u : Set.Icc (0 : ℝ) w := ⟨0, le_rfl, hw.le⟩
  let v : Set.Icc (0 : ℝ) w := ⟨t, ht.le, min_le_left _ _⟩
  let : Nonempty (Set.Icc (0 : ℝ) w) := ⟨u⟩
  have h : dist u v = t := by
    change dist (0 : ℝ) t = t
    rw [dist_zero_left, Real.norm_eq_abs, abs_of_pos ht]
  exact possible_circle_product hL u v (ht.trans_eq h.symm)
    (h.trans_lt ((min_le_right w (L/64)).trans_lt (by linarith)))

/-- Both periods of the rectangular torus may be chosen freely. -/
theorem possible_rectangular {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    Possible (World.rest (WithLp 2 (AddCircle L × AddCircle a))) program values := by
  let t := min (a/2) (L/64)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have h : dist (0 : AddCircle a) (t : AddCircle a) = t := by
    rw [dist_zero_left, (AddCircle.norm_coe_eq_abs_iff a ha.ne').2
      (by rw [abs_of_pos ht, abs_of_pos ha]; exact min_le_left _ _), abs_of_pos ht]
  exact possible_circle_product hL 0 (t : AddCircle a) (ht.trans_eq h.symm)
    (h.trans_lt ((min_le_right (a/2) (L/64)).trans_lt (by linarith)))

/-- The rectangular flat tori of Corollary 7.5. -/
theorem possible_torus {a : ℝ} (ha : 1 ≤ a) :
    Possible (World.rest (FlatTorus a)) program values :=
  possible_rectangular one_pos (one_pos.trans_le ha)

end PhysicalMemory.Seventeen
