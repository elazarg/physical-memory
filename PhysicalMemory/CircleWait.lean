module

public import PhysicalMemory.BoundedWait
public import PhysicalMemory.Seventeen
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The longest wait and the 17-operation obstruction on a circle

In the six-read test the two diagonals must beat both other pairing
sums. On a circle this forces the perimeter to be at least one full
turn. Rotating one diagonal by a quarter turn gives the sharp bound
in `notes/SPACES.md`.

The 17-operation program would require a strict triangle with perimeter
less than a full turn. This gives a direct proof of the circle exclusion
in `notes/RING.md`, without enumerating circular orders.
-/

@[expose] public section

namespace PhysicalMemory

variable {L : ℝ} [hp : Fact (0 < L)]

private theorem lift_arc (p q : AddCircle L) :
    ∃ u : ℝ, (u : AddCircle L) = q - p ∧ |u| = dist p q := by
  let u := AddCircle.equivIco L (-L/2) (q-p)
  have hu : (u.val : AddCircle L) = q - p := AddCircle.coe_equivIco
  have hb : -L/2 ≤ u.val ∧ u.val < -L/2+L := u.property
  refine ⟨u.val, hu, ?_⟩
  rw [dist_comm, dist_eq_norm, ← hu, eq_comm, AddCircle.norm_coe_eq_abs_iff L hp.out.ne',
    abs_of_pos hp.out, abs_le]
  constructor <;> linarith

private theorem lift_closed {u : ℝ} (h : (u : AddCircle L) = 0) (hu : |u| < L) :
    u = 0 := by
  apply abs_eq_zero.mp
  apply (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := L) ⟨abs_nonneg u, hu⟩).mp
  rcases abs_choice u with he | he <;> simp [he, h]

private theorem lift_dist (p q : AddCircle L) {u : ℝ} (hu : (u : AddCircle L) = q - p) :
    dist p q ≤ |u| := by
  rw [dist_comm, dist_eq_norm, ← hu]
  rcases le_total |u| (|L| / 2) with h | h
  · exact ((AddCircle.norm_coe_eq_abs_iff L hp.out.ne').2 h).le
  · exact (AddCircle.norm_le_half_period L hp.out.ne').trans h

private theorem dist_le_half (p q : AddCircle L) : dist p q ≤ L/2 := by
  rw [dist_eq_norm]
  conv_rhs => rw [← abs_of_pos hp.out]
  exact AddCircle.norm_le_half_period L hp.out.ne'

namespace FourPoint

variable {D h : ℝ}

/-- A shorter perimeter would lift to a closed path on the line,
preserving all four sides and only increasing the diagonals. -/
private theorem perimeter (p q r s : AddCircle L)
    (h₁ : dist p r + dist q s < dist p q + dist r s)
    (h₂ : dist p s + dist q r < dist p q + dist r s) :
    L ≤ dist p r + dist q s + (dist p s + dist q r) := by
  by_contra! h
  obtain ⟨u, hu, du⟩ := lift_arc p r
  obtain ⟨v, hv, dv⟩ := lift_arc r q
  obtain ⟨w, hw, dw⟩ := lift_arc q s
  obtain ⟨z, hz, dz⟩ := lift_arc s p
  rw [dist_comm] at dv dz
  have hsum : u+v+w+z = 0 := by
    apply lift_closed (L := L)
    · rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_add, hu, hv, hw, hz]
      abel
    · linarith [abs_add_le u v, abs_add_le (u+v) w, abs_add_le (u+v+w) z]
  have hpq : dist p q ≤ |u+v| := lift_dist p q (by rw [AddCircle.coe_add, hu, hv]; abel)
  have hrs : dist r s ≤ |v+w| := lift_dist r s (by rw [AddCircle.coe_add, hv, hw]; abel)
  -- On the line the sum of the diagonal lengths is either |v-z| or |u-w|.
  rcases abs_choice (u+v) with hu' | hu' <;> rcases abs_choice (v+w) with hv' | hv'
  · linarith [le_abs_self v, neg_le_abs z]
  · linarith [le_abs_self u, neg_le_abs w]
  · linarith [neg_le_abs u, le_abs_self w]
  · linarith [neg_le_abs v, le_abs_self z]

private theorem short_arc {p q : ℝ} (hpq : p ≤ q) (hd : q-p ≤ L/2) :
    dist (p : AddCircle L) (q : AddCircle L) = q-p := by
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub,
    (AddCircle.norm_coe_eq_abs_iff L hp.out.ne').mpr, abs_of_nonneg (sub_nonneg.mpr hpq)]
  rwa [abs_of_nonneg (sub_nonneg.mpr hpq), abs_of_pos hp.out]

/-- With both diagonals bounded by D, the read values are feasible
with a wait longer than h exactly below the cutoff. In particular the
test fails whenever D is at most a quarter of the circumference. -/
theorem bounded_circle_iff (hD : D ≤ L/2) (hh : 0 ≤ h) :
    Bounded (AddCircle L) D h ↔ h < max 0 (2*D - L/2) := by
  rw [bounded_iff hh, lt_max_iff, or_iff_right (not_lt.mpr hh)]
  constructor
  · rintro ⟨p, q, r, s, hpq, hrs, h₁, h₂⟩
    linarith [perimeter p q r s (by linarith) (by linarith)]
  · intro ht
    have hL := hp.out
    have arc (p q : ℝ) (hle : p ≤ q) (hd : q-p ≤ L/2) := short_arc hle hd
    refine ⟨↑(0:ℝ), ↑D, ↑(L/4), ↑(D+L/4), ?_⟩
    have hps : dist ((0:ℝ) : AddCircle L) ↑(D+L/4) = L - (D+L/4) := by
      rw [dist_comm, AddCircle.coe_zero, ← AddCircle.coe_period L]
      exact arc _ _ (by linarith) (by linarith)
    rw [hps, arc 0 D (by linarith) (by linarith), arc (L/4) (D+L/4) (by linarith) (by linarith),
      arc 0 (L/4) (by linarith) (by linarith), arc D (D+L/4) (by linarith) (by linarith),
      dist_comm (↑D : AddCircle L) ↑(L/4), arc (L/4) D (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Without a size constraint the cutoff is half the circumference. -/
theorem timed_circle_iff (hh : 0 ≤ h) :
    (∃ E : Execution program (Delays.metric (AddCircle L)).world,
      E.issue 2 + h < E.issue 3 ∧ E.Produces values) ↔ h < L/2 := by
  have hL := hp.out
  have hc := bounded_circle_iff (L := L) (le_refl _) hh
  rw [show 2*(L/2)-L/2 = L/2 by ring, max_eq_right (by linarith)] at hc
  rw [← hc]
  exact ⟨fun ⟨E, hw, hr⟩ => ⟨E, dist_le_half _ _, dist_le_half _ _, hw, hr⟩,
    fun ⟨E, _, _, hw, hr⟩ => ⟨E, hw, hr⟩⟩

end FourPoint

/-- The perimeter of a triangle in the intrinsic circle is at most L.
Two arcs in the same direction leave the complementary arc as a route
back. With opposite directions one can retrace the longer arc. -/
private theorem triangle_le (p q r : AddCircle L) :
    dist p q + dist q r + dist p r ≤ L := by
  obtain ⟨u, hu, du⟩ := lift_arc p q
  obtain ⟨v, hv, dv⟩ := lift_arc q r
  have huv : (↑(u+v) : AddCircle L) = r - p := by rw [AddCircle.coe_add, hu, hv]; abel
  have hu' := dist_le_half p q
  have hv' := dist_le_half q r
  have hw := lift_dist p r huv
  rcases abs_choice u with h₁ | h₁ <;> rcases abs_choice v with h₂ | h₂
  · have h : dist p r ≤ |u+v-L| := lift_dist p r (by
      rw [AddCircle.coe_sub, huv, AddCircle.coe_period, sub_zero])
    rw [abs_of_nonpos (by linarith : u+v-L ≤ 0)] at h
    linarith
  · rcases abs_choice (u+v) with h | h <;> linarith
  · rcases abs_choice (u+v) with h | h <;> linarith
  · have h : dist p r ≤ |u+v+L| := lift_dist p r (by
      rw [AddCircle.coe_add_period, huv])
    rw [abs_of_nonneg (by linarith : 0 ≤ u+v+L)] at h
    linarith

/-- Any triangle of shorter perimeter lifts isometrically to the line. -/
private theorem strict_triangle (p q r : AddCircle L)
    (h₁ : dist p q < dist q r + dist p r)
    (h₂ : dist q r < dist p q + dist p r)
    (h₃ : dist p r < dist p q + dist q r) :
    L ≤ dist p q + dist q r + dist p r := by
  by_contra! h
  obtain ⟨u, hu, du⟩ := lift_arc p q
  obtain ⟨v, hv, dv⟩ := lift_arc q r
  obtain ⟨w, hw, dw⟩ := lift_arc r p
  rw [dist_comm] at dw
  have hsum : u+v+w = 0 := by
    apply lift_closed (L := L)
    · rw [AddCircle.coe_add, AddCircle.coe_add, hu, hv, hw]
      abel
    · linarith [abs_add_le u v, abs_add_le (u+v) w]
  rcases abs_choice u with hu | hu <;> rcases abs_choice v with hv | hv <;>
    rcases abs_choice w with hw | hw <;> linarith

namespace Seventeen

/-- For any metric, the four comparisons force a strict triangle ACy
of smaller perimeter than the triangle obtained by replacing C with z. -/
theorem Conditions.triangle {X : Type} [MetricSpace X] {A B C x y z : X}
    (h : Conditions A B C x y z) :
    dist A C < dist C y + dist A y ∧ dist C y < dist A C + dist A y ∧
    dist A y < dist A C + dist C y ∧ dist A C + dist C y < dist A z + dist z y := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have ac := dist_triangle A C z
  have zy := dist_triangle B z y
  have cz : dist C z < dist A y := by
    linarith only [h₂, h₄, dist_triangle A x B, dist_comm x B,
      dist_triangle A B z, dist_triangle B A y, dist_comm B A]
  have cy : dist B y ≤ dist B z + dist C z + dist C y := by
    linarith [dist_triangle z C y, dist_comm z C]
  have ax : dist A C ≤ dist A x + dist C x := by rw [dist_comm C x]; exact dist_triangle _ _ _
  exact ⟨by linarith only [ax, h₁, cy], by linarith only [h₃, ac, cz],
    by linarith only [ac, h₄, cy], by linarith only [ax, h₁, h₃, zy]⟩

/-- With free placements at rest, the nine read values are impossible
on an intrinsic circle. ACy would already have maximum perimeter. -/
theorem circle (L : ℝ) [Fact (0 < L)] :
    ¬ Possible (World.rest (AddCircle L)) program values := by
  rintro ⟨E, hr⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    (necessary (X := AddCircle L) (E := E) hr).triangle
  have lo := strict_triangle _ _ _ h₁ h₂ h₃
  have hi := triangle_le (L := L) (E.line 0) (E.regLine 2) (E.regLine 1)
  linarith only [h₄, lo, hi]

end Seventeen

end PhysicalMemory
