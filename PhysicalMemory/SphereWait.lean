module

public import PhysicalMemory.BoundedWait
public import PhysicalMemory.SphereWaitExtend
public import PhysicalMemory.SphereWaitChord
public import PhysicalMemory.SphereWaitSquare

/-!
# The longest wait on the round sphere

Only the two diagonal distances are bounded. Extend both to the chosen
size along great circles. Ptolemy's inequality for their chords bounds
the gap, and a square attains the sharp cutoff in `notes/SPACES.md`.
-/

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real

variable {D h : ℝ} {R : Set.Ioi (0 : ℝ)}

/-- Lengthening a diagonal increases either competing sum by at most
the increase in that diagonal. -/
private theorem full_diagonals (hh : 0 ≤ h) (hπ : D ≤ π * (R : ℝ))
    (he : Bounded (RoundSphere R) D h) :
    ∃ A B C x : RoundSphere R, dist A B = D ∧ dist C x = D ∧
      dist A C + dist B x < 2 * D - h ∧ dist A x + dist B C < 2 * D - h := by
  obtain ⟨A, B, C, x, ha, hc, hu, hv⟩ := (bounded_iff hh).mp he
  obtain ⟨A', ha', hA⟩ := RoundSphere.extend A B ha hπ
  obtain ⟨C', hc', hC⟩ := RoundSphere.extend C x hc hπ
  rw [dist_comm A A'] at hA
  refine ⟨A', B, C', x, ha', hc', ?_, ?_⟩
  · linarith only [hu, hA, hC, dist_triangle A' A C', dist_triangle A C C']
  · linarith only [hv, hA, hC, dist_triangle A' A x, dist_triangle B C C']

/-- At fixed sum, a pair of equal angles maximizes the sine product. -/
private theorem product_le_midpoint (u v : ℝ) :
    sin u * sin v ≤ sin ((u + v) / 2) ^ 2 := by
  have h := cos_le_one (u - v)
  rw [cos_sub] at h
  rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero, cos_add]
  linarith

private theorem product_lt {r u v M : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u + v < M) (hM : M / (4 * r) ≤ π / 2) :
    sin (u / (2*r)) * sin (v / (2*r)) < sin (M / (4*r)) ^ 2 := by
  refine (product_le_midpoint _ _).trans_lt ?_
  rw [show (u / (2*r) + v / (2*r)) / 2 = (u + v) / (4*r) by ring]
  have hlt := div_lt_div_of_pos_right hs (show 0 < 4*r by positivity)
  have hn : 0 ≤ (u + v) / (4*r) := by positivity
  have hsin := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hM hlt
  exact pow_lt_pow_left₀ hsin (sin_nonneg_of_nonneg_of_le_pi hn (by linarith [pi_pos])) two_ne_zero

/-- Invert the bound on the chords within the increasing half of the sine curve. -/
private theorem arcsin_bound {r : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hπ : D ≤ π * r)
    (hlo : 0 ≤ (2*D - h) / (4*r)) (hhi : (2*D - h) / (4*r) ≤ π / 2)
    (hs : sin (D / (2*r)) ^ 2 < 2 * sin ((2*D - h) / (4*r)) ^ 2) :
    h < 2*D - 4*r*arcsin (sin (D / (2*r)) / √2) := by
  have h₁ : 0 ≤ sin (D / (2*r)) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    ((div_le_iff₀ (by positivity : 0 < 2*r)).mpr (by linarith))
  have h₂ := sin_nonneg_of_nonneg_of_le_pi hlo (by linarith [pi_pos])
  have hc : sin (D / (2*r)) / √2 < sin ((2*D - h) / (4*r)) := by
    rw [div_lt_iff₀ (by positivity : 0 < √2), ← sq_lt_sq₀ h₁ (by positivity), mul_pow,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_comm _ (2:ℝ)]
    exact hs
  have ha := arcsin_lt_arcsin (by linarith [div_nonneg h₁ (sqrt_nonneg 2)]) hc (sin_le_one _)
  rw [arcsin_sin (by linarith [pi_pos]) hhi, lt_div_iff₀ (by positivity : 0 < 4*r)] at ha
  linarith

/-- The exact cutoff for A's wait in the six-read test, up to the diameter.
Every part is at rest, with positions freely chosen. -/
theorem bounded_sphere_iff (hD : 0 ≤ D) (hπ : D ≤ π * (R : ℝ)) (hh : 0 ≤ h) :
    Bounded (RoundSphere R) D h ↔
      h < 2*D - 4*(R : ℝ)*arcsin (sin (D / (2 * (R : ℝ))) / √2) := by
  have hR : 0 < (R : ℝ) := R.2
  constructor
  · intro he
    have hlo : 0 ≤ (2*D - h) / (4 * (R : ℝ)) :=
      div_nonneg (by linarith [bounded_lt hh he]) (by positivity)
    have hhi : (2*D - h) / (4 * (R : ℝ)) ≤ π / 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    obtain ⟨A, B, C, x, ha, hc, hu, hv⟩ := full_diagonals hh hπ he
    have hp := RoundSphere.ptolemy A B C x
    rw [ha, hc, ← sq] at hp
    apply arcsin_bound hR hD hπ hlo hhi
    rw [two_mul (sin _ ^ 2)]
    exact hp.trans_lt (add_lt_add (product_lt hR dist_nonneg dist_nonneg hu hhi)
      (product_lt hR dist_nonneg dist_nonneg hv hhi))
  · intro hw
    obtain ⟨A, B, C, x, ha, hc, side⟩ := RoundSphere.square hD hπ
    refine (bounded_iff hh).mpr ⟨A, B, C, x, ha.le, hc.le, ?_, ?_⟩
    · rw [ha, hc, side A (by simp) C (by simp), side B (by simp) x (by simp)]
      linarith
    · rw [ha, hc, side A (by simp) x (by simp), side B (by simp) C (by simp)]
      linarith

/-- Once the size reaches the diameter, the cutoff stays at the diameter. -/
theorem bounded_sphere_of_diameter_le (hD : π * (R : ℝ) ≤ D) (hh : 0 ≤ h) :
    Bounded (RoundSphere R) D h ↔ h < π * (R : ℝ) := by
  have hR : 0 < (R : ℝ) := R.2
  have diam (A B : RoundSphere R) : dist A B ≤ π * (R : ℝ) := by
    rw [RoundSphere.dist_eq, mul_comm π]
    exact mul_le_mul_of_nonneg_left (arccos_le_pi _) hR.le
  have reduce : Bounded (RoundSphere R) D h ↔ Bounded (RoundSphere R) (π * R) h := by
    constructor
    · rintro ⟨E, _, _, ht, he⟩
      exact ⟨E, diam _ _, diam _ _, ht, he⟩
    · rintro ⟨E, ha, hc, ht, he⟩
      exact ⟨E, ha.trans hD, hc.trans hD, ht, he⟩
  have hsin : (1 : ℝ) / √2 = sin (π / 4) := by
    rw [sin_pi_div_four, div_eq_div_iff (by positivity) two_ne_zero, ← sq,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 2), one_mul]
  rw [reduce, bounded_sphere_iff (by positivity) le_rfl hh,
    show π * (R : ℝ) / (2 * R) = π / 2 by field_simp, sin_pi_div_two, hsin,
    arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  ring_nf

end PhysicalMemory.FourPoint
