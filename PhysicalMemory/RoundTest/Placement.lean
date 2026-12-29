module

public import PhysicalMemory.RoundTest.Motion
public import PhysicalMemory.Geometry.Events
public import PhysicalMemory.Free

/-!
# From fourth-order data to an occurrence of the 35 events

Each cross pair is decided at fourth order. On the same side the
squared intervals are strict at second order between groups and at
sixth order between copies in one group.
-/

@[expose] public section

noncomputable section

namespace PhysicalMemory.RoundTest

open Filter Topology Real

variable {X : Type} [MetricSpace X] {M : Vec → X} {k l : ℝ}

/-- The initial square before any displacements. -/
def Square (M : Vec → X) (k l : ℝ) : Prop :=
  ∀ x y, Tendsto (fun r : ℝ => ((r * time y)^2 - dist (M (r • foot x)) (M (r • peak y))^2) / r^4)
    (𝓝[>] 0) (𝓝 (sectionCoeff k l x * height y ^ 2))

private def mark (M : Vec → X) (t : ℝ) (x : Vec) (u : Motion) (r : ℝ) : ℝ × X :=
  (r*t + r^3*u.1, M (shift x u.2 r))

private theorem small : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem eventually_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin

theorem time_pos (y : Target) : 0 < time y := by cases y <;> simp [time]

theorem time_sq (y : Target) : time y ^ 2 = 1 + height y ^ 2 := by
  cases y <;> norm_num [time, height]

private theorem times (s t a b : ℝ) :
    Tendsto (fun r : ℝ => (r*t+r^3*b - (r*s+r^3*a))/r) (𝓝[>] 0) (𝓝 (t-s)) := by
  have ht : Tendsto (fun r : ℝ => t-s+r^2*(b-a)) (𝓝[>] 0) (𝓝 (t-s)) := by
    simpa using ((small.pow 2).mul_const (b-a)).const_add (t-s)
  refine ht.congr' ?_
  filter_upwards [eventually_pos] with r hr
  field_simp
  ring

private theorem time_change (t a b : ℝ) :
    Tendsto (fun r : ℝ => ((r*t+r^3*b - (r*0+r^3*a))^2 - (r*t)^2)/r^4)
      (𝓝[>] 0) (𝓝 (2*t*(b-a))) := by
  have ht : Tendsto (fun r : ℝ => 2*t*(b-a)+r^2*(b-a)^2) (𝓝[>] 0) (𝓝 (2*t*(b-a))) := by
    simpa using ((small.pow 2).mul_const ((b-a)^2)).const_add (2*t*(b-a))
  refine ht.congr' ?_
  filter_upwards [eventually_pos] with r hr
  field_simp
  ring

private theorem cross (H : Tangent M) (S : Square M k l) (x : Source) (y : Target) (u v : Motion)
    (hs : Signed (hit x y) (effect k l x y u v)) :
    ∀ᶠ r in 𝓝[>] 0, let p := mark M 0 (foot x) u r
                      let q := mark M (time y) (peak y) v r
                      if hit x y then Before p q else Spacelike p q := by
  have ht : Tendsto (fun r : ℝ =>
      ((r*time y+r^3*v.1 - (r*0+r^3*u.1))^2 - dist (M (shift (foot x) u.2 r)) (M (shift (peak y) v.2 r))^2)/r^4)
      (𝓝[>] 0) (𝓝 (effect k l x y u v)) := by
    refine (((S x y).add (time_change (time y) u.1 v.1)).sub (H.variation _ _ u.2 v.2)).congr ?_
    intro r
    ring
  cases he : hit x y <;> rw [he] at hs
  · filter_upwards [ht.eventually_lt_const hs, eventually_pos] with r hr hp
    apply (sq_lt_sq₀ (abs_nonneg _) dist_nonneg).mp
    rw [sq_abs]
    rw [div_lt_iff₀ (pow_pos hp 4), zero_mul] at hr
    exact sub_neg.mp hr
  · have hp : 0 < time y - 0 := sub_pos.mpr (time_pos y)
    filter_upwards [ht.eventually_const_lt hs, (times 0 (time y) u.1 v.1).eventually_const_lt hp, eventually_pos]
      with r hr h₁ h₂
    have h₃ := (div_pos_iff_of_pos_right h₂).mp h₁
    exact (sq_lt_sq₀ dist_nonneg h₃.le).mp (sub_pos.mp ((div_pos_iff_of_pos_right (pow_pos h₂ 4)).mp hr))

private theorem within_group (H : Tangent M) (x : Vec) (t : ℝ) (u v : Motion)
    (hs : (v.1-u.1)^2 < normSq (v.2-u.2)) :
    ∀ᶠ r in 𝓝[>] 0, Spacelike (mark M t x u r) (mark M t x v r) := by
  filter_upwards [(H.copies x u.2 v.2).eventually_const_lt hs, eventually_pos] with r hr hp
  apply (sq_lt_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs]
  change (r*t+r^3*v.1 - (r*t+r^3*u.1))^2 < _
  rw [show r*t+r^3*v.1 - (r*t+r^3*u.1) = (v.1-u.1)*r^3 by ring, mul_pow]
  exact (lt_div_iff₀ (by positivity)).mp hr

private theorem between_groups (H : Tangent M) (x y : Vec) (s t : ℝ) (u v : Motion)
    (hs : (t-s)^2 < normSq (y-x)) :
    ∀ᶠ r in 𝓝[>] 0, Spacelike (mark M s x u r) (mark M t y v r) := by
  have hc : Tendsto (fun r => dist (M (shift x u.2 r)) (M (shift y v.2 r)) ^ 2 / r^2)
      (𝓝[>] 0) (𝓝 (normSq (y-x))) := by
    have hz := (H.variation x y u.2 v.2).mul (small.pow 2)
    rw [zero_pow two_ne_zero, mul_zero] at hz
    refine (show Tendsto _ _ (𝓝 (normSq (y-x))) from by simpa only [add_zero] using (H.leading x y).add hz).congr' ?_
    filter_upwards [eventually_pos] with r hr
    field_simp
    ring
  filter_upwards [((times s t u.1 v.1).pow 2).eventually_lt hc hs, eventually_pos] with r hr hp
  apply (sq_lt_sq₀ (abs_nonneg _) dist_nonneg).mp
  rw [sq_abs]
  rw [div_pow, div_lt_div_iff_of_pos_right (pow_pos hp 2)] at hr
  exact hr

theorem sources {x z : Source} (hn : foot x ≠ foot z) :
    ((0 : ℝ)-0)^2 < normSq (foot z - foot x) := by
  cases x <;> cases z <;> norm_num [foot, normSq, dot] at *

theorem targets {y z : Target} (hn : peak y ≠ peak z) :
    (time z - time y)^2 < normSq (peak z - peak y) := by
  have ht : time z * time y - height z * height y > 1 := by
    have h : height z ≠ height y := fun he => hn (by simp [peak, he])
    have h₁ := time_sq y
    have h₂ := time_sq z
    have he : (1 + height z * height y)^2 < (time z * time y)^2 := by
      rw [mul_pow, h₁, h₂]
      nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
    have ha := (sq_lt_sq.mp he)
    rw [abs_of_pos (mul_pos (time_pos z) (time_pos y))] at ha
    linarith [(abs_lt.mp ha).2]
  simp only [normSq, dot, peak, Prod.fst_sub, Prod.snd_sub]
  nlinarith only [ht, time_sq y, time_sq z]

/-- Assemble the two antichains and all cross comparisons. -/
theorem occurs_of (P : Source → ℝ × X) (Q : Target → ℝ × X)
    (hx : ∀ x z, x ≠ z → Spacelike (P x) (P z)) (hy : ∀ y w, y ≠ w → Spacelike (Q y) (Q w))
    (hc : ∀ x y, if hit x y then Before (P x) (Q y) else Spacelike (P x) (Q y)) :
    OccursOver X before := by
  let R : Event → ℝ × X := Sum.elim P Q
  refine ⟨fun i => (R i).1, fun i => (R i).2, ?_, ?_⟩
  · rintro (x|y) (z|w) hxy <;> try contradiction
    have h := hc x w
    simp only [show hit x w = true from hxy, ↓reduceIte] at h
    exact h
  · rintro (x|y) (z|w) hn h₁ h₂
    · exact hx x z (fun he => hn (by rw [he]))
    · have h := hc x w
      simp only [show ¬ hit x w = true from h₁] at h
      exact h
    · have h := hc z y
      simp only [show ¬ hit z y = true from h₂] at h
      exact Spacelike.symm h
    · exact hy y w (fun he => hn (by rw [he]))

/-- Every sufficiently small positive radius works, with a fixed displacement
for each of the 35 labels. -/
theorem occurs_near (H : Tangent M) (S : Square M k l) (h : l < k)
    {U : Set X} (hU : ∀ᶠ p in 𝓝 (0 : Vec), M p ∈ U) : OccursOver U before := by
  obtain ⟨u,v,hs⟩ := motions h
  let P : Event → ℝ → ℝ × X := Sum.elim (fun x => mark M 0 (foot x) (u x)) (fun y => mark M (time y) (peak y) (v y))
  have mem (e : Event) : ∀ᶠ r in 𝓝[>] 0, (P e r).2 ∈ U := by
    have hm (x w : Vec) : Tendsto (shift x w) (𝓝[>] 0) (𝓝 0) :=
      ((by unfold shift; fun_prop : Continuous (shift x w)).tendsto' 0 0 (by simp [shift])).mono_left nhdsWithin_le_nhds
    cases e
    · exact (hm _ _).eventually hU
    · exact (hm _ _).eventually hU
  have hx (x z : Source) : ∀ᶠ r in 𝓝[>] 0, x ≠ z → Spacelike (P (.inl x) r) (P (.inl z) r) := by
    by_cases hn : x = z
    · simp [hn]
    by_cases he : foot x = foot z
    · simp only [P, Sum.elim_inl, he]
      exact (within_group H _ _ _ _ (hs.sources x z hn he)).mono fun _ hr _ => hr
    exact (between_groups H _ _ _ _ _ _ (sources he)).mono fun _ hr _ => hr
  have hy (y z : Target) : ∀ᶠ r in 𝓝[>] 0, y ≠ z → Spacelike (P (.inr y) r) (P (.inr z) r) := by
    by_cases hn : y = z
    · simp [hn]
    by_cases he : peak y = peak z
    · have ht : time y = time z := by
        have hh : height y = height z := congrArg (fun p : Vec => p.2.2) he
        exact (sq_eq_sq₀ (time_pos y).le (time_pos z).le).mp (by rw [time_sq, time_sq, hh])
      simp only [P, Sum.elim_inr, he, ht]
      exact (within_group H _ _ _ _ (hs.targets y z trivial trivial hn he)).mono fun _ hr _ => hr
    exact (between_groups H _ _ _ _ _ _ (targets he)).mono fun _ hr _ => hr
  have he := eventually_all.mpr fun x => eventually_all.mpr fun y => cross H S x y (u x) (v y) (hs.signs x y trivial)
  obtain ⟨r,hm,hc,hx',hy'⟩ := ((eventually_all.mpr mem).and (he.and
    ((eventually_all.mpr fun x => eventually_all.mpr (hx x)).and
      (eventually_all.mpr fun y => eventually_all.mpr (hy y))))).exists
  exact occurs_of (X := U) (fun x => ((P (.inl x) r).1, ⟨(P (.inl x) r).2, hm _⟩))
    (fun y => ((P (.inr y) r).1, ⟨(P (.inr y) r).2, hm _⟩))
    hx' hy' (fun x y => by
      have hh := hc x y
      cases hb : hit x y <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hh ⊢ <;> exact hh)

end PhysicalMemory.RoundTest
