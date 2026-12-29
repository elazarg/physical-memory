module

public import PhysicalMemory.RoundTest.Placement
public import PhysicalMemory.RoundTest.Chord

/-!
# The 34 nearby events

All signs other than those of a single target can be realized by
perturbing the flat square. The source events can be as close to the
four corners as desired, leaving room for a distant test of the diagonal.
-/

@[expose] public section

noncomputable section

namespace PhysicalMemory.RoundTest

open Filter Topology

local notation "E" => EuclideanSpace ℝ (Fin 3)

structure Nearby (P : Source → ℝ × E) (Q : Target → ℝ × E) : Prop where
  left : ∀ x z, x ≠ z → Spacelike (P x) (P z)
  right : ∀ y w, y ≠ far → w ≠ far → y ≠ w → Spacelike (Q y) (Q w)
  cross : ∀ x y, y ≠ far → if hit x y then Before (P x) (Q y) else Spacelike (P x) (Q y)

namespace Nearby

private def move (f : Vec → E) (a t : ℝ) (x : Vec) (u : Motion) (s : ℝ) : ℝ × E :=
  (a*(t+s*u.1), f (x+s • u.2))

variable {f : Vec → E} {a : ℝ}
  (ha : 0 < a) (hf : ∀ x y, dist (f x) (f y) ^ 2 = a^2 * normSq (y-x))

include hf in
private theorem continuous : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Continuous fun y => Real.sqrt (dist (f y) (f x) ^ 2) := by
    simp_rw [hf]
    unfold normSq dot
    fun_prop
  simpa only [Real.sqrt_sq dist_nonneg] using! h.tendsto' x 0 (by simp)

include ha hf

private theorem separate {x y : Vec} {t r : ℝ} (u v : Motion)
    (h : (r-t)^2 < normSq (y-x) ∨
      (x = y ∧ t = r ∧ (v.1-u.1)^2 < normSq (v.2-u.2))) :
    ∀ᶠ s in 𝓝[>] 0, Spacelike (move f a t x u s) (move f a r y v s) := by
  suffices ∀ᶠ s in 𝓝[>] 0, (r+s*v.1-(t+s*u.1))^2 < normSq (y+s • v.2-(x+s • u.2)) by
    filter_upwards [this] with s hs
    simp only [Spacelike, move]
    rw [← sq_lt_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, hf, ← mul_sub, mul_pow]
    exact mul_lt_mul_of_pos_left hs (by positivity)
  rcases h with h | ⟨rfl,rfl,h⟩
  · have ht : Continuous (fun s : ℝ => (r+s*v.1-(t+s*u.1))^2) := by fun_prop
    have hn : Continuous (fun s : ℝ => normSq (y+s • v.2-(x+s • u.2))) := by unfold normSq dot; fun_prop
    exact ((ht.tendsto 0).eventually_lt (hn.tendsto 0) (by simpa)).filter_mono nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hp : 0 < s := hs
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← mul_sub, ← smul_sub, mul_pow,
      show ∀ w : Vec, normSq (s • w) = s^2 * normSq w from fun w => by simp [normSq, dot]; ring]
    exact mul_lt_mul_of_pos_left h (by positivity)

private theorem split_pair (x : Source) (y : Target) (u v : Motion)
    (h : Signed (hit x y) (effect 0 0 x y u v)) :
    ∀ᶠ s in 𝓝[>] 0, let P := move f a 0 (foot x) u s
                      let Q := move f a (time y) (peak y) v s
                      if hit x y then Before P Q else Spacelike P Q := by
  let c := (v.1-u.1)^2 - normSq (v.2-u.2)
  have he (s : ℝ) :
      (time y+s*v.1-(0+s*u.1))^2 - normSq (peak y+s • v.2-(foot x+s • u.2)) =
        s*(effect 0 0 x y u v + s*c) := by
    have h0 : time y ^ 2 = normSq (peak y - foot x) := by
      rw [time_sq]
      cases x <;> simp [normSq, dot, peak, foot] <;> ring
    have hk : sectionCoeff 0 0 x = 0 := by cases x <;> rfl
    simp only [effect, c, hk, normSq, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 ⊢
    linear_combination h0
  have ht : Tendsto (fun s : ℝ => effect 0 0 x y u v + s*c) (𝓝[>] 0) (𝓝 (effect 0 0 x y u v)) :=
    ((by fun_prop : Continuous (fun s : ℝ => effect 0 0 x y u v + s*c)).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < time y+s*v.1-(0+s*u.1) :=
    (((by fun_prop : Continuous (fun s : ℝ => time y+s*v.1-(0+s*u.1))).tendsto 0).eventually_const_lt
      (by simpa using time_pos y : 0 < time y+0*v.1-(0+0*u.1))).filter_mono nhdsWithin_le_nhds
  cases hb : hit x y <;> rw [hb] at h
  · filter_upwards [ht.eventually_lt_const h, self_mem_nhdsWithin] with s hs hs'
    change Spacelike _ _
    simp only [Spacelike, move]
    rw [← sq_lt_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, hf, ← mul_sub, mul_pow, mul_lt_mul_iff_right₀ (sq_pos_of_pos ha),
      ← sub_neg, he]
    exact mul_neg_of_pos_of_neg hs' hs
  · filter_upwards [ht.eventually_const_lt h, hp, self_mem_nhdsWithin] with s hs hp' hs'
    change Before _ _
    simp only [Before, move]
    rw [← mul_sub, ← sq_lt_sq₀ dist_nonneg (mul_pos ha hp').le, hf, mul_pow, mul_lt_mul_iff_right₀ (sq_pos_of_pos ha),
      ← sub_pos, he]
    exact mul_pos hs' hs

theorem exists_near {c : ℝ} (hc : 0 < c) (hpeak : ∀ y, ‖f (peak y)‖ < 1-c + a*time y) :
    ∃ P Q, Nearby P Q ∧ (∀ x, |(P x).1| + dist (P x).2 (f (foot x)) < c) ∧
      ∀ y, ‖(Q y).2‖ < 1-c+(Q y).1 := by
  obtain ⟨u,v,H⟩ := flat_motions
  let P (s : ℝ) (x : Source) := move f a 0 (foot x) (u x) s
  let Q (s : ℝ) (y : Target) := move f a (time y) (peak y) (v y) s
  have hP (x : Source) : ∀ᶠ s in 𝓝[>] 0, |(P s x).1| + dist (P s x).2 (f (foot x)) < c := by
    have h := continuous hf
    have ht : Continuous (fun s => |(P s x).1| + dist (P s x).2 (f (foot x))) := by unfold P move; fun_prop
    exact ((ht.tendsto 0).eventually_lt_const (by simpa [P, move])).filter_mono nhdsWithin_le_nhds
  have hQ (y : Target) : ∀ᶠ s in 𝓝[>] 0, ‖(Q s y).2‖ < 1-c+(Q s y).1 := by
    have h := continuous hf
    have ht : Continuous (fun s => ‖(Q s y).2‖) := by unfold Q move; fun_prop
    have hr : Continuous (fun s => 1-c+(Q s y).1) := by unfold Q move; fun_prop
    exact ((ht.tendsto 0).eventually_lt (hr.tendsto 0) (by simpa [Q, move] using hpeak y)).filter_mono nhdsWithin_le_nhds
  have hN : ∀ᶠ s in 𝓝[>] 0, Nearby (P s) (Q s) := by
    suffices (∀ᶠ s in 𝓝[>] 0, ∀ x z, x ≠ z → Spacelike (P s x) (P s z)) ∧
        (∀ᶠ s in 𝓝[>] 0, ∀ y w, y ≠ far → w ≠ far → y ≠ w → Spacelike (Q s y) (Q s w)) ∧
        (∀ᶠ s in 𝓝[>] 0, ∀ x y, y ≠ far →
          if hit x y then Before (P s x) (Q s y) else Spacelike (P s x) (Q s y)) from
      (this.1.and (this.2.1.and this.2.2)).mono fun _ h => ⟨h.1,h.2.1,h.2.2⟩
    refine ⟨eventually_all.mpr fun x => eventually_all.mpr fun z => ?_,
      eventually_all.mpr fun y => eventually_all.mpr fun w => ?_,
      eventually_all.mpr fun x => eventually_all.mpr fun y => ?_⟩
    · by_cases hn : x = z
      · simp [hn]
      simp only [Ne, hn, not_false_eq_true, true_implies]
      apply separate ha hf
      by_cases he : foot x = foot z
      · exact .inr ⟨he, rfl, H.sources x z hn he⟩
      exact .inl (sources he)
    · by_cases hy : y = far
      · simp [hy]
      by_cases hw : w = far
      · simp [hw]
      by_cases hn : y = w
      · simp [hn]
      simp only [Ne, hy, hw, hn, not_false_eq_true, true_implies]
      apply separate ha hf
      by_cases he : peak y = peak w
      · have hh : height y = height w := congrArg (fun p : Vec => p.2.2) he
        have ht := (sq_eq_sq₀ (time_pos y).le (time_pos w).le).mp (by rw [time_sq, time_sq, hh])
        exact .inr ⟨he, ht, H.targets y w hy hw hn he⟩
      exact .inl (targets he)
    · by_cases hy : y = far
      · simp [hy]
      exact (split_pair ha hf x y _ _ (H.signs x y hy)).mono fun _ hr _ => hr
  obtain ⟨s,hn,hx,hy⟩ := (hN.and ((eventually_all.mpr hP).and (eventually_all.mpr hQ))).exists
  exact ⟨P s,Q s,hn,hx,hy⟩

end Nearby
end PhysicalMemory.RoundTest
