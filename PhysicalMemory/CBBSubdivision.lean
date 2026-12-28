module

public import PhysicalMemory.CBBJoin

/-!
# Subdivision for comparison from below

Cut the longer arm oa at m, one quarter of the way from o. The hinges
at o and m with opposite sides mb and ob have arm sums at most three
quarters of the original sum. The remaining hinge, at m with opposite
side ab, has the same two endpoints as the original one. Either its
arm sum drops by a definite amount or the triangle inequality alone
makes the outer estimate sufficiently accurate.

At a fixed positive tolerance E the second alternative prevents an
infinite sequence of cuts with ever smaller decreases in the arm sum.
-/

@[expose] public section

namespace PhysicalMemory.LocalCBBZero

open Set Filter Topology

variable {X : Type} [MetricSpace X] {o a b m : X} {R E : ℝ}

/-- A detour through o that costs less than E/(16R) in length costs
at most E/8 in squared length. -/
private theorem small_drop {x y d : ℝ} (hR : 0 < R)
    (hu : d ≤ x + y) (hl : x + y ≤ R)
    (h : x + y - d ≤ E / (16*R)) :
    (x + y)^2 - d^2 ≤ E/8 := by
  have h₁ := (le_div_iff₀ (by positivity : 0 < 16*R)).mp h
  have h₂ := mul_le_mul_of_nonneg_left (show x+y+d ≤ 2*R by linarith) (sub_nonneg.mpr hu)
  linarith only [h₁, h₂]

/-- Transfer the bound at m into a bound on the excess of the squared
opposite side over the squared difference of the two arms at o. -/
private theorem transfer (hc : LocalCBBZero X) (hs : ShortestPaths X)
    (hR : 0 < R) (he : 0 < E) (hl : dist o a + dist o b ≤ R)
    (ho : 0 < dist o a) (hm : Arm o a (dist o a / 4) m)
    {ε : ℝ} (hε : 0 < ε) (h₁ : CBBHinge m o b ε)
    (h₂ : dist m a + dist m b + E/(16*R) ≤ dist o a + dist o b → CBBHinge m a b (E+ε)) :
    dist a b ^ 2 - (dist o a - dist o b)^2 - (E+8*ε) ≤
      4 * (dist m b ^ 2 - (dist o m - dist o b)^2 - ε) := by
  have hma : dist m a = 3 * dist o m := by linarith only [hm.1,hm.2]
  rcases le_total (dist m a + dist m b + E/(16*R)) (dist o a + dist o b) with h | h
  · have hjoin := hc.join hs (by rw [dist_comm m o]; linarith only [hm.1,hm.2] :
      dist m o + dist m a = dist o a) hε.le (add_pos he hε).le h₁ (h₂ h)
    rw [dist_comm m o, hma] at hjoin
    have h' : 3 * (dist o b^2 - ε) + (dist a b^2 - (E+ε)) ≤
        4 * (dist m b^2 + 3 * dist o m^2) := by
      apply (mul_le_mul_iff_right₀ (show 0 < dist o m by linarith only [hm.1, ho])).mp
      linarith only [hjoin]
    rw [show dist o a = 4*dist o m by linarith only [hm.1]]
    linarith only [h']
  · have tri := dist_triangle_left m b o
    have drop := small_drop (E := E) hR tri
      (by linarith only [hm.1, hl, ho]) (by linear_combination h + hm.1 + hm.2)
    have full := pow_le_pow_left₀ dist_nonneg (dist_triangle_left a b o) 2
    rw [show dist o a = 4*dist o m by linarith only [hm.1]] at full ⊢
    linarith only [full, drop, he, hε]

/-- Increase the allowed arm sum by a factor of 4/3 for endpoints in U.
Only the two smaller hinges may have an endpoint outside U. -/
theorem enlarge (hc : LocalCBBZero X) (hs : ShortestPaths X) (hR : 0 < R)
    (U V : Set X)
    (expand : ∀ a ∈ U, ∀ x, dist a x ≤ R → x ∈ V)
    (small : ∀ a ∈ V, ∀ b ∈ V, ∀ o : X, dist o a + dist o b ≤ 3/4*R →
      ∀ ε > 0, CBBHinge o a b ε) :
    ∀ a ∈ U, ∀ b ∈ U, ∀ o : X, dist o a + dist o b ≤ R → ∀ ε > 0, CBBHinge o a b ε := by
  intro a ha b hb o hl ε hε
  let E := ε/2
  have he : 0 < E := half_pos hε
  let step := E / (16*R)
  have hstep : 0 < step := by unfold step; positivity
  -- Leave room above E for the arbitrarily small errors in the two
  -- smaller hinges. All recursive calls use the same positive step.
  have aux (n : ℕ) : ∀ a ∈ U, ∀ b ∈ U, ∀ o : X, dist o a + dist o b ≤ R →
      dist o a + dist o b ≤ n * step → ∀ F > E, CBBHinge o a b F := by
    induction n with
    | zero =>
      intro a _ b _ o _ h F _ hp
      simp only [Nat.cast_zero, zero_mul] at h
      linarith [dist_nonneg (x := o) (y := b)]
    | succ n ih =>
      suffices ∀ a ∈ U, ∀ b ∈ U, ∀ o : X, dist o b ≤ dist o a →
          dist o a + dist o b ≤ R → dist o a + dist o b ≤ (↑(n+1 : ℕ) : ℝ) * step →
          ∀ F > E, CBBHinge o a b F by
        intro a ha b hb o hl h F hf
        rcases le_total (dist o b) (dist o a) with h' | h'
        · exact this a ha b hb o h' hl h F hf
        · exact (this b hb a ha o h' (by rwa [add_comm]) (by rwa [add_comm]) F hf).symm
      intro a ha b hb o hlong hl h F hf ho hb' γ δ hγ hδ
      let e := (F-E)/8
      have he' : 0 < e := by unfold e; linarith
      let m := γ (dist o a/4)
      have ht : dist o a/4 ∈ Icc 0 (dist o a) := ⟨by positivity, by linarith⟩
      have hm : Arm o a (dist o a/4) m := hγ.arm ht
      have hv : m ∈ V := expand a ha m (by rw [dist_comm]; linarith [hm.2])
      have hv' : o ∈ V := expand a ha o (by rw [dist_comm]; linarith)
      have hw : b ∈ V := expand b hb b (by simpa using hR.le)
      have h₀ := small m hv b hw o (by linarith [hm.1]) e he'
      have h₁ := small o hv' b hw m (by
        rw [dist_comm m o]
        linarith [hm.1, dist_triangle_left m b o]) e he'
      have h₂ : dist m a + dist m b + step ≤ dist o a + dist o b → CBBHinge m a b (E+e) := by
        intro hdrop
        push_cast at h
        exact ih a ha b hb m (by linarith) (by linarith) _ (by linarith)
      have ht' := transfer hc hs hR he hl ho hm he' h₁ h₂
      rw [show E + 8*e = F by unfold e; ring] at ht'
      filter_upwards [h₀ (by linarith [hm.1]) hb' γ δ (hγ.cut ht) hδ] with t ht''
      rw [show dist o a = 4 * dist o m by linarith only [hm.1]] at ht' ⊢
      linarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg t), ht'']
  obtain ⟨n, hn⟩ := exists_nat_ge (R/step)
  exact aux n a ha b hb o hl (hl.trans ((div_le_iff₀ hstep).mp hn)) ε (half_lt_self hε)

end PhysicalMemory.LocalCBBZero
