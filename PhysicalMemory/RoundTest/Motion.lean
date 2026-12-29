module

public import PhysicalMemory.RoundTest.Square

/-!
# Realizing the affine responses by spacelike displacements

For each source use the free horizontal direction perpendicular to its
radius. For each target use the vertical direction. Set this component
to twice the change of time, so distinct copies stay spacelike.
-/

@[expose] public section

noncomputable section

namespace PhysicalMemory.RoundTest

open Source Target Real

abbrev Motion := ℝ × Vec

def effect (k l : ℝ) (x : Source) (y : Target) (u v : Motion) : ℝ :=
  sectionCoeff k l x * height y ^ 2 + 2*time y*(v.1-u.1) - 2*dot (peak y - foot x) (v.2-u.2)

private def moveX (x : Source) (u : Vec) : Motion :=
  let a := (foot x).1
  let b := (foot x).2.1
  (-u.2.1/2, -a*u.1/2 + b*u.2.1, -b*u.1/2 - a*u.2.1, u.2.2/2)

private def moveY (y : Target) (v : Vec) : Motion :=
  let t := v.1/(2*(time y - 2*height y))
  (t, v.2.1/2, v.2.2/2, 2*t)

private theorem change (k l : ℝ) (x : Source) (y : Target) (u v : Vec) :
    effect k l x y (moveX x u) (moveY y v) = gap k l x y u v := by
  have hn : time y - 2*height y ≠ 0 := by
    have h₂ : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h₅ : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    cases y <;> simp only [time, height] <;> intro he <;> nlinarith
  have he : 2 * (time y - 2*height y) * (moveY y v).1 = v.1 :=
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hn)
  cases x <;> simp only [effect, gap, row, col, dot, moveX, moveY, peak, foot, Prod.fst_sub, Prod.snd_sub] at he ⊢ <;>
    linear_combination he

private theorem sameX {x z : Source} (he : foot x = foot z) :
    (∀ k l, sectionCoeff k l x = sectionCoeff k l z) ∧
    ((∀ y, y ≠ far → hit x y = hit z y) → x = z) := by
  refine ⟨?_, ?_⟩
  · cases x <;> cases z <;> norm_num [foot, sectionCoeff] at *
  · intro h
    have h₁ := h (y₁ false) (by simp [far])
    have h₂ := h (y₂ default) (by simp [far])
    have h₃ := h (y₃ default) (by simp [far])
    cases x <;> cases z <;> norm_num [foot, hit] at * <;> grind [Prod.ext, Subtype.ext]

private theorem sameY {y z : Target} (he : peak y = peak z) :
    height y = height z ∧ time y = time z ∧ ((∀ x, hit x y = hit x z) → y = z) := by
  refine ⟨congrArg (fun p : Vec => p.2.2) he, ?_, ?_⟩
  · cases y <;> cases z <;> norm_num [peak, height, time] at *
  · intro h
    have h₁ := h x₁
    have h₂ := h (x₂ false)
    have h₃ := h (x₃ default)
    cases y <;> cases z <;> norm_num [peak, height, hit] at * <;> grind [Prod.ext, Subtype.ext]

private theorem separated {u v : Motion} (hne : u ≠ v)
    (h : 4 * (v.1-u.1)^2 ≤ normSq (v.2-u.2)) : (v.1-u.1)^2 < normSq (v.2-u.2) := by
  by_contra! ht
  have he : v.1-u.1 = 0 := by nlinarith
  rw [he] at ht
  simp only [normSq, dot, Prod.fst_sub, Prod.snd_sub] at ht
  apply hne
  refine Prod.ext (sub_eq_zero.mp he).symm (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals nlinarith [sq_nonneg (v.2.1-u.2.1), sq_nonneg (v.2.2.1-u.2.2.1), sq_nonneg (v.2.2.2-u.2.2.2)]

private theorem same_sign {a b : Bool} {r s : ℝ} (ha : Signed a r) (hb : Signed b s) (h : r = s) : a = b := by
  cases a <;> cases b <;> simp [Signed] at * <;> linarith

structure Split (k l : ℝ) (u : Source → Motion) (v : Target → Motion) (keep : Target → Prop := fun _ => True) : Prop where
  signs : ∀ x y, keep y → Signed (hit x y) (effect k l x y (u x) (v y))
  sources : ∀ x z, x ≠ z → foot x = foot z → ((u z).1-(u x).1)^2 < normSq ((u z).2-(u x).2)
  targets : ∀ y z, keep y → keep z → y ≠ z → peak y = peak z → ((v z).1-(v y).1)^2 < normSq ((v z).2-(v y).2)

theorem displace {k l : ℝ} (keep : Target → Prop) (hk : ∀ y, y ≠ far → keep y)
    {a : Source → Vec} {b : Target → Vec} (hs : ∀ x y, keep y → Signed (hit x y) (gap k l x y (a x) (b y))) :
    ∃ (u : Source → Motion) (v : Target → Motion), Split k l u v keep := by
  let u (x) := moveX x (a x)
  let v (y) := moveY y (b y)
  have hh (x y) (hy : keep y) : Signed (hit x y) (effect k l x y (u x) (v y)) := by
    unfold u v
    rw [change]
    exact hs x y hy
  refine ⟨u,v,hh,?_,?_⟩
  · intro x z hn he
    obtain ⟨hec,hxz⟩ := sameX he
    apply separated
    · intro heq
      apply hn
      exact hxz fun y hy => same_sign (hh x y (hk y hy)) (hh z y (hk y hy)) (by rw [effect, effect, heq, he, hec])
    · simp only [u, moveX, he, normSq, dot, Prod.fst_sub, Prod.snd_sub]
      have hr := sq_nonneg ((a x).1-(a z).1)
      have ht := sq_nonneg ((a x).2.2-(a z).2.2)
      cases z <;> simp only [foot] <;> nlinarith only [hr,ht]
  · intro y z hy hz hn he
    obtain ⟨hh',ht,hyz⟩ := sameY he
    apply separated
    · intro heq
      apply hn
      exact hyz fun x => same_sign (hh x y hy) (hh x z hz) (by rw [effect, effect, heq, he, hh', ht])
    · simp only [normSq, dot, Prod.fst_sub, Prod.snd_sub, show ∀ i, (v i).2.2.2 = 2*(v i).1 from fun i => rfl]
      nlinarith [sq_nonneg ((v z).2.1 - (v y).2.1), sq_nonneg ((v z).2.2.1 - (v y).2.2.1)]

theorem motions {k l : ℝ} (h : l < k) :
    ∃ (u : Source → Motion) (v : Target → Motion), Split k l u v := by
  obtain ⟨a,b,hs⟩ := split_square h
  exact displace (fun _ => True) (fun _ _ => trivial) (a := a) (b := b) (fun x y _ => hs x y)

theorem flat_motions :
    ∃ (u : Source → Motion) (v : Target → Motion), Split 0 0 u v (· ≠ far) := by
  obtain ⟨_,_,hs⟩ := flat_square
  exact displace (· ≠ far) (fun _ h => h) hs

end PhysicalMemory.RoundTest
