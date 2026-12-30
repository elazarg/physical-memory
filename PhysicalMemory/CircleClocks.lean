module

public import PhysicalMemory.Curves
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Six arrival maps on three moving bodies

With bijective arrivals and strictly advancing loops through all three
lines, choose a clock for each of the two loop directions. Those are
the two null coordinates on a circle. See THREE-CHAINS.
-/

@[expose] public section

namespace PhysicalMemory.CircleClocks

open Set

local notation "Clock" => ℝ ≃o ℝ
local notation "Circle" => AddCircle (1 : ℝ)

/-! ## Straightening a loop, by interpolating on one fundamental interval -/

private def forward (F : Clock) : ℕ → Clock
  | 0 => OrderIso.refl _
  | n+1 => (forward F n).trans F

private def shift (F : Clock) : ℤ → Clock
  | .ofNat n => forward F n
  | .negSucc n => forward F.symm (n+1)

private theorem step (F : Clock) (n : ℤ) (x : ℝ) : shift F (n+1) x = F (shift F n x) := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    change shift F (Int.negSucc n + 1) x = F (F.symm (forward F.symm n x))
    rw [F.apply_symm_apply]
    cases n <;> rfl

private theorem commute (F : Clock) (n : ℤ) (x : ℝ) : shift F n (F x) = F (shift F n x) := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [step, step, ih]
  | pred i ih =>
    apply F.injective
    rw [← step, sub_add_cancel, ← step F (-↑i - 1), sub_add_cancel, ih]

private theorem cover (F : Clock) (hF : ∀ x, x < F x) (y : ℝ) :
    ∃ n : ℤ, shift F n 0 ≤ y ∧ y < shift F (n+1) 0 := by
  let x := fun i => shift F i 0
  have hx : StrictMono x := strictMono_int_of_lt_succ fun i => by
    unfold x
    rw [step]
    exact hF _
  have hi : ¬ BddAbove (range x) := by
    intro hb
    have h : sSup (range x) ≤ F.symm (sSup (range x)) := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨i, rfl⟩
      rw [F.le_symm_apply]
      exact le_csSup hb ⟨i+1, step F i 0⟩
    rw [F.le_symm_apply] at h
    exact (hF _).not_ge h
  have lo : ¬ BddBelow (range x) := by
    intro hb
    have h : F (sInf (range x)) ≤ sInf (range x) := by
      apply le_csInf (range_nonempty _)
      rintro _ ⟨i, rfl⟩
      have h := F.monotone (csInf_le hb (mem_range_self (f := x) (i-1)))
      unfold x at h
      rw [← step, sub_add_cancel] at h
      exact h
    exact (hF _).not_ge h
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := not_bddBelow_iff.mp lo y
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := not_bddAbove_iff.mp hi y
  have hb' : ∀ i, x i ≤ y → i ≤ b := fun i h => hx.le_iff_le.mp (h.trans hb.le)
  obtain ⟨n, hn, hm⟩ := Int.exists_greatest_of_bdd (P := fun i => x i ≤ y)
    ⟨b, hb'⟩ ⟨a, ha.le⟩
  exact ⟨n, hn, lt_of_not_ge fun h => (lt_add_one n).not_ge (hm _ h)⟩

theorem straighten (F : Clock) (hF : ∀ x, x < F x) :
    ∃ f : Clock, ∀ x, f (F x) = f x + 1 := by
  let g := fun x : ℝ => shift F ⌊x⌋ (Int.fract x * F 0)
  have hf := hF 0
  have hx : StrictMono (fun i => shift F i 0) := strictMono_int_of_lt_succ fun i => by
    rw [step]
    exact hF _
  have hg : StrictMono g := by
    intro a b hab
    rcases (Int.floor_mono hab.le).lt_or_eq with h | h
    · have left : g a < shift F (⌊a⌋+1) 0 := by
        rw [step, ← commute]
        exact (shift F ⌊a⌋).strictMono ((mul_lt_mul_of_pos_right (Int.fract_lt_one a) hf).trans_eq
          (one_mul _))
      have right : shift F ⌊b⌋ 0 ≤ g b :=
        (shift F ⌊b⌋).monotone (mul_nonneg (Int.fract_nonneg _) hf.le)
      exact left.trans_le ((hx.monotone (Int.add_one_le_of_lt h)).trans right)
    · unfold g
      rw [h]
      apply (shift F ⌊b⌋).strictMono
      apply mul_lt_mul_of_pos_right _ hf
      rw [← Int.self_sub_floor, ← Int.self_sub_floor, h]
      exact sub_lt_sub_right hab _
  have surj : Function.Surjective g := by
    intro y
    obtain ⟨n, hn, hn'⟩ := cover F hF y
    rw [step, ← commute] at hn'
    let z := (shift F n).symm y / F 0
    have lo : 0 ≤ z := div_nonneg ((shift F n).le_symm_apply.mpr hn) hf.le
    have hi : z < 1 := (div_lt_one hf).mpr ((shift F n).symm_apply_lt.mpr hn')
    have he : ⌊(n : ℝ) + z⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    refine ⟨n + z, ?_⟩
    unfold g
    rw [← Int.self_sub_floor, he, add_sub_cancel_left]
    unfold z
    rw [div_mul_cancel₀ _ hf.ne', OrderIso.apply_symm_apply]
  let G := hg.orderIsoOfSurjective g surj
  refine ⟨G.symm, fun x => ?_⟩
  apply G.injective
  rw [OrderIso.apply_symm_apply]
  have h (a : ℝ) : G (a+1) = F (G a) := by
    change g (a+1) = F (g a)
    unfold g
    rw [Int.floor_add_one, Int.fract_add_one, step]
  rw [h, OrderIso.apply_symm_apply]

/-! ## Null coordinates of a moving body -/

private theorem motion (u v : Clock) :
    ∃ (b : Curve Circle) (t : Clock), ∀ s, t s = (u s + v s)/2 ∧
      b.pos (t s) = (↑((u s-v s)/2) : Circle) := by
  let T := fun s => (u s + v s)/2
  have hm : StrictMono T := fun {i j} e => by
    unfold T
    linarith [u.strictMono e, v.strictMono e]
  have onto : Function.Surjective T := by
    intro y
    let a := min (u.symm y) (v.symm y)
    let b := max (u.symm y) (v.symm y)
    have ha : a ≤ b := min_le_max
    have h₁ : T a ≤ y := by
      unfold T
      have x : u a ≤ y := u.le_symm_apply.mp (min_le_left _ _)
      have z : v a ≤ y := v.le_symm_apply.mp (min_le_right _ _)
      linarith
    have h₂ : y ≤ T b := by
      unfold T
      have x : y ≤ u b := u.symm_apply_le.mp (le_max_left _ _)
      have z : y ≤ v b := v.symm_apply_le.mp (le_max_right _ _)
      linarith
    have con : Continuous T := (u.continuous.add v.continuous).div_const _
    obtain ⟨x, _, e⟩ := intermediate_value_Icc ha con.continuousOn
      (show y ∈ Icc (T a) (T b) from ⟨h₁, h₂⟩)
    exact ⟨x, e⟩
  let t := hm.orderIsoOfSurjective T onto
  let X := fun s => (↑((u s - v s)/2) : Circle)
  have slow : ∀ a b, a < b → dist (X a) (X b) < t b - t a := by
    intro a b e
    change dist (X a) (X b) < T b - T a
    unfold X T
    rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
    refine lt_of_le_of_lt (round_le _ 0) ?_
    rw [Int.cast_zero, sub_zero, abs_lt]
    constructor <;> linarith [u.strictMono e, v.strictMono e]
  have slow' : ∀ a b : ℝ, a ≠ b → dist (X (t.symm a)) (X (t.symm b)) < |b-a| := by
    intro a b ne
    rcases lt_or_gt_of_ne ne with e | e
    · rw [abs_of_pos (sub_pos.mpr e)]
      simpa only [OrderIso.apply_symm_apply] using slow _ _ (t.symm.strictMono e)
    · rw [dist_comm, abs_sub_comm, abs_of_pos (sub_pos.mpr e)]
      simpa only [OrderIso.apply_symm_apply] using slow _ _ (t.symm.strictMono e)
  refine ⟨⟨fun a => X (t.symm a), slow'⟩, t, fun a => ⟨rfl, ?_⟩⟩
  change X (t.symm (t a)) = X a
  rw [OrderIso.symm_apply_apply]

private theorem through {u v u' v' d : ℝ}
    (hd : d = 0 ∨ d = 1)
    (fixed : v' = v+d) (lo : u ≤ u'+d) (hi : u'+d ≤ u+1) :
    (u'+v')/2 - (u+v)/2 = dist (↑((u-v)/2) : Circle) (↑((u'-v')/2)) := by
  have hz : (↑d : Circle) = 0 := by
    rcases hd with rfl | rfl
    · exact AddCircle.coe_zero _
    · exact AddCircle.coe_period _
  have eq : (u'+v')/2 - (u+v)/2 = (u'-v')/2 - (u-v)/2 + d := by linarith
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
  have lift : (↑((u'-v')/2 - (u-v)/2) : Circle) = ↑((u'+v')/2 - (u+v)/2) := by
    rw [eq, AddCircle.coe_add, hz, add_zero]
  rw [lift, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr ?_]
  · exact (abs_of_nonneg (by linarith : 0 ≤ (u'+v')/2 - (u+v)/2)).symm
  · rw [abs_one, abs_le]
    constructor <;> linarith

private theorem through_rev {u v u' v' d : ℝ}
    (hd : d = 0 ∨ d = 1) (fixed : u' = u+d) (lo : v ≤ v'+d) (hi : v'+d ≤ v+1) :
    (u'+v')/2 - (u+v)/2 = dist (↑((u-v)/2) : Circle) (↑((u'-v')/2)) := by
  have h := through hd fixed lo hi
  rw [show (v-u)/2 = -((u-v)/2) by ring,
      show (v'-u')/2 = -((u'-v')/2) by ring,
      AddCircle.coe_neg, AddCircle.coe_neg, dist_neg_neg, add_comm v' u', add_comm v u] at h
  exact h

/-! ## One clock from each of the two circuits -/

private theorem around (a b c : Clock) (h : ∀ x, x < c (b (a x))) :
    ∃ x y z : Clock, (∀ s, y (a s) = x s) ∧ (∀ s, z (b s) = y s) ∧
      ∀ s, x (c s) = z s + 1 := by
  obtain ⟨x, hx⟩ := straighten ((a.trans b).trans c) h
  let y := a.symm.trans x
  let z := b.symm.trans y
  refine ⟨x, y, z, ?_, ?_, ?_⟩
  · intro s
    simp [y]
  · intro s
    simp [z]
  · intro s
    have h' := hx (a.symm (b.symm s))
    simpa [z, y] using h'

variable (α : Fin 3 → Fin 3 → Clock)
variable (self : ∀ i s, α i i s = s)
variable (relay : ∀ i j k s, α i k s ≤ α j k (α i j s))

include self relay in
/-- The reverse direct path bounds the advance from below. The other
two legs of the reverse circuit bound it from above. -/
private theorem bounds {i j k : Fin 3} {x y z : Clock} {d e f : ℝ}
    (h : d+e+f = 1) (h₁ : ∀ s, x (α j i s) = y s + d)
    (h₂ : ∀ s, y (α k j s) = z s + e) (h₃ : ∀ s, z (α i k s) = x s + f)
    (s : ℝ) : x s ≤ y (α i j s) + d ∧ y (α i j s) + d ≤ x s + 1 := by
  have hl := x.monotone (relay i j i s)
  rw [self, h₁] at hl
  have hu := y.monotone (relay i k j s)
  rw [h₂, h₃] at hu
  exact ⟨hl, by linarith⟩

include self relay in
/-- All six first arrivals agree after three independent changes of clocks.
There is no finite restriction on the date or number of transmissions.
The target curves need not come to rest. -/
theorem exact_arrivals (cw : ∀ s, s < α 2 0 (α 1 2 (α 0 1 s)))
    (ccw : ∀ s, s < α 1 0 (α 2 1 (α 0 2 s))) :
    ∃ (b : Fin 3 → Curve Circle) (t : Fin 3 → Clock),
      ∀ i j s, (b i).Arrives (b j) (t i s) (t j (α i j s)) := by
  obtain ⟨v₀, v₁, v₂, v01, v12, v20⟩ := around (α 0 1) (α 1 2) (α 2 0) cw
  obtain ⟨u₀, u₂', u₁', u02, u21, u10⟩ := around (α 0 2) (α 2 1) (α 1 0) ccw
  -- Put the cut between 2 and 0 in both families of rays.
  let u₁ := u₁'.trans (OrderIso.addRight 1)
  let u₂ := u₂'.trans (OrderIso.addRight 1)
  have u₀₂ (s) : u₂ (α 0 2 s) = u₀ s + 1 := congrArg (· + 1) (u02 s)
  have u₂₁ (s) : u₁ (α 2 1 s) = u₂ s + 0 := (congrArg (· + 1) (u21 s)).trans (add_zero _).symm
  have u₁₀ (s) : u₀ (α 1 0 s) = u₁ s + 0 := (u10 s).trans (add_zero _).symm
  have v₀₁ (s) : v₁ (α 0 1 s) = v₀ s + 0 := (v01 s).trans (add_zero _).symm
  have v₁₂ (s) : v₂ (α 1 2 s) = v₁ s + 0 := (v12 s).trans (add_zero _).symm
  let U : Fin 3 → Clock := ![u₀, u₁, u₂]
  let V : Fin 3 → Clock := ![v₀, v₁, v₂]
  choose b t ht hx using (fun i => motion (U i) (V i))
  refine ⟨b, t, fun i j s => ?_⟩
  unfold Curve.Arrives
  rw [hx, hx, ht, ht]
  by_cases eq : i = j
  · subst j
    rw [self, sub_self, dist_self]
  have plus : (0:ℝ)+0+1 = 1 := by norm_num
  have mid : (0:ℝ)+1+0 = 1 := by norm_num
  have first : (1:ℝ)+0+0 = 1 := by norm_num
  fin_cases i <;> fin_cases j <;> try exact (eq rfl).elim
  · have h := bounds α self relay plus u₁₀ u₂₁ u₀₂ s
    exact through (.inl rfl) (v₀₁ s) h.1 h.2
  · have h := bounds α self relay first v20 v₁₂ v₀₁ s
    exact through_rev (.inr rfl) (u₀₂ s) h.1 h.2
  · have h := bounds α self relay mid v₀₁ v20 v₁₂ s
    exact through_rev (.inl rfl) (u₁₀ s) h.1 h.2
  · have h := bounds α self relay mid u₂₁ u₀₂ u₁₀ s
    exact through (.inl rfl) (v₁₂ s) h.1 h.2
  · have h := bounds α self relay first u₀₂ u₁₀ u₂₁ s
    exact through (.inr rfl) (v20 s) h.1 h.2
  · have h := bounds α self relay plus v₁₂ v₀₁ v20 s
    exact through_rev (.inl rfl) (u₂₁ s) h.1 h.2

end PhysicalMemory.CircleClocks
