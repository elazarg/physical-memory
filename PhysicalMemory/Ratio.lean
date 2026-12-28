module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.Linarith

/-!
# Recovering a ratio with widely separated comparisons

The detour in `notes/INVERSE.md`. A reference increment d can be tested
at every point of a finite sample. For w, only one direction of comparison
is available at a time, and its starting points must be more than K apart.
Inserting many d steps after each w step permits arbitrary rational cuts.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

open Filter

variable {d w d' w' K : ℝ}

private def Reference (d d' : ℝ) (F : Finset ℝ) (f : ℝ → ℝ) : Prop :=
  StrictMonoOn f (F : Set ℝ) ∧ ∀ x ∈ F, ∀ y ∈ F,
    (x + d < y → f x + d' < f y) ∧ (y < x + d → f y < f x + d')

private def Probe (w w' : ℝ) (b : Bool) (f : ℝ → ℝ) (x y : ℝ) : Prop :=
  (b = true → x + w < y → f x + w' < f y) ∧ (b = false → y < x + w → f y < f x + w')

private def Transfer (d w d' w' K : ℝ) : Prop :=
  ∀ F S : Finset ℝ, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → K < |x-y|) → ∀ b : Bool, ∃ f : ℝ → ℝ,
    Reference d d' F f ∧ ∀ x ∈ S, ∀ y ∈ F, Probe w w' b f x y

private theorem sample (x : ℝ) : ∀ᶠ F : Finset ℝ in atTop, x ∈ F := by
  filter_upwards [eventually_ge_atTop ({x} : Finset ℝ)] with F hF
  exact hF (by simp)

/-- A finite sample suffices to compare a route of n reference steps to a deadline.
The filter at the top of finite sets means that adding more sample points is harmless. -/
private theorem steps (d d' x y : ℝ) (n : ℕ) :
    ∀ᶠ F : Finset ℝ in atTop, ∀ f, Reference d d' F f →
      (x + n*d < y → f x + n*d' < f y) ∧ (y < x + n*d → f y < f x + n*d') := by
  induction n generalizing y with
  | zero =>
    filter_upwards [sample x, sample y] with F hx hy f h
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact ⟨fun hxy => h.1 hx hy hxy, fun hyx => h.1 hy hx hyx⟩
  | succ n ih =>
    let z := (x + n*d + y - d) / 2
    filter_upwards [sample z, sample y, ih z] with F hz hy hi f h
    have hr := h.2 z hz y hy
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    constructor
    · intro hxy
      have h₁ := (hi f h).1 (by unfold z; linarith)
      have h₂ := hr.1 (by unfold z; linarith)
      linarith
    · intro hyx
      have h₁ := (hi f h).2 (by unfold z; linarith)
      have h₂ := hr.2 (by unfold z; linarith)
      linarith

/-- At 0, u, …, (n−1)u, test one w followed by m steps of d. -/
private theorem repeated (d w d' w' u : ℝ) (m n : ℕ) :
    ∀ᶠ F : Finset ℝ in atTop, ∀ b f, Reference d d' F f →
      (∀ i : ℕ, i < n → ∀ y ∈ F, Probe w w' b f (i*u) y) →
      (b = true → w + m*d < u → f 0 + n*(w' + m*d') ≤ f (n*u)) ∧
      (b = false → u < w + m*d → f (n*u) ≤ f 0 + n*(w' + m*d')) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let z := n*u + (w + u - m*d)/2
    filter_upwards [ih, sample z, steps d d' z (n.succ*u) m] with F hi hz hs b f h hp
    have hpre := hi b f h (fun i hni => hp i (Nat.lt_succ_of_lt hni))
    have hr := hp n (Nat.lt_succ_self n) z hz
    have ht := hs f h
    rw [Nat.cast_succ] at ht ⊢
    constructor
    · intro hb hu
      have h₁ := hpre.1 hb hu
      have h₂ := hr.1 hb (by unfold z; linarith)
      have h₃ := ht.1 (by unfold z; linarith)
      linarith
    · intro hb hu
      have h₁ := hpre.2 hb hu
      have h₂ := hr.2 hb (by unfold z; linarith)
      have h₃ := ht.2 (by unfold z; linarith)
      linarith

private theorem cut (h : Transfer d w d' w' K) (hk : 0 < K)
    {u : ℝ} (hu : K < u) (m n p : ℕ) :
    (w + m*d < u → n*u < p*d → n*(w' + m*d') < p*d') ∧
    (u < w + m*d → p*d < n*u → p*d' < n*(w' + m*d')) := by
  let S := (Finset.range n).image fun i : ℕ => (i:ℝ)*u
  have hgap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → K < |x-y| := by
    intro x hx y hy hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hstep : ∀ i j : ℕ, i < j → K < j*u - i*u := by
      intro i j hij
      have hle : (i:ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
      linarith [mul_le_mul_of_nonneg_right hle (hk.trans hu).le]
    rcases lt_or_gt_of_ne (show i ≠ j from fun he => hne (he ▸ rfl)) with hij | hij
    · exact lt_of_lt_of_le (hstep i j hij) (by rw [abs_sub_comm]; exact le_abs_self _)
    · exact (hstep _ _ hij).trans_le (le_abs_self _)
  obtain ⟨F, hi, hj⟩ := ((repeated d w d' w' u m n).and (steps d d' 0 (n*u) p)).exists
  constructor
  · intro hr hs
    obtain ⟨f, hf, hp⟩ := h F S hgap true
    have h₁ := (hi true f hf (fun i hn => hp _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))).1 rfl hr
    linarith [(hj f hf).2 (by linarith)]
  · intro hr hs
    obtain ⟨f, hf, hp⟩ := h F S hgap false
    have h₁ := (hi false f hf (fun i hn => hp _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))).2 rfl hr
    linarith [(hj f hf).1 (by linarith)]

private theorem fraction {x y : ℝ} (hx : 0 < x) (h : x < y) :
    ∃ p n : ℕ, 0 < (n:ℝ) ∧ x < (p:ℝ) / n ∧ (p:ℝ) / n < y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (y-x)⁻¹
  obtain ⟨z, hlo, hhi⟩ := exists_div_btwn h hn
  have hn' := (inv_pos.mpr (sub_pos.mpr h)).trans hn
  have hz : 0 < (z:ℝ) := (mul_pos hx hn').trans ((lt_div_iff₀ hn').mp hlo)
  have hcast : (z.toNat:ℝ) = z := by
    have hnat : 0 ≤ z := by exact_mod_cast hz.le
    exact_mod_cast Int.toNat_of_nonneg hnat
  exact ⟨z.toNat, n, hn', hcast.symm ▸ hlo, hcast.symm ▸ hhi⟩

private theorem positive (hd : 0 < d) (hk : 0 < K) (h : Transfer d w d' w' K) :
    ∃ a : ℝ, 0 < a ∧ d' = a*d ∧ w' = a*w := by
  obtain ⟨f, hf, _⟩ := h {0} ∅ (by simp) true
  have hd' : 0 < d' := by
    have := (hf.2 0 (by simp) 0 (by simp)).2 (by linarith)
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((K-w)/d)
  have hstep : K < w + m*d := by linarith [(div_lt_iff₀ hd).mp hm]
  have heq : (w + m*d)/d = (w' + m*d')/d' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨p, n, hn, hlo, hhi⟩ := fraction (div_pos (hk.trans hstep) hd) hlt
      have hl := (div_lt_div_iff₀ hd hn).mp hlo
      have hr := (div_lt_div_iff₀ hn hd').mp hhi
      obtain ⟨u, hu, hu'⟩ := exists_between ((lt_div_iff₀ hn).mpr hl)
      have hc := (cut h hk (hstep.trans hu) m n p).1 hu (by linarith [(lt_div_iff₀ hn).mp hu'])
      linarith
    · have hlo : max (K/d) ((w' + m*d')/d') < (w + m*d)/d :=
        max_lt (div_lt_div_of_pos_right hstep hd) hlt
      obtain ⟨p, n, hn, hlow, hhi⟩ :=
        fraction ((div_pos hk hd).trans_le (le_max_left _ _)) hlo
      obtain ⟨hk', hr⟩ := max_lt_iff.mp hlow
      have hl := (div_lt_div_iff₀ hn hd).mp hhi
      have hK := (lt_div_iff₀ hn).mpr ((div_lt_div_iff₀ hd hn).mp hk')
      obtain ⟨u, hu, hu'⟩ := exists_between ((div_lt_iff₀ hn).mpr hl)
      have hc := (cut h hk (hK.trans hu) m n p).2 hu' (by linarith [(div_lt_iff₀ hn).mp hu])
      linarith [(div_lt_div_iff₀ hd' hn).mp hr]
  refine ⟨d'/d, div_pos hd' hd, (div_mul_cancel₀ _ hd.ne').symm, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hd.ne']
  linarith [(div_eq_div_iff hd.ne' hd'.ne').mp heq]

/-- Inclusion of the finite strict tests already forces a single scale for
both increments. Tests may choose a new increasing map for each finite sample
and for each direction of the sparse comparisons. -/
theorem ratio {d w d' w' K : ℝ} (hd : d ≠ 0) (hk : 0 < K)
    (h : ∀ (F S : Finset ℝ), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → K < |x-y|) → ∀ b : Bool,
      ∃ f : ℝ → ℝ, StrictMonoOn f (F : Set ℝ) ∧
        (∀ x ∈ F, ∀ y ∈ F, (x+d < y → f x+d' < f y) ∧ (y < x+d → f y < f x+d')) ∧
        (∀ x ∈ S, ∀ y ∈ F, (b = true → x+w < y → f x+w' < f y) ∧
          (b = false → y < x+w → f y < f x+w'))) :
    ∃ a : ℝ, 0 < a ∧ d' = a*d ∧ w' = a*w := by
  rcases lt_or_gt_of_ne hd with hn | hp
  · have hneg : Transfer (-d) w (-d') w' K := by
      intro F S hs b
      obtain ⟨f, hf, hc, hw⟩ := h F S hs b
      refine ⟨f, ⟨hf, ?_⟩, hw⟩
      intro x hx y hy
      have hr := hc y hy x hx
      constructor
      · intro hxy
        linarith [hr.2 (by linarith)]
      · intro hyx
        linarith [hr.1 (by linarith)]
    obtain ⟨a, ha, h₁, h₂⟩ := positive (neg_pos.mpr hn) hk hneg
    exact ⟨a, ha, by linarith, h₂⟩
  · apply positive hp hk
    intro F S hs b
    obtain ⟨f, hf, hc, hw⟩ := h F S hs b
    exact ⟨f, ⟨hf, hc⟩, hw⟩

end PhysicalMemory.Fixed
