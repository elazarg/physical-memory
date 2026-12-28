module

public import PhysicalMemory.DistanceProfile
public import PhysicalMemory.Ring

/-!
# The seven reads force two distance profiles

Write g(t) = t + f(t), k(t) = t - f(t) for the distance f to a point.
Both functions are increasing in the weak sense. Three successive strict
increases, in g, k, g or in k, g, k, give the required reads. In their
absence the graph follows one of the two extremal profiles throughout.
-/

@[expose] public section

namespace PhysicalMemory

open Set

private theorem dichotomy {g k : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : MonotoneOn g (Icc 0 L)) (hk : MonotoneOn k (Icc 0 L))
    (hsum : ∀ t, g t + k t = 2*t)
    (forward : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc s L, g 0 < g s → k s < k t → g t < g L → False)
    (backward : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc s L, k 0 < k s → g s < g t → k t < k L → False) :
    (∀ r ∈ Icc 0 L, g r = g 0 ∨ k r = k L) ∨ (∀ r ∈ Icc 0 L, k r = k 0 ∨ g r = g L) := by
  have h₀ := left_mem_Icc.mpr hL
  have h₁ := right_mem_Icc.mpr hL
  apply or_iff_not_imp_right.mpr
  intro hu
  push Not at hu
  obtain ⟨t, ht, kt, gt⟩ := hu
  have hk₀ := (hk h₀ ht ht.1).lt_of_ne kt.symm
  have hg₁ := (hg ht h₁ ht.2).lt_of_ne gt
  -- At t one of the two lower bounds must be attained. Step a little
  -- to the left, far enough for a strict change but keeping k above k(0).
  have split : g t = g 0 ∨ k t = k L := by
    by_contra! hn
    let s := t - (k t - k 0)/4
    have st : s < t := by unfold s; linarith
    have hs : s ∈ Icc 0 L := ⟨by unfold s; linarith [hg h₀ ht ht.1, hsum 0, hsum t],
      st.le.trans ht.2⟩
    have ks : k 0 < k s := by
      have e : 4*s = 4*t - (k t - k 0) := by unfold s; ring
      linarith [hsum s, hsum t, hg hs ht st.le]
    rcases (hg hs ht st.le).eq_or_lt with he | he
    · exact forward s hs t ⟨st.le, ht.2⟩ (he.symm ▸ (hg h₀ ht ht.1).lt_of_ne hn.1.symm)
        (by linarith [hsum s, hsum t]) hg₁
    · exact backward s hs t ⟨st.le, ht.2⟩ ks he ((hk ht h₁ ht.2).lt_of_ne hn.2)
  intro r hr
  by_contra! hn
  have gr := (hg h₀ hr hr.1).lt_of_ne hn.1.symm
  have kr := (hk hr h₁ hr.2).lt_of_ne hn.2
  rcases le_total r t with h | h
  · apply forward r hr t ⟨h, ht.2⟩ gr _ hg₁
    rcases split with he | he <;> linarith [hg hr ht h]
  · apply backward t ht r ⟨h, hr.2⟩ hk₀ _ kr
    rcases split with he | he <;> linarith [hk ht hr h]

variable {X : Type} [MetricSpace X]

private theorem distance_mono {γ : ℝ → X} {L : ℝ} (hγ : IsRay γ 0 L) (c : X)
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (h : s ≤ t) :
    s + dist c (γ s) ≤ t + dist c (γ t) ∧ s - dist c (γ s) ≤ t - dist c (γ t) := by
  have d := hγ s hs t ht
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at d
  constructor <;> linarith [dist_triangle c (γ s) (γ t), dist_triangle c (γ t) (γ s),
    dist_comm (γ t) (γ s)]

private theorem twoProfiles_of_no_alternation
    (hn : ∀ (γ : ℝ → X) (L : ℝ), IsRay γ 0 L → ∀ (c : X) s, s ∈ Icc 0 L →
      ∀ t ∈ Icc s L, 0 + dist c (γ 0) < s + dist c (γ s) →
        s - dist c (γ s) < t - dist c (γ t) → t + dist c (γ t) < L + dist c (γ L) → False) :
    TwoProfiles X := by
  intro γ L hL hγ c
  let g (t : ℝ) := t + dist c (γ t)
  let k (t : ℝ) := t - dist c (γ t)
  have hg : MonotoneOn g (Icc 0 L) := fun _ hs _ ht h => (distance_mono hγ c hs ht h).1
  have hk : MonotoneOn k (Icc 0 L) := fun _ hs _ ht h => (distance_mono hγ c hs ht h).2
  have rev : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc s L, k 0 < k s → g s < g t → k t < k L → False := by
    intro s hs t ht h₁ h₂ h₃
    apply hn _ _ hγ.reverse c (L-t) ⟨by linarith [ht.2], by linarith [hs.1, ht.1]⟩
      (L-s) ⟨by linarith [ht.1], by linarith [hs.1]⟩
    all_goals
      simp only [sub_zero, sub_sub_cancel, sub_self]
      unfold g k at *
      linarith
  rcases dichotomy hL hg hk (by intro t; unfold g k; ring) (hn _ _ hγ c) rev with h | h
  · left
    intro t ht
    have a := hg (left_mem_Icc.mpr hL) ht ht.1
    have b := hk ht (right_mem_Icc.mpr hL) ht.2
    apply le_antisymm _ (max_le (by unfold g at a; linarith) (by unfold k at b; linarith))
    rcases h t ht with e | e
    · exact le_max_of_le_left (by unfold g at e; linarith)
    · exact le_max_of_le_right (by unfold k at e; linarith)
  · right
    intro t ht
    have a := hk (left_mem_Icc.mpr hL) ht ht.1
    have b := hg ht (right_mem_Icc.mpr hL) ht.2
    apply le_antisymm (le_min (by unfold k at a; linarith) (by unfold g at b; linarith))
    rcases h t ht with e | e
    · exact min_le_of_left_le (by unfold k at e; linarith)
    · exact min_le_of_right_le (by unfold g at e; linarith)

theorem twoProfiles_iff_no_strict : TwoProfiles X ↔ ¬ StrictProfile X := by
  constructor
  · rintro H ⟨γ, L, c, hγ, t, ht, h₁, h₂⟩
    rcases H γ L (ht.1.trans ht.2) hγ c with h | h
    · exact h₁.ne (h t ht).symm
    · exact h₂.ne (h t ht)
  intro hn
  apply twoProfiles_of_no_alternation
  intro γ L hγ c s hs t ht h₁ h₂ h₃
  -- Somewhere between s and t, k takes a strictly intermediate value.
  let k (u : ℝ) := u - dist c (γ u)
  have sub : Icc s t ⊆ Icc 0 L := Icc_subset_Icc hs.1 ht.2
  have hc : ContinuousOn k (Icc s t) := by
    have := hγ.continuousOn.mono sub
    unfold k
    fun_prop
  obtain ⟨a, ha, ha'⟩ := exists_between (show k s < k t from h₂)
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc ht.1 hc (show a ∈ Icc (k s) (k t) from ⟨ha.le, ha'.le⟩)
  have hu' := sub hu
  have ht' := sub (right_mem_Icc.mpr ht.1)
  obtain ⟨gs, ks⟩ := distance_mono hγ c hs hu' hu.1
  obtain ⟨gt, kt⟩ := distance_mono hγ c hu' ht' hu.2
  have k₀ := (distance_mono hγ c (left_mem_Icc.mpr (hs.1.trans hs.2)) hs hs.1).2
  have kL := (distance_mono hγ c ht' (right_mem_Icc.mpr (hs.1.trans hs.2)) ht.2).2
  apply hn
  refine ⟨γ, L, c, hγ, u, hu', ?_⟩
  unfold k at ha ha'
  rw [max_lt_iff, lt_min_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

namespace Ring

variable [Nonempty X]

private theorem alternating (hn : ¬ Possible (World.rest X) program values)
    {γ : ℝ → X} {L : ℝ} (hγ : IsRay γ 0 L) (c : X)
    (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc s L)
    (h₁ : 0 + dist c (γ 0) < s + dist c (γ s))
    (h₂ : s - dist c (γ s) < t - dist c (γ t))
    (h₃ : t + dist c (γ t) < L + dist c (γ L)) : False := by
  have hL := hs.1.trans hs.2
  have ht' : t ∈ Icc 0 L := ⟨hs.1.trans ht.1, ht.2⟩
  apply hn
  refine possible_iff.mpr ⟨γ 0, γ t, c, γ s, γ L, ?_⟩
  rw [dist_comm _ c, dist_comm (γ t) c, dist_comm (γ t) (γ s),
    hγ s hs t ht', abs_of_nonneg (sub_nonneg.mpr ht.1), (hγ.ends ht').2,
    (hγ.ends hs).1, (hγ.ends (right_mem_Icc.mpr hL)).1]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem profiles (hn : ¬ Possible (World.rest X) program values) : TwoProfiles X :=
  twoProfiles_of_no_alternation fun _ _ => alternating hn

end Ring

end PhysicalMemory
