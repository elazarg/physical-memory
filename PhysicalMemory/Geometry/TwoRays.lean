module

public import PhysicalMemory.Geometry.Cosines

/-!
# Two geodesics from one point

If a metric space satisfies the law of cosines in small balls, the distance between the points of two geodesics that
start at one point and stay close to each other is given by the law of cosines at all times. This is statement (A) in
Section 5 of `notes/CUTPOINTS.md`.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {X : Type} [MetricSpace X] {k r h : ℝ}

/-- `G` is a shortest path of unit speed on all intervals of length `ρ` in `[a, b]`. -/
def LocalRay (G : ℝ → X) (ρ a b : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |t - s| ≤ ρ → dist (G s) (G t) = |t - s|

theorem LocalRay.mono {G : ℝ → X} {ρ ρ' a b a' b' : ℝ} (H : LocalRay G ρ a b) (hρ : ρ' ≤ ρ) (ha : a ≤ a')
    (hb : b' ≤ b) : LocalRay G ρ' a' b' := fun s hs t ht hst =>
  H s ⟨ha.trans hs.1, hs.2.trans hb⟩ t ⟨ha.trans ht.1, ht.2.trans hb⟩ (hst.trans hρ)

theorem LocalRay.isRay {G : ℝ → X} {ρ a b a' b' : ℝ} (H : LocalRay G ρ a b) (ha : a ≤ a') (hb : b' ≤ b)
    (hρ : b' - a' ≤ ρ) : IsRay G a' b' := fun s hs t ht =>
  H s ⟨ha.trans hs.1, hs.2.trans hb⟩ t ⟨ha.trans ht.1, ht.2.trans hb⟩
    (abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩)

theorem IsRay.localRay {G : ℝ → X} {ρ a b : ℝ} (H : IsRay G a b) : LocalRay G ρ a b := fun s hs t ht _ => H s hs t ht

/-- The law of cosines for the sides `s`, `t` and the cosine `δ` of the angle. -/
noncomputable def third (k δ s t : ℝ) : ℝ := vs k s + vs k t - k * vs k s * vs k t - δ * sn k s * sn k t

theorem third_comm (δ s t : ℝ) : third k δ s t = third k δ t s := by simp only [third]; ring

theorem third_self (δ t : ℝ) : third k δ t t = (1 - δ) * sn k t ^ 2 := by
  have := sq_sn (k := k) t
  simp only [third]; linear_combination this * (-1)

theorem lawful_third (δ s : ℝ) (I : Set ℝ) : Lawful k (third k δ s) I :=
  ⟨vs k s, -(δ * sn k s), fun t _ => by simp only [third, cs_eq]; ring⟩

/-- Two solutions that agree at two times are equal. -/
theorem Lawful.eqOn {f g : ℝ → ℝ} {I : Set ℝ} (hf : Lawful k f I) (hg : Lawful k g I) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ I)
    (h₂ : t₂ ∈ I) (hs : sn k (t₂ - t₁) ≠ 0) (e₁ : f t₁ = g t₁) (e₂ : f t₂ = g t₂) : EqOn f g I := by
  obtain ⟨α, β, hf⟩ := hf
  obtain ⟨α', β', hg⟩ := hg
  rw [hf _ h₁, hg _ h₁] at e₁
  rw [hf _ h₂, hg _ h₂] at e₂
  rw [sn_sub] at hs
  have k1 : (α - α') * (sn k t₂ * cs k t₁ - cs k t₂ * sn k t₁) = 0 := by linear_combination e₁ * sn k t₂ - e₂ * sn k t₁
  have k2 : (β - β') * (sn k t₂ * cs k t₁ - cs k t₂ * sn k t₁) = 0 := by linear_combination e₂ * cs k t₁ - e₁ * cs k t₂
  have k3 := sub_eq_zero.1 ((mul_eq_zero.1 k1).resolve_right hs)
  have k4 := sub_eq_zero.1 ((mul_eq_zero.1 k2).resolve_right hs)
  intro t ht
  rw [hf t ht, hg t ht, k3, k4]

/-- A step `h` that is small for the law of cosines in balls of radius `r`. -/
structure Step (k r h : ℝ) : Prop where
  pos : 0 < h
  le : 16 * h ≤ r
  short : Short k r

theorem Step.sn_ne (H : Step k r h) {t : ℝ} (h0 : 0 < t) (ht : t ≤ 2 * h) : sn k t ≠ 0 :=
  (sn_pos (H.short.mono h0 (by linarith [H.le, H.pos]))).ne'

variable {G G' : ℝ → X} {T T' : ℝ}

/-- The formula holds on a square if it does on a smaller one. -/
theorem square_step (H : LawOfCosines X k r) (hs : Step k r h) {δ a : ℝ} (ha : 0 ≤ a) (hT : a ≤ T) (hT' : a ≤ T')
    (hG : LocalRay G (2 * h) 0 T) (hG' : LocalRay G' (2 * h) 0 T') (hc : dist (G a) (G' a) < r / 4)
    (hf : ∀ s ∈ Icc a (min (a + h) T), ∀ t ∈ Icc a (min (a + h) T'), vs k (dist (G s) (G' t)) = third k δ s t) :
    ∀ s ∈ Icc a (min (a + 2 * h) T), ∀ t ∈ Icc a (min (a + 2 * h) T'), vs k (dist (G s) (G' t)) = third k δ s t := by
  have h0 := hs.pos
  have hr := hs.le
  have ma : ∀ {T : ℝ}, a ≤ T → a ∈ Icc 0 T := fun h => ⟨ha, h⟩
  have mem : ∀ {T s : ℝ}, s ∈ Icc a (min (a + 2 * h) T) → s ∈ Icc 0 T ∧ |s - a| ≤ 2 * h := fun h => by
    have := h.2.trans (min_le_left _ _)
    exact ⟨⟨ha.trans h.1, h.2.trans (min_le_right _ _)⟩, abs_le.2 ⟨by linarith [h.1], by linarith⟩⟩
  -- everything is in one ball
  have b1 : ∀ s ∈ Icc a (min (a + 2 * h) T), G s ∈ ball (G a) r := fun s hs => by
    obtain ⟨k1, k2⟩ := mem hs
    rw [mem_ball', hG a (ma hT) s k1 k2]; linarith
  have b2 : ∀ t ∈ Icc a (min (a + 2 * h) T'), G' t ∈ ball (G a) r := fun t ht => by
    obtain ⟨k1, k2⟩ := mem ht
    have := dist_triangle (G a) (G' a) (G' t)
    rw [hG' a (ma hT') t k1 k2] at this
    rw [mem_ball']; linarith
  have r1 : IsRay G a (min (a + 2 * h) T) := hG.isRay ha (min_le_right _ _) (by linarith [min_le_left (a + 2 * h) T])
  have r2 : IsRay G' a (min (a + 2 * h) T') :=
    hG'.isRay ha (min_le_right _ _) (by linarith [min_le_left (a + 2 * h) T'])
  -- a solution that is known on the first half
  have ext : ∀ {T : ℝ} {f g : ℝ → ℝ}, a ≤ T → Lawful k f (Icc a (min (a + 2 * h) T)) →
      Lawful k g (Icc a (min (a + 2 * h) T)) → (∀ t ∈ Icc a (min (a + h) T), f t = g t) →
      ∀ t ∈ Icc a (min (a + 2 * h) T), f t = g t := fun {T f g} hT hf hg e t ht => by
    rcases hT.eq_or_lt with rfl | hT
    · exact e t ⟨ht.1, ht.2.trans (by rw [min_eq_right (by linarith), min_eq_right (by linarith)])⟩
    have k1 : a < min (a + h) T := lt_min (by linarith) hT
    have k2 : min (a + h) T ≤ min (a + 2 * h) T := min_le_min_right _ (by linarith)
    refine hf.eqOn hg (t₁ := a) (t₂ := min (a + h) T) ⟨le_rfl, k1.le.trans k2⟩ ⟨k1.le, k2⟩
      (hs.sn_ne (sub_pos.2 k1) (by linarith [min_le_left (a + h) T])) (e _ ⟨le_rfl, k1.le⟩) (e _ ⟨k1.le, le_rfl⟩) ht
  have half : ∀ s ∈ Icc a (min (a + h) T), ∀ t ∈ Icc a (min (a + 2 * h) T'), vs k (dist (G s) (G' t)) = third k δ s t :=
    fun s hs => ext hT' (H (G a) (G s) (b1 s ⟨hs.1, hs.2.trans (min_le_min_right _ (by linarith))⟩) G' _ _ r2 b2)
      (lawful_third δ s _) (hf s hs)
  intro s hs t ht
  have k1 := H (G a) (G' t) (b2 t ht) G _ _ r1 b1
  have k2 := ext hT k1 (lawful_third δ t _) (fun s hs => by rw [dist_comm, third_comm]; exact half s hs t ht) s hs
  rw [dist_comm, third_comm]; exact k2

/-- Statement (A) of the notes. -/
theorem exists_third (H : LawOfCosines X k r) (hs : Step k r h) (hT : 0 < T) (hT' : 0 < T')
    (hG : LocalRay G (2 * h) 0 T) (hG' : LocalRay G' (2 * h) 0 T') (h0 : G 0 = G' 0)
    (hc : ∀ s ∈ Icc 0 T, s ≤ T' → dist (G s) (G' s) < r / 4) :
    ∃ δ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T', |s - t| ≤ h → vs k (dist (G s) (G' t)) = third k δ s t := by
  have hh := hs.pos
  have hr := hs.le
  -- the first square
  obtain ⟨δ, hδ⟩ : ∃ δ, ∀ s ∈ Icc 0 (min (2 * h) T), ∀ t ∈ Icc 0 (min (2 * h) T'),
      vs k (dist (G s) (G' t)) = third k δ s t := by
    have mem : ∀ {T s : ℝ}, s ∈ Icc 0 (min (2 * h) T) → s ∈ Icc 0 T ∧ s ≤ 2 * h := fun h =>
      ⟨⟨h.1, h.2.trans (min_le_right _ _)⟩, h.2.trans (min_le_left _ _)⟩
    have d1 : ∀ s ∈ Icc 0 (min (2 * h) T), dist (G 0) (G s) = s := fun s hs => by
      obtain ⟨k1, k2⟩ := mem hs
      rw [hG 0 ⟨le_rfl, hT.le⟩ s k1 (by rwa [sub_zero, abs_of_nonneg hs.1]), sub_zero, abs_of_nonneg hs.1]
    have d2 : ∀ t ∈ Icc 0 (min (2 * h) T'), dist (G 0) (G' t) = t := fun t ht => by
      obtain ⟨k1, k2⟩ := mem ht
      rw [h0, hG' 0 ⟨le_rfl, hT'.le⟩ t k1 (by rwa [sub_zero, abs_of_nonneg ht.1]), sub_zero, abs_of_nonneg ht.1]
    have b1 : ∀ s ∈ Icc 0 (min (2 * h) T), G s ∈ ball (G 0) r := fun s hs => by
      rw [mem_ball', d1 s hs]; linarith [(mem hs).2]
    have b2 : ∀ t ∈ Icc 0 (min (2 * h) T'), G' t ∈ ball (G 0) r := fun t ht => by
      rw [mem_ball', d2 t ht]; linarith [(mem ht).2]
    have r1 : IsRay G 0 (min (2 * h) T) := hG.isRay le_rfl (min_le_right _ _) (by linarith [min_le_left (2 * h) T])
    have r2 : IsRay G' 0 (min (2 * h) T') := hG'.isRay le_rfl (min_le_right _ _) (by linarith [min_le_left (2 * h) T'])
    have p1 : 0 < min (2 * h) T := lt_min (by linarith) hT
    have p2 : 0 < min (2 * h) T' := lt_min (by linarith) hT'
    have row : ∀ s ∈ Icc 0 (min (2 * h) T), ∃ β, ∀ t ∈ Icc 0 (min (2 * h) T'),
        vs k (dist (G s) (G' t)) = vs k s * cs k t + β * sn k t + vs k t := fun s hs => by
      obtain ⟨α, β, e⟩ := H (G 0) (G s) (b1 s hs) G' _ _ r2 b2
      have := e 0 ⟨le_rfl, p2.le⟩
      simp only [cs_zero, sn_zero, vs_zero, ← h0, mul_one, mul_zero, add_zero] at this
      rw [dist_comm, d1 s hs] at this
      exact ⟨β, fun t ht => by rw [this]; exact e t ht⟩
    have col : ∀ t ∈ Icc 0 (min (2 * h) T'), ∃ β, ∀ s ∈ Icc 0 (min (2 * h) T),
        vs k (dist (G s) (G' t)) = vs k t * cs k s + β * sn k s + vs k s := fun t ht => by
      obtain ⟨α, β, e⟩ := H (G 0) (G' t) (b2 t ht) G _ _ r1 b1
      have := e 0 ⟨le_rfl, p1.le⟩
      simp only [cs_zero, sn_zero, vs_zero, mul_one, mul_zero, add_zero] at this
      rw [dist_comm, d2 t ht] at this
      exact ⟨β, fun s hs => by rw [this, dist_comm]; exact e s hs⟩
    set s₀ := min (2 * h) T
    have ms : s₀ ∈ Icc 0 s₀ := ⟨p1.le, le_rfl⟩
    have ne : sn k s₀ ≠ 0 := hs.sn_ne p1 (min_le_left _ _)
    obtain ⟨β₀, e₀⟩ := row s₀ ms
    refine ⟨-β₀ / sn k s₀, fun s hs t ht => ?_⟩
    obtain ⟨γ, e⟩ := col t ht
    have k1 := (e₀ t ht).symm.trans (e s₀ ms)
    rw [e s hs]
    simp only [cs_eq, third] at k1 ⊢
    field_simp
    linear_combination (-sn k s) * k1
  -- the chain of squares
  have chain : ∀ i : ℕ, i * h ≤ T → i * h ≤ T' → ∀ s ∈ Icc (i * h) (min (i * h + 2 * h) T),
      ∀ t ∈ Icc (i * h) (min (i * h + 2 * h) T'), vs k (dist (G s) (G' t)) = third k δ s t := fun i => by
    induction i with
    | zero => simpa using fun _ _ => hδ
    | succ i ih =>
      push_cast
      intro k1 k2
      have k3 : 0 ≤ (i : ℝ) * h := by positivity
      have k4 := ih (by linarith) (by linarith)
      have e : ((i : ℝ) + 1) * h = i * h + h := by ring
      rw [e] at k1 k2 ⊢
      refine square_step H hs (by linarith) k1 k2 hG hG' (hc _ ⟨by linarith, k1⟩ k2) fun s hs t ht => ?_
      have e2 : (i : ℝ) * h + h + h = i * h + 2 * h := by ring
      rw [e2] at hs ht
      exact k4 s ⟨by linarith [hs.1], hs.2⟩ t ⟨by linarith [ht.1], ht.2⟩
  refine ⟨δ, fun s hs' t ht hst => ?_⟩
  obtain ⟨a1, a2⟩ := abs_le.1 hst
  have m0 : 0 ≤ min s t := le_min hs'.1 ht.1
  have f1 := Nat.floor_le (div_nonneg m0 hh.le)
  have f2 := Nat.lt_floor_add_one (min s t / h)
  rw [le_div_iff₀ hh] at f1
  rw [div_lt_iff₀ hh] at f2
  have m1 := f1.trans (min_le_left s t)
  have m2 := f1.trans (min_le_right s t)
  have m3 : s ≤ min s t + h := by rcases min_choice s t with e | e <;> rw [e] <;> linarith
  have m4 : t ≤ min s t + h := by rcases min_choice s t with e | e <;> rw [e] <;> linarith
  exact chain _ (m1.trans hs'.2) (m2.trans ht.2) s ⟨m1, le_min (by linarith) hs'.2⟩ t ⟨m2, le_min (by linarith) ht.2⟩

end PhysicalMemory
