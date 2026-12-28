module

public import PhysicalMemory.ClockShift
public import PhysicalMemory.Geometry.Dimension

/-!
# Replaying Euclidean schedules at rest in a small ball

Use a common scale for the issue times and a slightly smaller one for
the sites. Relative to the time scale, no trip takes longer than before.
This preserves a return that arrived exactly at a read. A finite margin
keeps late returns late and preserves the landing order on each register.
-/

@[expose] public section

namespace PhysicalMemory

open Filter Topology Metric Set

variable {X : Type} [MetricSpace X] {m d : ℕ} {p : X} {ρ : ℝ}

local notation "V" => EuclideanSpace ℝ (Fin m)

/-- After division by a common scale, a finite set admits a nonexpanding
copy with arbitrarily small additive error. Coincident sites stay together. -/
theorem FlatAt.exists_contraction (hp : FlatAt d p) (hd : m ≤ d) (hρ : 0 < ρ)
    {δ : ℝ} (hδ : 0 < δ) (S : Set V) (hS : S.Finite) :
    ∃ s > 0, ∃ f : V → X, (∀ a ∈ S, f a ∈ ball p ρ) ∧
      ∀ a ∈ S, ∀ b ∈ S, s * (dist a b - δ) ≤ dist (f a) (f b) ∧ dist (f a) (f b) ≤ s * dist a b := by
  have : Finite S := hS.to_subtype
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a b : S,
      (a.val ≠ b.val → t < dist a.val b.val) ∧ t * (t + dist a.val b.val) < δ := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine Eventually.and ?_ ((ht.mul (ht.add_const _)).eventually_lt_const (by simpa using hδ))
    by_cases h : a.val = b.val
    · exact .of_forall fun _ h' => (h' h).elim
    exact (ht.eventually_lt_const (dist_pos.mpr h)).mono fun _ h _ => h
  obtain ⟨t, ht, ht'⟩ := (small.and self_mem_nhdsWithin).exists
  change 0 < t at ht'
  let J : V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hd)
  obtain ⟨ε, hε, _, g, hball, hdist⟩ := hp (J '' S) (hS.image J) (t^2) (by positivity) ρ hρ
  refine ⟨ε * (1+t), by positivity, g ∘ J, fun a ha => mem_ball'.mpr (hball _ (mem_image_of_mem J ha)), ?_⟩
  intro a ha b hb
  have h := hdist _ (mem_image_of_mem J ha) _ (mem_image_of_mem J hb)
  rw [J.isometry.dist_eq] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have ht₁ : a ≠ b → t < dist a b := (ht ⟨a,ha⟩ ⟨b,hb⟩).1
  have ht₂ : t * (t + dist a b) < δ := (ht ⟨a,ha⟩ ⟨b,hb⟩).2
  simp only [Function.comp_apply]
  constructor
  · linarith only [hlo, mul_lt_mul_of_pos_left ht₂ hε, show 0 < ε * t * δ by positivity]
  · by_cases h : a = b
    · simp [h]
    linarith only [hhi, mul_lt_mul_of_pos_left (ht₁ h) (mul_pos hε ht')]

private theorem eventually_gap (a b : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), a < b → a + 2*δ < b := by
  by_cases h : a < b
  · filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr h))] with δ hδ _
    linarith only [hδ.2]
  exact .of_forall fun _ h' => (h h').elim

variable [Nonempty X] {P : Program} {v : P.Op → ℕ}

/-- Replay any finite Euclidean execution at rest inside the prescribed
ball. This preserves all known writes, the full order of writes landing
on each register, the read values and the final register contents. -/
theorem FlatAt.replay_rest (hp : FlatAt d p) (hd : m ≤ d) (hρ : 0 < ρ)
    (E : Execution P (World.rest V)) :
    ∃ F : Execution P (World.rest X), (∀ i, F.line i ∈ ball p ρ) ∧ (∀ r, F.regLine r ∈ ball p ρ) ∧
      (∀ r w i, E.Known r w i ↔ F.Known r w i) ∧
      (∀ r u w, P.IsWrite u r → P.IsWrite w r → (E.land r u ≤ E.land r w ↔ F.land r u ≤ F.land r w)) ∧
      (∀ v, E.Produces v ↔ F.Produces v) ∧ ∀ r v, E.Final r v ↔ F.Final r v := by
  change Execution P (Delays.metric V).world at E
  let a : P.Thread → V := E.line
  let b : P.Reg → V := E.regLine
  let D (r : P.Reg) (i : P.Op) := dist (a (P.thread i)) (b r)
  have room : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r i j,
      (E.landing r i < E.landing r j → E.landing r i + 2*δ < E.landing r j) ∧
      (E.issue i < E.landing r j + D r i → E.issue i + 2*δ < E.landing r j + D r i) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      (eventually_gap _ _).and (eventually_gap _ _)
  obtain ⟨δ, hgap, hδ⟩ := (room.and self_mem_nhdsWithin).exists
  change 0 < δ at hδ
  let S := range a ∪ range b
  have ha (i) : a i ∈ S := .inl (mem_range_self i)
  have hb (r) : b r ∈ S := .inr (mem_range_self r)
  obtain ⟨s, hs, f, hball, hdist⟩ := hp.exists_contraction hd hρ hδ S ((finite_range a).union (finite_range b))
  let T (i : P.Op) := s * E.issue i
  let L (r : P.Reg) (i : P.Op) := T i + dist (f (a (P.thread i))) (f (b r))
  have bounds (r i) : s * (E.landing r i - δ) ≤ L r i ∧ L r i ≤ s * E.landing r i := by
    change s * (E.issue i + D r i - δ) ≤ _ ∧ _ ≤ s * (E.issue i + D r i)
    rw [add_sub_assoc, mul_add, mul_add s (E.issue i) (D r i)]
    exact ⟨add_le_add_right (hdist _ (ha _) _ (hb _)).1 _, add_le_add_right (hdist _ (ha _) _ (hb _)).2 _⟩
  have lt (r i j) (h : E.landing r i < E.landing r j) : L r i < L r j := by
    refine (bounds r i).2.trans_lt ((mul_lt_mul_of_pos_left ?_ hs).trans_le (bounds r j).1)
    linarith only [(hgap r i j).1 h, hδ]
  let F := Execution.ofTimes (P := P) (Delays.metric X) (f ∘ a) (f ∘ b) T
    (fun i j hij => mul_lt_mul_of_pos_left (E.time_lt i j hij) hs) (by
      intro r i j hi hj hne
      rcases lt_or_gt_of_ne (E.landing_ne hi hj hne) with h | h
      exacts [(lt r i j h).ne, (lt r j i h).ne'])
  have order (r i j) (hi : P.IsWrite i r) (hj : P.IsWrite j r) :
      E.land r i ≤ E.land r j ↔ F.land r i ≤ F.land r j := by
    rw [E.land_le, F.land_le]
    change _ ↔ L r i ≤ L r j
    by_cases he : i = j
    · simp [he]
    rcases lt_or_gt_of_ne (E.landing_ne hi hj he) with h | h
    exacts [iff_of_true h.le (lt r i j h).le, iff_of_false h.not_ge (lt r j i h).not_ge]
  have known (r w i) : E.Known r w i ↔ F.Known r w i := by
    rw [E.known_iff, F.known_iff]
    change E.landing r w + dist (b r) (a (P.thread i)) ≤ E.issue i ↔
      L r w + dist (f (b r)) (f (a (P.thread i))) ≤ s * E.issue i
    rw [dist_comm (b r), dist_comm (f (b r))]
    have h := hdist _ (ha (P.thread i)) _ (hb r)
    constructor
    · intro hk
      refine (add_le_add (bounds r w).2 h.2).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hk hs.le
    · contrapose!
      intro hk
      refine lt_of_lt_of_le ?_ (add_le_add (bounds r w).1 h.1)
      rw [← mul_add]
      apply mul_lt_mul_of_pos_left _ hs
      change E.issue i < E.landing r w - δ + (D r i - δ)
      linarith only [(hgap r i w).2 hk]
  exact ⟨F, fun i => hball _ (ha i), fun r => hball _ (hb r), known, order,
    E.observations_of_known_order F known order⟩

/-- All the sites of an outcome possible in Euclidean space can be put in
any ball about a point with a Euclidean tangent of at least that dimension. -/
theorem Possible.rest_near (hp : FlatAt d p) (hd : m ≤ d) (hρ : 0 < ρ)
    (h : Possible (World.rest V) P v) :
    ∃ F : Execution P (World.rest X), F.Produces v ∧
      (∀ i, F.line i ∈ ball p ρ) ∧ ∀ r, F.regLine r ∈ ball p ρ := by
  obtain ⟨E, hv⟩ := h
  obtain ⟨F, h₁, h₂, _, _, h₃, _⟩ := hp.replay_rest hd hρ E
  exact ⟨F, (h₃ v).mp hv, h₁, h₂⟩

end PhysicalMemory
