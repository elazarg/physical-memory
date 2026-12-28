module

public import PhysicalMemory.CATMidpoint
public import PhysicalMemory.CATHeat

/-!
# Straightening a continuous family of polygons

Replace every interior vertex by the midpoint of its two neighbors,
simultaneously. Short edges remain short. For nearby polygons with
common endpoints, corresponding distances are bounded above at the
next step by the averages of the neighboring distances. They therefore
tend to zero. Connectedness extends this agreement to the whole family.
-/

@[expose] public section

namespace PhysicalMemory.CATOn

open Filter Topology Metric Set

variable {X : Type} [MetricSpace X] {p q : X} {N : ℕ} {ε : ℝ}

/-- One simultaneous step, leaving the two ends alone. -/
private noncomputable def step (hs : ShortestPaths X) (N : ℕ) (a : ℕ → X) : ℕ → X
  | 0 => a 0
  | i + 1 => if i + 2 ≤ N then
      (hs.exists_divides (a i) (a (i+2)) (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)).choose
    else a (i+1)

variable (hs : ShortestPaths X)

private theorem last (a : ℕ → X) : step hs N a N = a N := by
  cases N <;> simp [step]

private theorem divides (a : ℕ → X) (i : ℕ) (hi : i+2 ≤ N) :
    Divides (a i) (a (i+2)) (1/2) (step hs N a (i+1)) := by
  rw [step, ite_eq_left hi]
  exact (hs.exists_divides (a i) (a (i+2)) (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)).choose_spec

private def Short (N : ℕ) (ε : ℝ) (a : ℕ → X) : Prop :=
  ∀ i < N, dist (a i) (a (i+1)) ≤ ε

private theorem Short.bound {a : ℕ → X} (ha : Short N ε a) (i : ℕ) (hi : i ≤ N) :
    dist (a 0) (a i) ≤ i*ε := by
  induction i with
  | zero => simp
  | succ i ih =>
    refine (dist_triangle _ (a i) _).trans ?_
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (ih (by omega)) (ha i hi)

private theorem Short.two {a : ℕ → X} (ha : Short N ε a) (i : ℕ) (hi : i+2 ≤ N) :
    dist (a i) (a (i+2)) ≤ 2*ε :=
  (dist_triangle _ (a (i+1)) _).trans (by linarith [ha i (by omega), ha (i+1) hi])

variable (hε : 0 < ε)
  (hc : ∀ x ∈ closedBall p (N*ε), CATOn (ball x (5*ε)))

include hε hc in
private theorem at_vertex {a : ℕ → X} (ha : Short N ε a) (hp : a 0 = p) (i : ℕ)
    (hi : i ≤ N) : CATOn (ball (a i) (5*ε)) := by
  apply hc
  rw [mem_closedBall', ← hp]
  exact (ha.bound i hi).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hε.le)

include hs hε hc in
private theorem compare {a b : ℕ → X} (ha : Short N ε a) (hp : a 0 = p) (i : ℕ)
    (hi : i+2 ≤ N) (hl : dist (a i) (b i) ≤ ε)
    (hr : dist (a (i+2)) (b (i+2)) ≤ ε) :
    dist (step hs N a (i+1)) (step hs N b (i+1)) ≤
      (dist (a i) (b i) + dist (a (i+2)) (b (i+2)))/2 := by
  have h₀ := at_vertex hε hc ha hp i (by omega)
  have h₂ := ha.two i hi
  apply h₀.mid_dist hs (mem_ball_self (by positivity)) _ _ _ (divides hs a i hi) (divides hs b i hi)
  all_goals rw [mem_ball']
  all_goals linarith [dist_triangle (a i) (a (i+2)) (b (i+2))]

include hs hε hc in
private theorem step_short {a : ℕ → X} (ha : Short N ε a) (hp : a 0 = p) :
    Short N ε (step hs N a) := by
  intro i hi
  cases i with
  | zero =>
    by_cases h : 2 ≤ N
    · change dist (a 0) (step hs N a (0+1)) ≤ ε
      rw [(divides hs a 0 h).1]
      linarith [ha.two 0 h]
    · have hn : N = 1 := by omega
      subst N
      rw [last]
      exact ha 0 hi
  | succ i =>
    by_cases h : i+3 ≤ N
    · have h₀ := at_vertex hε hc ha hp i (by omega)
      have h₂ := ha.two i hi
      have h₃ := ha (i+2) h
      have h₁ := ha i (by omega)
      apply le_trans (h₀.mid_dist hs (mem_ball_self (by positivity)) _ _ _
        (divides hs a i hi) (divides hs a (i+1) h)) (by linarith)
      all_goals rw [mem_ball']
      all_goals linarith [dist_triangle (a i) (a (i+2)) (a (i+3))]
    · have hn : N = i+2 := by omega
      subst N
      rw [last, (divides hs a i hi).2]
      linarith [ha.two i hi]

include hs hε hc in
private theorem step_fixed {a : ℕ → X} (ha : Short N ε a) (hp : a 0 = p)
    (hfix : ∀ i : ℕ, i+2 ≤ N → Divides (a i) (a (i+2)) (1/2) (a (i+1))) :
    step hs N a = a := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    by_cases hi : i+2 ≤ N
    · exact (at_vertex hε hc ha hp i (by omega)).mid_unique hs
        (mem_ball_self (by positivity)) (mem_ball'.mpr (by linarith [ha.two i hi]))
        (divides hs a i hi) (hfix i hi)
    · simp [step, hi]

/-- If successive polygons agree asymptotically for nearby parameters,
convergence to any fixed target propagates through the whole interval. -/
private theorem propagate (R : unitInterval → ℕ → X) (x : X)
    (h : ∀ s, ∀ᶠ t in 𝓝 s, Tendsto (fun n => dist (R s n) (R t n)) atTop (𝓝 0))
    (h₀ : Tendsto (R 0) atTop (𝓝 x)) : Tendsto (R 1) atTop (𝓝 x) := by
  let U : Set unitInterval := {s | Tendsto (R s) atTop (𝓝 x)}
  have locally (s : unitInterval) : ∀ᶠ t in 𝓝 s, (s ∈ U ↔ t ∈ U) := by
    filter_upwards [h s] with t hst
    constructor
    · exact fun hs => tendsto_of_tendsto_of_dist hs hst
    · exact fun ht => tendsto_of_tendsto_of_dist ht (by simpa only [dist_comm] using hst)
  have open₁ : IsOpen U := isOpen_iff_mem_nhds.mpr fun s hs =>
    (locally s).mono fun _ hst => hst.mp hs
  have open₂ : IsOpen Uᶜ := isOpen_iff_mem_nhds.mpr fun s hs =>
    (locally s).mono fun _ hst => mt hst.mpr hs
  have eq : U = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp open₂, open₁⟩ ⟨0,h₀⟩
  exact show (1 : unitInterval) ∈ U by rw [eq]; trivial

/-- Polygonal straightening with fixed endpoints. A continuous family
of short-edged polygons cannot join two different polygons that already
have every interior vertex at the midpoint of its neighbors. -/
theorem straighten (hs : ShortestPaths X) (hε : 0 < ε)
    (hc : ∀ x ∈ closedBall p (N*ε), CATOn (ball x (5*ε)))
    (P : unitInterval → ℕ → X) (hp : ∀ t, P t 0 = p) (hq : ∀ t, P t N = q)
    (hcont : ∀ i ≤ N, Continuous (fun t => P t i))
    (he : ∀ t, ∀ i < N, dist (P t i) (P t (i+1)) ≤ ε)
    (hfix : ∀ t, t = 0 ∨ t = 1 → ∀ i : ℕ, i+2 ≤ N →
      Divides (P t i) (P t (i+2)) (1/2) (P t (i+1))) :
    ∀ i ≤ N, P 0 i = P 1 i := by
  let R (t : unitInterval) (n : ℕ) := (step hs N)^[n] (P t)
  have next (t n) : R t (n+1) = step hs N (R t n) := Function.iterate_succ_apply' _ _ _
  have left (t n) : R t n 0 = p := by
    induction n with
    | zero => exact hp t
    | succ n ih => rw [next]; exact ih
  have right (t n) : R t n N = q := by
    induction n with
    | zero => exact hq t
    | succ n ih => rw [next, last, ih]
  have short (t n) : Short N ε (R t n) := by
    induction n with
    | zero => exact he t
    | succ n ih =>
      rw [next]
      exact step_short hs hε hc ih (left t n)
  have fixed (t) (ht : t = 0 ∨ t = 1) (n) : R t n = P t :=
    Function.iterate_fixed (step_fixed hs hε hc (he t) (hp t) (hfix t ht)) n
  have near (s : unitInterval) : ∀ᶠ t in 𝓝 s, ∀ i ≤ N, dist (P s i) (P t i) ≤ ε := by
    refine (eventually_all_finite (Set.finite_Iic N)).mpr fun i hi => ?_
    have h := (hcont i hi).tendsto s
    exact ((tendsto_const_nhds.dist h).eventually_lt_const
      (show dist (P s i) (P s i) < ε by simpa using hε)).mono fun _ h => h.le
  intro i hi
  have decay (s : unitInterval) :
      ∀ᶠ t in 𝓝 s, Tendsto (fun n => dist (R s n i) (R t n i)) atTop (𝓝 0) := by
    filter_upwards [near s] with t ht
    let d (n j : ℕ) := dist (R s n j) (R t n j)
    have mid (n j) (hj : j+2 ≤ N) (h₁ : d n j ≤ ε) (h₂ : d n (j+2) ≤ ε) :
        d (n+1) (j+1) ≤ (d n j + d n (j+2))/2 := by
      unfold d
      rw [next, next]
      exact compare hs hε hc (short s n) (left s n) j hj h₁ h₂
    have d₀ (n : ℕ) : d n 0 = 0 := by simp [d, left]
    have dN (n : ℕ) : d n N = 0 := by simp [d, right]
    have bound (n j : ℕ) (hj : j ≤ N) : d n j ≤ ε := by
      induction n generalizing j with
      | zero => exact ht j hj
      | succ n ih =>
        rcases hj.eq_or_lt with rfl | hj
        · rw [dN]; exact hε.le
        cases j with
        | zero => rw [d₀]; exact hε.le
        | succ j =>
          have h₁ := ih j (by omega)
          have h₂ := ih (j+2) hj
          exact (mid n j hj h₁ h₂).trans (by linarith)
    exact heat_decay d (fun _ _ _ => dist_nonneg) d₀ dN
      (fun n j hj => mid n j hj (bound _ _ (by omega)) (bound _ _ hj)) i hi
  have hall := propagate (fun t n => R t n i) (P 0 i) decay (by
    simp only [fixed 0 (.inl rfl)]
    exact tendsto_const_nhds)
  simp only [fixed 1 (.inr rfl)] at hall
  exact tendsto_nhds_unique hall tendsto_const_nhds

end PhysicalMemory.CATOn
