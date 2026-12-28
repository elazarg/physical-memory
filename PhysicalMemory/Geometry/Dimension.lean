module

public import PhysicalMemory.Geometry.Local
public import PhysicalMemory.Geometry.Criterion
public import PhysicalMemory.Topology.Odd
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The finite orders bound the dimension

Proposition 3.1 of the geometry paper: if all orders over `X` occur over `Y`, then `dim X ≤ dim Y`.

The sphere in `ℝ^d` is covered by small cubes in `m = 2^d` colors, where cubes of the same color do not overlap. The
order `σ` has one event for each cube and color `k`, at the center of the cube and the time `δ k`. Cubes with a common
point are ordered by their colors, and cubes at opposite points are not comparable. In a placement of `σ` over `Y` we
join the events of the cubes at `u` by shortest paths, so that `u` is mapped to an event `G u` between two of them. If
the dimension of `Y` were smaller, `G u` and `G (-u)` would have the same place for some `u`. Then one of them would
be before the other, and two events of `σ` at opposite points would be comparable. -/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

/-- Close to `p`, on a small scale `ε`, finite sets of points of `ℝ^d` can be drawn in `X` with almost the right
distances. The exponential map does this for a Riemannian manifold of dimension `d`. -/
def FlatAt (d : ℕ) {X : Type} [MetricSpace X] (p : X) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin d)), S.Finite → ∀ δ > 0, ∀ ρ > 0, ∃ ε, 0 < ε ∧ ε < ρ ∧
    ∃ g : EuclideanSpace ℝ (Fin d) → X, (∀ u ∈ S, dist p (g u) < ρ) ∧
      ∀ u ∈ S, ∀ v ∈ S, |dist (g u) (g v) - ε * dist u v| ≤ δ * ε

/-- Any two points close to `q` are joined by only one shortest path: a point between them is determined by its
distance from one of them. Close to `q` this is true in every Riemannian manifold. -/
def LocallyUniquePaths (Y : Type) [MetricSpace Y] : Prop :=
  ∀ q : Y, ∃ r > 0, ∀ x ∈ ball q r, ∀ y ∈ ball q r, ∀ z z', dist x z + dist z y = dist x y →
    dist x z' + dist z' y = dist x y → dist x z = dist x z' → z = z'

/-- The order of finitely many events over `ℝ^d` is local over `X`. -/
theorem FlatAt.localOver {d : ℕ} {X : Type} [MetricSpace X] {p : X} (hp : FlatAt d p) {σ : Type} [Finite σ]
    {z : σ → ℝ × EuclideanSpace ℝ (Fin d)} (hz : Function.Injective z) :
    LocalOver X fun a b => Before (z a) (z b) := by
  obtain ⟨η, -, h1, h2⟩ := exists_slow z
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ i j, Before (z i) (z j) →
      dist (z i).2 (z j).2 + δ < η * (z j).1 - η * (z i).1) ∧
        ∀ i j, z i ≠ z j → ¬ Before (z i) (z j) → ¬ Before (z j) (z i) →
          |η * (z j).1 - η * (z i).1| + δ < dist (z i).2 (z j).2 := by
    have h5 : ∀ {a b : ℝ}, a < b → ∀ᶠ δ in 𝓝[>] (0 : ℝ), a + δ < b := fun {a b} h =>
      nhdsWithin_le_nhds (((by fun_prop : Continuous fun δ : ℝ => a + δ).tendsto 0).eventually_lt_const
        (by simpa using h))
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    · by_cases h : Before (z i) (z j)
      · exact (h5 (h1 i j h)).mono fun _ h _ => h
      · exact .of_forall fun _ h' => absurd h' h
    · by_cases h : z i ≠ z j ∧ ¬ Before (z i) (z j) ∧ ¬ Before (z j) (z i)
      · exact (h5 (h2 i j h.1 h.2.1 h.2.2)).mono fun _ h _ _ _ => h
      · exact .of_forall fun _ ha hb hc => absurd ⟨ha, hb, hc⟩ h
  obtain ⟨δ, ⟨h3, h4⟩, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  replace hδ : 0 < δ := hδ
  obtain ⟨C, hC⟩ := (finite_range fun i => |η * (z i).1|).bddAbove
  have hC : ∀ i, |η * (z i).1| ≤ C := fun i => hC (mem_range_self i)
  refine ⟨p, fun ρ hρ => ?_⟩
  have hC1 : (0 : ℝ) < |C| + 1 := by positivity
  obtain ⟨ε, hε, hερ, g, h5, h6⟩ := hp (range fun i => (z i).2) (finite_range _) δ hδ (ρ / (|C| + 1)) (by positivity)
  have h7 : ρ / (|C| + 1) ≤ ρ := div_le_self hρ.le (by linarith [abs_nonneg C])
  refine ⟨fun i => ε * (η * (z i).1), fun i => g (z i).2, fun i => ⟨?_, (h5 _ (mem_range_self i)).trans_le h7⟩,
    fun i j h => ?_, fun i j hij h h' => ?_⟩
  · rw [abs_mul, abs_of_pos hε]
    calc ε * |η * (z i).1| ≤ ε * (|C| + 1) := by
          gcongr; linarith [hC i, le_abs_self C]
      _ < ρ / (|C| + 1) * (|C| + 1) := by gcongr
      _ = ρ := div_mul_cancel₀ _ hC1.ne'
  · have h8 := (abs_le.1 (h6 _ (mem_range_self i) _ (mem_range_self j))).2
    have h9 := mul_lt_mul_of_pos_left (h3 i j h) hε
    linarith
  · have h8 := (abs_le.1 (h6 _ (mem_range_self i) _ (mem_range_self j))).1
    have h9 := mul_lt_mul_of_pos_left (h4 i j (hz.ne hij) h h') hε
    rw [← mul_sub, abs_mul, abs_of_pos hε]
    linarith

section Cone

variable {Y : Type} [MetricSpace Y]

/-- `z` divides a shortest path from `x` to `y` in the ratio `s` to `1 - s`. -/
def Divides (x y : Y) (s : ℝ) (z : Y) : Prop := dist x z = s * dist x y ∧ dist z y = (1 - s) * dist x y

theorem ShortestPaths.exists_divides (hY : ShortestPaths Y) (x y : Y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ z, Divides x y s z := by
  obtain ⟨γ, h0, h1, h⟩ := hY x y
  have hD : 0 ≤ dist x y := dist_nonneg
  have h2 : s * dist x y ∈ Icc 0 (dist x y) := ⟨mul_nonneg hs.1 hD, mul_le_of_le_one_left hD hs.2⟩
  refine ⟨γ (s * dist x y), ?_, ?_⟩
  · have := h 0 ⟨le_rfl, hD⟩ _ h2
    rwa [h0, sub_zero, abs_of_nonneg h2.1] at this
  · have := h _ h2 _ ⟨hD, le_rfl⟩
    rw [h1, abs_of_nonneg (sub_nonneg.2 h2.2)] at this
    rw [this]; ring

/-- The dividing point depends continuously on the ends and the ratio where it is unique. -/
theorem tendsto_divides [ProperSpace Y] {α : Type*} {l : Filter α} {x' y' z' : α → Y} {s' : α → ℝ} {x y z : Y} {s : ℝ}
    (hx : Tendsto x' l (𝓝 x)) (hy : Tendsto y' l (𝓝 y)) (hs : Tendsto s' l (𝓝 s))
    (hz' : ∀ a, Divides (x' a) (y' a) (s' a) (z' a)) (huniq : ∀ w, Divides x y s w → w = z) :
    Tendsto z' l (𝓝 z) := by
  -- The dividing points eventually lie in one compact ball.
  have hb : Tendsto (fun a => dist (x' a) x + s' a * dist (x' a) (y' a)) l
      (𝓝 (dist x x + s * dist x y)) :=
    (hx.dist tendsto_const_nhds).add (hs.mul (hx.dist hy))
  have hm : ∀ᶠ a in l, z' a ∈ closedBall x (dist x x + s * dist x y + 1) := by
    filter_upwards [hb.eventually_lt_const (lt_add_one _)] with a ha
    rw [mem_closedBall']
    apply (dist_triangle x (x' a) (z' a)).trans
    rw [dist_comm x (x' a), (hz' a).1]
    exact ha.le
  refine (isCompact_closedBall _ _).tendsto_nhds_of_unique_mapClusterPt hm fun w _ hw => huniq w ?_
  obtain ⟨U, hU, hw⟩ := mapClusterPt_iff_ultrafilter.1 hw
  have hx := hx.mono_left hU
  have hy := hy.mono_left hU
  have hs := hs.mono_left hU
  exact ⟨tendsto_nhds_unique (hx.dist hw) ((hs.mul (hx.dist hy)).congr fun a => ((hz' a).1).symm),
    tendsto_nhds_unique (hw.dist hy) (((tendsto_const_nhds.sub hs).mul (hx.dist hy)).congr fun a => ((hz' a).2).symm)⟩

/-- In every point `u` some of the events `l k u` are present, those with `0 < μ k u`, and they are ordered by `k`.
Moving to each of them in turn gives an event `G u` between two of them that depends continuously on `u`. -/
theorem exists_cone [CompactSpace Y] (hY : ShortestPaths Y) {q : Y} {r : ℝ}
    (hr : ∀ x ∈ ball q r, ∀ y ∈ ball q r, ∀ z z', dist x z + dist z y = dist x y →
      dist x z' + dist z' y = dist x y → dist x z = dist x z' → z = z')
    {S : Type*} [TopologicalSpace S] {m : ℕ} {ρ C : ℝ} (hρ : 0 < ρ) (hρr : (m + 1) * ρ ≤ r) {μ : ℕ → S → ℝ}
    {l : ℕ → S → ℝ × Y} (hμ : ∀ k, Continuous (μ k)) (h01 : ∀ k u, μ k u ∈ Icc (0 : ℝ) 1)
    (hl : ∀ k u, 0 < μ k u → ∀ᶠ v in 𝓝 u, l k v = l k u) (hq : ∀ k u, dist q (l k u).2 < ρ)
    (hC : ∀ k u, |(l k u).1| ≤ C)
    (hjk : ∀ j k u, j < k → 0 < μ j u → 0 < μ k u → Causal (l j u) (l k u)) (hone : ∀ u, ∃ k < m, μ k u = 1) :
    ∃ G : S → ℝ × Y, Continuous G ∧ (∀ u, dist q (G u).2 < r) ∧
      ∀ u, ∃ j k, 0 < μ j u ∧ 0 < μ k u ∧ Causal (l j u) (G u) ∧ Causal (G u) (l k u) := by
  have hball : ∀ K : ℕ, K ≤ m → K * ρ < r := fun K hK => by
    have : (K : ℝ) ≤ m := by exact_mod_cast hK
    nlinarith
  have key : ∀ K : ℕ, K ≤ m → ∃ G : S → ℝ × Y, Continuous G ∧ (∀ u, dist q (G u).2 ≤ K * ρ) ∧
      ∀ u, (∃ k < K, μ k u = 1) →
        ∃ j < K, ∃ k < K, 0 < μ j u ∧ 0 < μ k u ∧ Causal (l j u) (G u) ∧ Causal (G u) (l k u) := by
    intro K
    induction K with
    | zero =>
      exact fun _ => ⟨fun _ => (0, q), continuous_const, by simp, fun u ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)⟩
    | succ K ih =>
      intro hK
      obtain ⟨G, hG, h1, h2⟩ := ih (by omega)
      choose z hz using fun u => hY.exists_divides (G u).2 (l K u).2 (h01 K u)
      have hD : ∀ u, dist (G u).2 (l K u).2 ≤ K * ρ + ρ := fun u =>
        (dist_triangle_left _ _ q).trans (add_le_add (h1 u) (hq K u).le)
      have h0 : ∀ u, μ K u = 0 → z u = (G u).2 := fun u h => by
        have := (hz u).1; rw [h, zero_mul] at this; exact (dist_eq_zero.1 this).symm
      have hzc : Continuous z := continuous_iff_continuousAt.2 fun u => by
        rcases (h01 K u).1.eq_or_lt with h | h
        · rw [ContinuousAt, h0 u h.symm]
          have h3 : Tendsto (fun v => dist (G v).2 (z v)) (𝓝 u) (𝓝 0) := by
            refine squeeze_zero (fun _ => dist_nonneg) (g := fun v => μ K v * (K * ρ + ρ)) (fun v => ?_) ?_
            · rw [(hz v).1]; exact mul_le_mul_of_nonneg_left (hD v) (h01 K v).1
            · have := ((hμ K).tendsto u).mul_const (K * ρ + ρ)
              rwa [← h, zero_mul] at this
          exact (tendsto_iff_of_dist h3).1 ((continuous_snd.comp hG).tendsto u)
        · refine tendsto_divides ((continuous_snd.comp hG).tendsto u)
            (tendsto_const_nhds.congr' ((hl K u h).mono fun v hv => (congrArg Prod.snd hv).symm)) ((hμ K).tendsto u) hz
              fun w hw => ?_
          have h3 : ∀ {w}, Divides (G u).2 (l K u).2 (μ K u) w →
              dist (G u).2 w + dist w (l K u).2 = dist (G u).2 (l K u).2 := fun h => by rw [h.1, h.2]; ring
          refine hr _ ?_ _ ?_ _ _ (h3 hw) (h3 (hz u)) (hw.1.trans (hz u).1.symm)
          · rw [mem_ball']; exact (h1 u).trans_lt (hball K (by omega))
          · rw [mem_ball']
            have := hball 0 (by omega)
            exact (hq K u).trans_le (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have htc : Continuous fun u => (G u).1 + μ K u * ((l K u).1 - (G u).1) := by
        refine continuous_iff_continuousAt.2 fun u => ?_
        have h3 := (continuous_fst.comp hG).tendsto u
        rcases (h01 K u).1.eq_or_lt with h | h
        · refine h3.add (?_ : Tendsto _ _ (𝓝 (μ K u * ((l K u).1 - (G u).1))))
          rw [← h, zero_mul]
          refine squeeze_zero_norm (a := fun v => μ K v * (C + |(G v).1|)) (fun v => ?_) ?_
          · rw [norm_mul, Real.norm_of_nonneg (h01 K v).1, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_left (hC K v) _)) (h01 K v).1
          · have := ((hμ K).tendsto u).mul (h3.abs.const_add C)
            rwa [← h, zero_mul] at this
        · exact h3.add (((hμ K).tendsto u).mul
            ((tendsto_const_nhds.congr' ((hl K u h).mono fun v hv => (congrArg Prod.fst hv).symm)).sub h3))
      refine ⟨fun u => ((G u).1 + μ K u * ((l K u).1 - (G u).1), z u), htc.prodMk hzc, fun u => ?_, fun u hu => ?_⟩
      · push_cast
        have h3 := dist_triangle q (G u).2 (z u)
        have h4 := dist_triangle_right q (z u) (l K u).2
        rw [(hz u).1] at h3
        rw [(hz u).2] at h4
        have := h1 u
        have := (hq K u).le
        have := hD u
        change dist q (z u) ≤ _
        by_contra! h5
        nlinarith [(h01 K u).1, (h01 K u).2]
      · rcases (h01 K u).2.eq_or_lt with h | h
        · -- the path ends at the new event
          have h3 : z u = (l K u).2 := by
            have := (hz u).2; rw [h, sub_self, zero_mul] at this; exact dist_eq_zero.1 this
          have h4 : ((G u).1 + μ K u * ((l K u).1 - (G u).1), z u) = l K u := Prod.ext (by simp [h]) h3
          exact ⟨K, K.lt_succ_self, K, K.lt_succ_self, by simp [h], by simp [h], h4 ▸ .refl _, h4 ▸ .refl _⟩
        · obtain ⟨j, hj, k, hk, hj0, hk0, h3, h4⟩ := h2 u (by
            obtain ⟨k, hk, hk1⟩ := hu
            exact ⟨k, lt_of_le_of_ne (Nat.lt_succ_iff.1 hk) fun h' => h.ne (h' ▸ hk1), hk1⟩)
          rcases (h01 K u).1.eq_or_lt with h5 | h5
          · have h6 : ((G u).1 + μ K u * ((l K u).1 - (G u).1), z u) = G u := Prod.ext (by simp [← h5]) (h0 u h5.symm)
            exact ⟨j, by omega, k, by omega, hj0, hk0, by beta_reduce; rwa [h6], by beta_reduce; rwa [h6]⟩
          · have h6 : Causal (G u) (l K u) := h4.trans (hjk k K u hk hk0 h5)
            refine ⟨j, by omega, K, K.lt_succ_self, hj0, h5, h3.trans ?_, ?_⟩
            · change dist (G u).2 (z u) ≤ _
              rw [(hz u).1, add_sub_cancel_left]
              exact mul_le_mul_of_nonneg_left h6 h5.le
            · change dist (z u) (l K u).2 ≤ (l K u).1 - ((G u).1 + μ K u * ((l K u).1 - (G u).1))
              rw [(hz u).2]
              exact (mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 h.le)).trans_eq (by ring)
  obtain ⟨G, hG, h1, h2⟩ := key m le_rfl
  refine ⟨G, hG, fun u => (h1 u).trans_lt (hball m le_rfl), fun u => ?_⟩
  obtain ⟨j, -, k, -, h⟩ := h2 u (hone u)
  exact ⟨j, k, h⟩

end Cone

section Cover

/-- The integer nearest to `x` among those with the parity given by `c`. -/
noncomputable def nearest (c : Bool) (x : ℝ) : ℤ := 2 * round ((x - c.toNat) / 2) + c.toNat

/-- This is one if `x` is at most `1 / 2` from `nearest c x`, and zero if the distance is one. -/
noncomputable def tent (c : Bool) (x : ℝ) : ℝ := max 0 (min 1 (2 - 2 * |x - nearest c x|))

theorem abs_sub_nearest (c : Bool) (x : ℝ) :
    |x - nearest c x| = 2 * |(x - c.toNat) / 2 - round ((x - c.toNat) / 2)| := by
  rw [← abs_two (α := ℝ), ← abs_mul, nearest, abs_two]; push_cast; ring_nf

theorem abs_sub_nearest_le (c : Bool) (x : ℝ) : |x - nearest c x| ≤ 1 := by
  rw [abs_sub_nearest]; linarith [abs_sub_round ((x - c.toNat) / 2)]

theorem continuous_tent (c : Bool) : Continuous (tent c) := by
  have h : Continuous fun x : ℝ => |x - round x| := by
    simp only [← UnitAddCircle.norm_eq]
    exact continuous_norm.comp (AddCircle.continuous_mk' 1)
  have h : Continuous fun x : ℝ => |x - nearest c x| := by
    simp only [abs_sub_nearest]
    exact continuous_const.mul (h.comp (by fun_prop : Continuous fun x : ℝ => (x - c.toNat) / 2))
  unfold tent; fun_prop

theorem tent_mem (c : Bool) (x : ℝ) : tent c x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Where `tent c` is positive the nearest integer does not change. -/
theorem eventually_nearest {c : Bool} {x : ℝ} (h : 0 < tent c x) : ∀ᶠ y in 𝓝 x, nearest c y = nearest c x := by
  have h1 : 2 * |(x - c.toNat) / 2 - round ((x - c.toNat) / 2)| < 1 := by
    rw [← abs_sub_nearest]
    rcases lt_max_iff.1 h with h | h
    · exact absurd h (lt_irrefl _)
    · linarith [(lt_min_iff.1 h).2]
  have h2 : Continuous fun y : ℝ => 2 * |(y - c.toNat) / 2 - round ((x - c.toNat) / 2)| := by fun_prop
  filter_upwards [(h2.tendsto x).eventually_lt_const h1] with y hy
  have h3 := abs_sub_round ((y - c.toNat) / 2)
  have h4 : |((round ((y - c.toNat) / 2) - round ((x - c.toNat) / 2) : ℤ) : ℝ)| < 1 := by
    push_cast
    have h5 := abs_lt.1 (by linarith : |(y - c.toNat) / 2 - round ((x - c.toNat) / 2)| < 1 / 2)
    have h6 := abs_le.1 h3
    rw [abs_lt]; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  have h5 : |round ((y - c.toNat) / 2) - round ((x - c.toNat) / 2)| < 1 := by exact_mod_cast h4
  rw [nearest, nearest, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h5)]

theorem exists_tent (x : ℝ) : ∃ c, tent c x = 1 := by
  obtain ⟨a, c, hac⟩ : ∃ (a : ℤ) (c : Bool), round x = 2 * a + c.toNat := by
    rcases Int.even_or_odd' (round x) with ⟨a, h | h⟩
    exacts [⟨a, false, by simpa using h⟩, ⟨a, true, by simpa using h⟩]
  have hac' : (round x : ℝ) = 2 * a + c.toNat := by rw [hac]; push_cast; ring
  have h1 := abs_le.1 (abs_sub_round x)
  have h2 : round ((x - c.toNat) / 2) = a := by
    have h3 := abs_le.1 (abs_sub_round ((x - c.toNat) / 2))
    have h4 : |((round ((x - c.toNat) / 2) - a : ℤ) : ℝ)| < 1 := by
      push_cast; rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
    have h5 : |round ((x - c.toNat) / 2) - a| < 1 := by exact_mod_cast h4
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h5)
  refine ⟨c, ?_⟩
  have h3 : nearest c x = round x := by rw [nearest, h2, hac]
  rw [tent, h3, min_eq_left (by linarith [abs_sub_round x]), max_eq_right zero_le_one]

end Cover

/-- Proposition 3.1. -/
theorem dimension_le {d e : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y] [Nontrivial X] [CompactSpace Y] [Nonempty Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin e)) Y] {p : X} (hp : FlatAt d p) (hY : ShortestPaths Y)
    (hY' : LocallyUniquePaths Y) (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r],
      OccursOver X r → OccursOver Y r) : d ≤ e := by
  by_contra! hed
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  -- the colors, and the time between them
  let col := Fintype.equivFin (Fin (n + 1) → Bool)
  let m := Fintype.card (Fin (n + 1) → Bool)
  let δ : ℝ := 1 / (m + 1)
  have hδ : 0 < δ := by positivity
  have hδm : δ * m < 1 := by rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
  let s : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  have hs : ∀ x y i, |x i - y i| ≤ dist (s x) (s y) := fun x y i => by
    rw [dist_eq_norm, ← map_sub]; exact PiLp.norm_apply_le (s (x - y)) i
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ‖s‖ / δ)
  let N := N₀ + 2
  have hN2 : (2 : ℝ) ≤ N := by simp [N]
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN : ‖s‖ * (2 / N) < δ := by
    have h1 : 2 * ‖s‖ / δ < N := hN₀.trans (by simp [N])
    rw [div_lt_iff₀ hδ] at h1
    rw [mul_div_assoc', div_lt_iff₀ hN0]; linarith
  -- the order `σ`
  let Z := {z : Fin (n + 1) → ℤ // z ∈ Set.pi univ fun _ => Icc (-((N : ℤ) + 1)) (N + 1)}
  have : Finite Z := (Set.Finite.pi fun _ => finite_Icc _ _).to_subtype
  let pt (z : Fin (n + 1) → ℤ) : EuclideanSpace ℝ (Fin (n + 1)) := s fun i => z i / N
  let w (a : Fin m × Z) : ℝ × EuclideanSpace ℝ (Fin (n + 1)) := (δ * (a.1 : ℕ), pt a.2.1)
  have hw : Function.Injective w := fun a b h => by
    have h1 : ((a.1 : ℕ) : ℝ) = (b.1 : ℕ) := mul_left_cancel₀ hδ.ne' (congrArg Prod.fst h)
    have h2 : (fun i => (a.2.1 i : ℝ) / N) = fun i => (b.2.1 i : ℝ) / N :=
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.injective (congrArg Prod.snd h)
    refine Prod.ext (Fin.ext (by exact_mod_cast h1)) (Subtype.ext (funext fun i => ?_))
    have h3 := (div_left_inj₀ hN0.ne').1 (congrFun h2 i)
    exact_mod_cast h3
  have : IsStrictOrder (Fin m × Z) fun a b => Before (w a) (w b) :=
    { irrefl := fun a => Before.irrefl _, trans := fun _ _ _ => Before.trans }
  obtain ⟨q, hq⟩ := (hp.localOver hw).of_ordersSubset hXY
  -- a small ball in `Y`, and a placement of `σ` in it
  let c := chartAt (EuclideanSpace ℝ (Fin e)) q
  obtain ⟨r₁, hr₁, hc⟩ := isOpen_iff.1 c.open_source q (mem_chart_source _ q)
  obtain ⟨r₂, hr₂, hu⟩ := hY' q
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let ρ := r / (m + 1)
  have hρ : 0 < ρ := by positivity
  obtain ⟨t, x, h1, h2, h3⟩ := hq ρ hρ
  -- the points of norm one, scaled to the grid
  let S := ({0}ᶜ : Set (Fin (n + 1) → ℝ))
  let u (v : S) : Fin (n + 1) → ℝ := (N * ‖v.1‖⁻¹) • v.1
  have hu0 : ∀ v : S, ‖u v‖ = N := fun v => by
    rw [norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg hN0.le, mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2), mul_one]
  have huc : Continuous u :=
    (continuous_const.mul (continuous_subtypeVal.norm.inv₀ fun v => norm_ne_zero_iff.2 v.2)).smul continuous_subtypeVal
  let z (k : Fin m) (v : S) : Z := ⟨fun i => nearest (col.symm k i) (u v i), fun i _ => by
    have h4 := abs_le.1 (abs_sub_nearest_le (col.symm k i) (u v i))
    have h5 := abs_le.1 ((norm_le_pi_norm (u v) i).trans_eq (hu0 v))
    constructor
    · have : (-((N : ℝ) + 1)) ≤ nearest (col.symm k i) (u v i) := by linarith [h4.1, h4.2, h5.1, h5.2]
      exact_mod_cast this
    · have : (nearest (col.symm k i) (u v i) : ℝ) ≤ N + 1 := by linarith [h4.1, h4.2, h5.1, h5.2]
      exact_mod_cast this⟩
  have hz : ∀ k v i, |u v i - (z k v).1 i| ≤ 1 := fun k v i => abs_sub_nearest_le _ _
  let μ (k : ℕ) (v : S) : ℝ := if h : k < m then ∏ i, tent (col.symm ⟨k, h⟩ i) (u v i) else 0
  let l (k : ℕ) (v : S) : ℝ × Y := if h : k < m then (t (⟨k, h⟩, z ⟨k, h⟩ v), x (⟨k, h⟩, z ⟨k, h⟩ v)) else (0, q)
  have hμl : ∀ {k v}, 0 < μ k v → k < m := fun {k v} h => by
    by_contra hk; simp only [μ, hk, dite_false, lt_irrefl] at h
  have hlk : ∀ (k : Fin m) v, l k v = (t (k, z k v), x (k, z k v)) := fun k v => by simp only [l, k.2, dite_true]
  have hbefore : ∀ {a b}, Before (w a) (w b) → Before (t a, x a) (t b, x b) := fun {a b} h => h2 a b h
  have hspace : ∀ {a b}, Spacelike (w a) (w b) → Spacelike (t a, x a) (t b, x b) := fun {a b} h =>
    h3 a b (fun h' => by simp [h', Spacelike] at h) (fun h' => h.not_causal h'.causal) fun h' =>
      h.symm.not_causal h'.causal
  obtain ⟨G, hG, hGq, hGl⟩ := exists_cone (S := S) (m := m) (ρ := ρ) (C := ρ) (μ := μ) (l := l) hY
    (fun a ha b hb => hu a (ball_subset_ball (min_le_right _ _) ha) b (ball_subset_ball (min_le_right _ _) hb)) hρ
    (mul_div_cancel₀ _ (by positivity)).le
    (fun k => by
      by_cases hk : k < m
      · simp only [μ, hk, dite_true]
        exact continuous_finsetProd _ fun i _ => (continuous_tent _).comp ((continuous_apply i).comp huc)
      · simp only [μ, hk, dite_false]; exact continuous_const)
    (fun k v => by
      by_cases hk : k < m
      · simp only [μ, hk, dite_true]
        exact ⟨Finset.prod_nonneg fun i _ => (tent_mem _ _).1,
          Finset.prod_le_one₀ (fun i _ => (tent_mem _ _).1) fun i _ => (tent_mem _ _).2⟩
      · simp [μ, hk])
    (fun k v h => by
      have hk := hμl h
      simp only [μ, hk, dite_true] at h
      have h4 : ∀ i, 0 < tent (col.symm ⟨k, hk⟩ i) (u v i) := fun i =>
        lt_of_le_of_ne (tent_mem _ _).1 fun h' => h.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h'.symm)
      have h5 := eventually_all.2 fun i =>
        (((continuous_apply i).comp huc).tendsto v).eventually (eventually_nearest (h4 i))
      filter_upwards [h5] with v' h5
      have h6 : z ⟨k, hk⟩ v' = z ⟨k, hk⟩ v := Subtype.ext (funext h5)
      simp only [l, hk, dite_true, h6])
    (fun k v => by
      by_cases hk : k < m
      · simp only [l, hk, dite_true]; exact (h1 _).2
      · simpa [l, hk] using hρ)
    (fun k v => by
      by_cases hk : k < m
      · simp only [l, hk, dite_true]; exact (h1 _).1.le
      · simpa [l, hk] using hρ.le)
    (fun j k v hjk hj hk => by
      have hj := hμl hj
      have hk := hμl hk
      simp only [l, hj, hk, dite_true]
      refine (hbefore ?_).causal
      change dist (s _) (s _) < δ * k - δ * j
      have h4 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      calc dist (s _) (s _) ≤ ‖s‖ * (2 / N) := by
            rw [dist_eq_norm, ← map_sub]
            refine (s.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
            have h5 := abs_le.1 (hz ⟨j, hj⟩ v i)
            have h6 := abs_le.1 (hz ⟨k, hk⟩ v i)
            rw [Pi.sub_apply, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hN0]
            gcongr
            rw [abs_le]; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
        _ < δ := hsN
        _ ≤ δ * k - δ * j := by nlinarith)
    fun v => by
      choose b hb using fun i => exists_tent (u v i)
      refine ⟨col b, (col b).2, ?_⟩
      simp only [μ, Fin.eta, Equiv.symm_apply_apply, hb, Finset.prod_const_one]
      exact dite_eq_left (col b).2
  -- the events of `σ` at opposite points
  have hneg : ∀ v : S, -v.1 ∈ S := fun v => neg_ne_zero.2 v.2
  have hopp : ∀ v : S, (G v).2 = (G ⟨-v.1, hneg v⟩).2 → ¬ (G v).1 ≤ (G ⟨-v.1, hneg v⟩).1 := by
    intro v h4 h5
    obtain ⟨j, -, hj, -, h6, -⟩ := hGl v
    obtain ⟨-, k, -, hk, -, h7⟩ := hGl ⟨-v.1, hneg v⟩
    have h8 : Causal (G v) (G ⟨-v.1, hneg v⟩) := by
      rw [Causal, h4, dist_self]; exact sub_nonneg.2 h5
    have h9 := (h6.trans h8).trans h7
    rw [hlk ⟨j, hμl hj⟩, hlk ⟨k, hμl hk⟩] at h9
    refine (hspace ?_).not_causal h9
    obtain ⟨i, hi⟩ := Odd.exists_largest n.succ_pos (u v)
    rw [hu0] at hi
    have h10 := abs_le.1 (hz ⟨j, hμl hj⟩ v i)
    have h11 := abs_le.1 (hz ⟨k, hμl hk⟩ ⟨-v.1, hneg v⟩ i)
    have h12 : u ⟨-v.1, hneg v⟩ i = -u v i := by simp [u]
    rw [h12] at h11
    have h13 : 1 ≤ dist (w (⟨j, hμl hj⟩, z ⟨j, hμl hj⟩ v)).2 (w (⟨k, hμl hk⟩, z ⟨k, hμl hk⟩ ⟨-v.1, hneg v⟩)).2 := by
      refine le_trans ?_ (hs _ _ i)
      rw [← sub_div, abs_div, abs_of_pos hN0, one_le_div hN0]
      rcases abs_eq hN0.le |>.1 hi with h | h
      · rw [h] at h10 h11; refine le_trans ?_ (le_abs_self _); linarith [h10.1, h10.2, h11.1, h11.2]
      · rw [h] at h10 h11; refine le_trans ?_ (neg_abs_le _ |> neg_le.1); linarith [h10.1, h10.2, h11.1, h11.2]
    refine lt_of_lt_of_le ?_ h13
    change |δ * (k : ℝ) - δ * (j : ℝ)| < 1
    have h14 : (j : ℝ) ≤ m := by exact_mod_cast (hμl hj).le
    have h15 : (k : ℝ) ≤ m := by exact_mod_cast (hμl hk).le
    have h16 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h17 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [abs_lt]; constructor <;> nlinarith
  -- the places of the events in the chart, with zeros for the missing coordinates
  let f (y : Y) : Fin n → ℝ := fun i => if h : (i : ℕ) < e then c y ⟨i, h⟩ else 0
  have hsrc : ∀ v, (G v).2 ∈ c.source := fun v => hc (by
    rw [mem_ball']; exact (hGq v).trans_le (min_le_left _ _))
  have hfc : Continuous fun v => f (G v).2 := continuous_pi fun i => by
    by_cases h : (i : ℕ) < e
    · simp only [f, h, dite_true]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i, h⟩ : Fin e)).continuous.comp
        (c.continuousOn.comp_continuous (continuous_snd.comp hG) hsrc)
    · simp only [f, h, dite_false]; exact continuous_const
  have hfi : ∀ v v', f (G v).2 = f (G v').2 → (G v).2 = (G v').2 := fun v v' h => c.injOn (hsrc v) (hsrc v') (by
    ext i
    have h4 := congrFun h ⟨i, by omega⟩
    simpa only [f, i.2, dite_true] using h4)
  let F (v : Fin (n + 1) → ℝ) : Fin n → ℝ := if h : v ∈ S then f (G ⟨v, h⟩).2 - f (G ⟨-v, hneg ⟨v, h⟩⟩).2 else 0
  obtain ⟨v, hv, h⟩ := exists_zero_of_odd (F := F) (by
    rw [continuousOn_iff_continuous_domRestrict]
    have h4 : (({0}ᶜ : Set (Fin (n + 1) → ℝ)).domRestrict F) = fun v => f (G v).2 - f (G ⟨-v.1, hneg v⟩).2 := by
      ext1 v; exact dite_eq_left v.2
    rw [h4]
    exact hfc.sub (hfc.comp (continuous_subtypeVal.neg.subtype_mk _))) fun v hv => by
      have h4 : -v ∈ S := neg_ne_zero.2 hv
      simp only [F, dite_eq_left h4, dite_eq_left (show v ∈ S from hv), neg_neg, neg_sub]
  simp only [F, dite_eq_left (show v ∈ S from hv)] at h
  have h4 := hfi _ _ (sub_eq_zero.1 h)
  rcases le_total (G ⟨v, hv⟩).1 (G ⟨-v, hneg ⟨v, hv⟩⟩).1 with h5 | h5
  · exact hopp ⟨v, hv⟩ h4 h5
  · have h6 := hopp ⟨-v, hneg ⟨v, hv⟩⟩
    simp only [neg_neg] at h6
    exact h6 h4.symm h5

end PhysicalMemory
