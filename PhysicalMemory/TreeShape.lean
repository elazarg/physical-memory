module

public import PhysicalMemory.Free
public import PhysicalMemory.Nineteen
public import PhysicalMemory.Seventeen
public import PhysicalMemory.TwentyNineWitness

/-!
# Shape tests on metric trees

The four-point condition alone implies the squared quadrilateral
inequality. It excludes both the seventeen- and nineteen-operation
outcomes. A genuine branch point with shortest paths along its arms
allows the twenty-nine-operation outcome at arbitrarily small scale.
-/

@[expose] public section

namespace PhysicalMemory

variable {X : Type} [MetricSpace X]

private theorem square_bound {s t : ℝ} (h : |s| ≤ t) : s^2 ≤ t^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Bound one diagonal by subtracting the other from a longer pairing.
After squaring, only reverse triangle inequalities remain. -/
theorem quadrilateral_of_no_gap (h : ¬ FourPointGap X 0) : Quadrilateral X := by
  intro a b c e
  have pair : dist b e ≤ dist a e + dist b c - dist a c ∨
      dist b e ≤ dist a b + dist c e - dist a c := by
    by_contra! bad
    apply h
    refine ⟨a, c, b, e, ?_, ?_⟩ <;> linarith [dist_comm c b]
  rcases pair with h₁ | h₂
  · have left : |dist a c - dist a e| ≤ dist c e := by
      rw [dist_comm a c, dist_comm a e]
      exact abs_dist_sub_le c e a
    have right := abs_dist_sub_le a b c
    have prod : (dist a c - dist a e) * (dist a c - dist b c) ≤ dist c e * dist a b := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul left right (abs_nonneg _) dist_nonneg
    linarith only [prod, pow_le_pow_left₀ dist_nonneg h₁ 2]
  · have left : |dist a c - dist a b| ≤ dist b c := by
      rw [dist_comm a c, dist_comm a b, dist_comm b c]
      exact abs_dist_sub_le c b a
    have right : |dist a c - dist c e| ≤ dist a e := by
      rw [dist_comm c e]
      exact abs_dist_sub_le a e c
    linarith only [square_bound left, square_bound right, pow_le_pow_left₀ dist_nonneg h₂ 2]

theorem Seventeen.impossible_tree [Nonempty X] (h : ¬ FourPointGap X 0) :
    ¬ Possible (World.rest X) Seventeen.program Seventeen.values :=
  Seventeen.impossible (quadrilateral_of_no_gap h)

theorem Nineteen.impossible_tree [Nonempty X] (h : ¬ FourPointGap X 0) :
    ¬ Possible (World.rest X) Nineteen.program Nineteen.values :=
  Nineteen.impossible (quadrilateral_of_no_gap h)

/-- Truncate each arm of a tripod to any prescribed shorter length.
Shortest paths need not be unique, since the original three equalities
force the distances between all the chosen intermediate points. -/
theorem ShortestPaths.tripod (paths : ShortestPaths X) {p a b c : X}
    (hab : dist a b = dist p a + dist p b) (hbc : dist b c = dist p b + dist p c)
    (hca : dist c a = dist p c + dist p a) {u v w : ℝ}
    (hu : u ∈ Set.Icc 0 (dist p a)) (hv : v ∈ Set.Icc 0 (dist p b))
    (hw : w ∈ Set.Icc 0 (dist p c)) :
    ∃ A B C : X, dist A p = u ∧ dist B p = v ∧ dist C p = w ∧
      dist A B = u+v ∧ dist B C = v+w ∧ dist C A = w+u := by
  have point (z : X) (r : ℝ) (h : r ∈ Set.Icc 0 (dist p z)) :
      ∃ Z : X, dist Z p = r ∧ dist z Z = dist p z - r := by
    obtain ⟨γ, h₀, h₁, hγ⟩ := paths p z
    have e₀ := hγ 0 ⟨le_rfl, dist_nonneg⟩ r h
    have e₁ := hγ r h (dist p z) ⟨dist_nonneg, le_rfl⟩
    rw [h₀, dist_comm, sub_zero, abs_of_nonneg h.1] at e₀
    rw [h₁, dist_comm, abs_of_nonneg (sub_nonneg.mpr h.2)] at e₁
    exact ⟨γ r, e₀, e₁⟩
  have apart {a b A B : X} {s t : ℝ} (eq : dist a b = dist p a + dist p b)
      (ha : dist A p = s) (ha' : dist a A = dist p a - s)
      (hb : dist B p = t) (hb' : dist b B = dist p b - t) : dist A B = s+t := by
    linarith [dist_triangle_right A B p, dist_triangle a A b, dist_triangle_right A b B]
  obtain ⟨A, ha, ha'⟩ := point a u hu
  obtain ⟨B, hb, hb'⟩ := point b v hv
  obtain ⟨C, hc, hc'⟩ := point c w hw
  exact ⟨A, B, C, ha, hb, hc, apart hab ha ha' hb hb', apart hbc hb hb' hc hc',
    apart hca hc hc' ha ha'⟩

namespace TwentyNine

variable [Nonempty X] {p a b c : X}

/-- All seven sites can be placed in any open ball around the branch point. -/
theorem tripod_near (paths : ShortestPaths X) (ha : p ≠ a) (hb : p ≠ b) (hc : p ≠ c)
    (hab : dist a b = dist p a + dist p b) (hbc : dist b c = dist p b + dist p c)
    (hca : dist c a = dist p c + dist p a) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Execution program (World.rest X), E.Produces values ∧
      (∀ i, E.line i ∈ Metric.ball p ε) ∧ ∀ r, E.regLine r ∈ Metric.ball p ε := by
  have bound := lt_min hε (lt_min (dist_pos.mpr ha) (lt_min (dist_pos.mpr hb) (dist_pos.mpr hc)))
  obtain ⟨m, hm, hm'⟩ := exists_between bound
  simp only [lt_min_iff] at hm'
  let s := m / 6
  have hs : 0 < s := div_pos hm (by norm_num)
  have he : 6*s < ε := by unfold s; linarith
  obtain ⟨A,B,C,hA,hB,hC,hAB,hBC,hCA⟩ := paths.tripod hab hbc hca
    (u := 3*s) (v := 4*s) (w := 6*s)
    (by constructor <;> unfold s <;> linarith) (by constructor <;> unfold s <;> linarith)
    (by constructor <;> unfold s <;> linarith)
  obtain ⟨E, hl, hr, hv⟩ := robust p A B C hs hA hB hC
    (by linarith) (by linarith) (by linarith)
  have p₀ : p ∈ Metric.ball p ε := Metric.mem_ball_self hε
  have a₀ : A ∈ Metric.ball p ε := Metric.mem_ball.mpr (by linarith)
  have b₀ : B ∈ Metric.ball p ε := Metric.mem_ball.mpr (by linarith)
  have c₀ : C ∈ Metric.ball p ε := Metric.mem_ball.mpr (by linarith)
  refine ⟨E, hv, ?_, ?_⟩
  · rw [hl]
    intro i
    fin_cases i <;> first | exact a₀ | exact b₀ | exact c₀
  · rw [hr]
    intro r
    fin_cases r <;> first | exact p₀ | exact a₀ | exact b₀ | exact c₀

theorem tripod (paths : ShortestPaths X) (ha : p ≠ a) (hb : p ≠ b) (hc : p ≠ c)
    (hab : dist a b = dist p a + dist p b) (hbc : dist b c = dist p b + dist p c)
    (hca : dist c a = dist p c + dist p a) :
    Possible (World.rest X) program values := by
  obtain ⟨E, hv, _⟩ := tripod_near paths ha hb hc hab hbc hca one_pos
  exact ⟨E, hv⟩

end TwentyNine
end PhysicalMemory
