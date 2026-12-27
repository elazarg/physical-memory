module

public import PhysicalMemory.Geometry.Generators
public import PhysicalMemory.Geometry.NullDirection

/-!
# The null line of a point of the boundary

Lemma 7.3 of the geometry paper. Let `J` be the limit of the pasts of events `y n`, and let `P` be on its boundary. The
points of `J` after `P` are on one null line, and all points of this line before `P` are on the boundary too. The paper
describes the line by the direction of `J` at `P`. Here the first statement needs no direction. It follows from the
earlier point of `Generators.lean`, since two points determine a null line.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

namespace Magnified

variable {N : Magnified C A v₀ ρ K} {l : Ultrafilter ℕ} {y : ℕ → ℝ × X} {P Q Q' R T : N.wave.Point} [ProperSpace F]
  (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop) {e : ℝ} (he : 0 < e) (hext : Extends X (2 * N.β) e)

omit [ProperSpace F] in
theorem null_refl (P : N.wave.Point) : N.wave.Null P P := WaveForm.null_of_line P.2 rfl

theorem null_trans (hX : ShortestPaths X) (hPQ : P ≠ Q) (h : N.wave.Null P Q) (a : N.wave.Null P R)
    (b : N.wave.Null Q R) (a' : N.wave.Null P T) (b' : N.wave.Null Q T) : N.wave.Null R T :=
  WaveForm.Null.trans (N.isOrder hX) P.2 Q.2 R.2 T.2 (fun k => hPQ (Subtype.ext k)) h a b a' b'

theorem null_of_mem (hP : P ∈ N.past hX l y \ N.past' hX l y) (hQ : Q ∈ N.past hX l y) (h : N.wave.Le P Q) :
    N.wave.Null P Q :=
  WaveForm.null_of_le h (OrderLimit.not_before_of_notMem (before := (N.order hX).before) hP.2 hQ)

include he hext hl

/-- The points of `J` after a point of the boundary are on one null line. -/
theorem null_of_mem_past (hy : ∀ᶠ n in (l : Filter ℕ), N.Near n (y n)) (hP : P ∈ N.past hX l y \ N.past' hX l y)
    (hQ : Q ∈ N.past hX l y) (hQ' : Q' ∈ N.past hX l y) (h : N.wave.Le P Q) (h' : N.wave.Le P Q') :
    N.wave.Null Q Q' := by
  obtain ⟨R, k1, k2, k3⟩ := N.exists_earlier hX hl he hext hy hP
  exact null_trans hX k3 (null_of_mem hX k1 hP.1 k2) (null_of_mem hX k1 hQ ((N.order hX).trans _ _ _ k2 h))
    (null_of_mem hX hP hQ h) (null_of_mem hX k1 hQ' ((N.order hX).trans _ _ _ k2 h')) (null_of_mem hX hP hQ' h')

/-- The null line from a point of the boundary to a later point of `J` stays on the boundary in the past direction. -/
theorem mem_boundary_of_null (hy : ∀ᶠ n in (l : Filter ℕ), N.Near n (y n))
    (hP : P ∈ N.past hX l y \ N.past' hX l y) (hQ : Q ∈ N.past hX l y) (h : N.wave.Le P Q) (hne : P ≠ Q)
    (hR : N.wave.Le R P) (hRQ : N.wave.Null R Q) : R ∈ N.past hX l y \ N.past' hX l y := by
  have O := N.orderLimit hX hl
  -- the points of the boundary between `R` and `P`, and a first one among them
  let S : Set N.wave.Point := {D | N.wave.Le R D ∧ N.wave.Le D P} ∩ (N.past hX l y \ N.past' hX l y)
  have hS : IsCompact S :=
    (WaveForm.isCompact_diamond R P).inter_right (O.isClosed_limitPast.sdiff O.isOpen_innerPast)
  have hPS : P ∈ S := ⟨⟨hR, (N.order hX).refl _⟩, hP⟩
  obtain ⟨T, ⟨⟨h1, h2⟩, h3⟩, hT⟩ : ∃ T ∈ S, ∀ D ∈ S, N.wave.Le D T → D = T := by
    have c1 : Continuous fun D : N.wave.Point => D.1.2.1 := by fun_prop
    have c2 : Continuous fun D : N.wave.Point => D.1.1 := by fun_prop
    obtain ⟨T₀, a1, a2⟩ := hS.exists_isMinOn ⟨P, hPS⟩ c1.continuousOn
    obtain ⟨T, ⟨b1, b2⟩, b3⟩ := (hS.inter_right (isClosed_eq c1 (continuous_const (y := T₀.1.2.1)))).exists_isMinOn
      ⟨T₀, a1, rfl⟩ c2.continuousOn
    have b2 : T.1.2.1 = T₀.1.2.1 := b2
    refine ⟨T, b1, fun D hD hDT => ?_⟩
    have c3 : D.1.2.1 = T₀.1.2.1 := le_antisymm (hDT.1.trans b2.le) (a2 hD)
    obtain ⟨c4, c5⟩ := hDT.eq_of_eq D.2 (c3.trans b2.symm)
    exact Subtype.ext (Prod.ext (le_antisymm c5 (b3 ⟨hD, c3⟩)) c4)
  by_contra hcon
  obtain ⟨T', k1, k2, k3⟩ := N.exists_earlier hX hl he hext hy h3
  have nPQ := null_of_mem hX hP hQ h
  have a1 := (N.order hX).trans _ _ _ k2 h2
  have nRP : N.wave.Null R P := WaveForm.null_of_le hR fun k =>
    hRQ.2.1 ((N.order hX).before_of_before_of_le _ _ _ k h)
  have key : N.wave.Null T' R := null_trans hX hne nPQ (null_of_mem hX k1 hP.1 a1).symm
    (null_of_mem hX k1 hQ ((N.order hX).trans _ _ _ a1 h)).symm nRP.symm hRQ.symm
  rcases key.1 with k | k
  · exact hcon ⟨O.mem_limitPast_of_le hR hP.1, fun k' => k1.2 (O.mem_innerPast_of_le k k')⟩
  · exact k3 (hT T' ⟨⟨k, a1⟩, k1⟩ k2)

/-- The statement for the comparison of two samples. Let `Q` and `Q'` be different points of a null line, and `Q'` later
than `Q` and in `J`. If a point `T` of `J` is not on this line, but after a point `R` of it, then `Q` is in the interior
of `J`. -/
theorem mem_interior_of_not_null (hy : ∀ᶠ n in (l : Filter ℕ), N.Near n (y n)) (hQ' : Q' ∈ N.past hX l y)
    (h : N.wave.Le Q Q') (hne : Q ≠ Q') (hT : T ∈ N.past hX l y) (hRT : N.wave.Le R T)
    (hR : N.wave.Null R Q) (hR' : N.wave.Null R Q') (hcon : ¬ (N.wave.Null Q T ∧ N.wave.Null Q' T)) :
    Q ∈ N.past' hX l y := by
  have O := N.orderLimit hX hl
  by_contra k
  have hQ : Q ∈ N.past hX l y \ N.past' hX l y := ⟨O.mem_limitPast_of_le h hQ', k⟩
  rcases hR.1 with a | a
  · have hR0 := mem_boundary_of_null hX hl he hext hy hQ hQ' h hne a hR'
    exact hcon ⟨null_of_mem_past hX hl he hext hy hR0 hQ.1 hT a hRT,
      null_of_mem_past hX hl he hext hy hR0 hQ' hT ((N.order hX).trans _ _ _ a h) hRT⟩
  · have b := (N.order hX).trans _ _ _ a hRT
    exact hcon ⟨null_of_mem hX hQ hT b, null_of_mem_past hX hl he hext hy hQ hQ' hT h b⟩

/-! ### Points with a given direction -/

/-- The points before or after `P` with the direction `f`. -/
def line (N : Magnified C A v₀ ρ K) (P : ℝ × ℝ × F) (f : ℝ × ℝ × F →L[ℝ] ℝ) : Set (ℝ × ℝ × F) :=
  {T | T.2.1 ∈ N.dom ∧ (N.Up P f T ∨ N.Down P f T)}

variable {f : ℝ × ℝ × F →L[ℝ] ℝ}

omit he hext

/-- The points of `J` after `P` have the direction of `J` at `P`. -/
theorem up_of_mem_past (hf : N.IsPastDirection l y P f) (hQ : Q ∈ N.past hX l y) (h : N.wave.Le P Q) : N.Up P f Q := by
  refine ⟨h, fun w hw => not_lt.1 fun k => ?_⟩
  obtain ⟨τ, h1, h2, h3⟩ := (hw.and ((hf.outside w k).and (eventually_dom P.2 w))).exists
  obtain ⟨n, k1, k2⟩ := (h2.and ((N.orderLimit hX hl).eventually_before_of_mem (A := ⟨_, h3⟩) tendsto_const_nhds
    (OrderLimit.mem_innerPast_of_before (before := (N.order hX).before) h1 hQ))).exists
  exact k1 k2.causal

omit hl

/-- The points of the boundary before `P` have the direction of `J` at `P`. -/
theorem down_of_notMem (hf : N.IsPastDirection l y P f) (hR : R ∉ N.past' hX l y) (h : N.wave.Le R P) :
    N.Down P f R := by
  refine ⟨h, fun w hw => not_lt.1 fun k => ?_⟩
  obtain ⟨τ, h1, h2, h3⟩ := (hw.and ((hf.inside w k).and (eventually_dom P.2 w))).exists
  exact hR ⟨⟨_, h3⟩, h1, h2⟩

theorem Down.mono (hX : ShortestPaths X) (h : N.Down P f T) (h1 : N.wave.Le T R) (h2 : N.wave.Le R P) :
    N.Down P f R := ⟨h2, fun w hw => h.2 w (by
  filter_upwards [hw, eventually_dom P.2 w] with τ k1 k2
  exact (N.order hX).before_of_le_of_before T R ⟨_, k2⟩ h1 k1)⟩

include he hext hl

/-- One step to the future in the proof of Lemma 8.8. Let `P` be on the boundary of `J`, and let `f` be the direction
of `J` at `P`, unless `y n` converges to `P`. Then the points of `J` after a point of the line are on it too. -/
theorem mem_line_of_le (hy : ∀ᶠ n in (l : Filter ℕ), N.Near n (y n)) (hf : f ≠ 0)
    (hP : P ∈ N.past hX l y \ N.past' hX l y)
    (hd : (¬ ∃ b : ℕ → N.wave.Point, Tendsto b l (𝓝 P) ∧ ∀ᶠ n in (l : Filter ℕ), y n = N.event n (b n).1) →
      N.IsPastDirection l y P f)
    (hT : T.1 ∈ N.line P f) (h : N.wave.Le T R) (hR : R ∈ N.past hX l y) : R.1 ∈ N.line P f := by
  have O := N.orderLimit hX hl
  refine ⟨R.2, ?_⟩
  by_cases hc : ∃ b : ℕ → N.wave.Point, Tendsto b l (𝓝 P) ∧ ∀ᶠ n in (l : Filter ℕ), y n = N.event n (b n).1
  · -- `J` consists of the points before `P`
    obtain ⟨b, b1, b2⟩ := hc
    have k : N.wave.Le R P := by
      have k : R ∈ N.past hX l y := hR
      rw [Magnified.past, O.limitPast_of_tendsto b1 b2] at k
      exact k
    rcases hT.2 with hT | hT
    · have e : R = P := (N.order hX).antisymm _ _ k ((N.order hX).trans _ _ _ hT.1 h)
      have e' : T = P := (N.order hX).antisymm _ _ ((N.order hX).trans _ _ _ h k) hT.1
      rw [e]; rw [e'] at hT; exact .inl hT
    · exact .inr (hT.mono hX h k)
  · have hd := hd hc
    rcases hT.2 with hT | hT
    · exact .inl (up_of_mem_past hX hl hd hR ((N.order hX).trans _ _ _ hT.1 h))
    · obtain ⟨Q, h1, h2, h3⟩ := N.exists_later hX hl hP hc
      have h4 := up_of_mem_past hX hl hd h1 h2
      have h5 : N.wave.Null T Q := WaveForm.null_of_le ((N.order hX).trans _ _ _ hT.1 h2)
        (h4.not_before_of_down (N.isOrder hX) hf P.2 Q.2 T.2 hT)
      have h6 := mem_boundary_of_null hX hl he hext hy hP h1 h2 h3.symm hT.1 h5
      rcases (null_of_mem_past hX hl he hext hy h6 hR hP.1 h hT.1).1 with k | k
      · exact .inr (hT.mono hX h k)
      · exact .inl (up_of_mem_past hX hl hd hR k)

/-- A null line through `P`, if some limit of pasts has the direction `f` at `P`. -/
theorem null_of_mem_line (hy : ∀ᶠ n in (l : Filter ℕ), N.Near n (y n)) (hf : f ≠ 0)
    (hP : P ∈ N.past hX l y \ N.past' hX l y)
    (hc : ¬ ∃ b : ℕ → N.wave.Point, Tendsto b l (𝓝 P) ∧ ∀ᶠ n in (l : Filter ℕ), y n = N.event n (b n).1)
    (hd : N.IsPastDirection l y P f) : (∃ Q : N.wave.Point, Q ≠ P ∧ Q.1 ∈ N.line P f) ∧
      ∀ T R : N.wave.Point, T.1 ∈ N.line P f → R.1 ∈ N.line P f → N.wave.Null T R := by
  obtain ⟨Q, a1, a2, a3⟩ := N.exists_later hX hl hP hc
  obtain ⟨S, b1, b2, b3⟩ := N.exists_earlier hX hl he hext hy hP
  have hQ := up_of_mem_past hX hl hd a1 a2
  have hS := down_of_notMem hX hd b1.2 b2
  have hm := N.isOrder hX
  have key : ∀ {T R : N.wave.Point}, N.Up P f T → N.Down P f R → N.wave.Null R T := fun {T R} h h' =>
    WaveForm.null_of_le ((N.order hX).trans _ _ _ h'.1 h.1) (h.not_before_of_down hm hf P.2 T.2 R.2 h')
  have up : ∀ {T : N.wave.Point}, N.Up P f T → N.wave.Null P T := fun {T} h =>
    WaveForm.null_of_le h.1 (h.not_before hf P.2 T.2)
  have down : ∀ {T : N.wave.Point}, N.Down P f T → N.wave.Null P T := fun {T} h =>
    (WaveForm.null_of_le h.1 (h.not_before hf P.2 T.2)).symm
  refine ⟨⟨Q, a3, Q.2, .inl hQ⟩, fun T R hT hR => ?_⟩
  rcases hT.2 with hT | hT <;> rcases hR.2 with hR | hR
  · exact null_trans hX b3 (down hS).symm (key hT hS) (up hT) (key hR hS) (up hR)
  · exact (key hT hR).symm
  · exact key hR hT
  · exact null_trans hX a3 (up hQ).symm (key hQ hT).symm (down hT) (key hQ hR).symm (down hR)

end Magnified

end PhysicalMemory
