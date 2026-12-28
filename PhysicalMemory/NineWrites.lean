module

public import PhysicalMemory.Delays
public import PhysicalMemory.Moving
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nine writes test the four-point condition

The final values in `notes/SPACES.md`. For necessity one can skip the
tree representation theorem. Choose two starts maximizing the sum of
their issue times and their separation. At the third thread's register,
the four-point condition prevents that thread from winning.
-/

@[expose] public section

namespace PhysicalMemory

/-- One pairing beats each of the other two by more than `h`. -/
def FourPointGap (X : Type) [MetricSpace X] (h : ℝ) : Prop :=
  ∃ p q r s : X, dist p r + dist q s + h < dist p q + dist r s ∧
    dist p s + dist q r + h < dist p q + dist r s

namespace NineWrites

open Action

abbrev program := Program.numbered (![0,0,0,1,1,1,2,2,2] : Fin 9 → Fin 3)
  (![write 0 1, write 1 1, write 2 1, write 1 2, write 2 2, write 0 2,
    write 2 3, write 0 3, write 1 3] : Fin 9 → Action (Fin 3))

/-- Only final values are observed. The positions of all six parts are free. -/
def PossibleFinal (X : Type) [MetricSpace X] [Nonempty X] : Prop :=
  ∃ E : Execution program (World.rest X), E.Final 0 1 ∧ E.Final 1 2 ∧ E.Final 2 3

variable {X : Type} [MetricSpace X]

/-- If each start arrives strictly last somewhere, choose the best pair
of starts and use the third one's winning site for the fourth point. -/
theorem of_three_starts (A B C x y z : X) (a b c : ℝ)
    (hx : b + dist B x < a + dist A x ∧ c + dist C x < a + dist A x)
    (hy : a + dist A y < b + dist B y ∧ c + dist C y < b + dist B y)
    (hz : a + dist A z < c + dist C z ∧ b + dist B z < c + dist C z) :
    FourPointGap X 0 := by
  rcases le_total (a+b+dist A B) (a+c+dist A C) with h | h
  · rcases le_total (a+c+dist A C) (b+c+dist B C) with k | k
    · refine ⟨A, x, B, C, ?_, ?_⟩
      · rw [dist_comm x C]; linarith
      · rw [dist_comm x B]; linarith
    · refine ⟨B, y, A, C, ?_, ?_⟩
      · rw [dist_comm B A, dist_comm y C]; linarith
      · rw [dist_comm y A]; linarith
  · rcases le_total (a+b+dist A B) (b+c+dist B C) with k | k
    · refine ⟨A, x, B, C, ?_, ?_⟩
      · rw [dist_comm x C]; linarith
      · rw [dist_comm x B]; linarith
    · refine ⟨C, z, A, B, ?_, ?_⟩
      · rw [dist_comm C A, dist_comm z B]; linarith
      · rw [dist_comm C B, dist_comm z A]; linarith

variable [Nonempty X]

/-- Now allow the threads and the registers to move independently. -/
def MovingFinal (X : Type) [MetricSpace X] [Nonempty X] : Prop :=
  ∃ E : Execution program (World.moving X), E.Final 0 1 ∧ E.Final 1 2 ∧ E.Final 2 3

/-- Embed stationary schedules by using constant paths. -/
theorem moving_of_rest (h : PossibleFinal X) : MovingFinal X := by
  obtain ⟨E, hx, hy, hz⟩ := h
  let a : program.Thread → Body X := fun i => .atRest (E.line i)
  let b : program.Reg → Body X := fun i => .atRest (E.regLine i)
  have land (r : program.Reg) (w : program.Op) :
      (World.moving X).arr (a (program.thread w)) (b r) (E.time w) = E.land r w :=
    congrArg (fun s : (Set.univ : Set ℝ) => (s : WithTop (Set.univ : Set ℝ)))
      (Subtype.ext (Body.arrive_atRest _ _ _))
  let F : Execution program (World.moving X) :=
    { line := a
      regLine := b
      time := E.time
      time_lt := E.time_lt
      land_ne := fun r i j hi hj hn t he he' => E.land_ne _ _ _ hi hj hn t
        ((land r i).symm.trans he) ((land r j).symm.trans he') }
  have final (r : Fin 3) (v : ℕ) (hr : E.Final r v) : F.Final r v := by
    rcases hr with ⟨w, hw, he, hm⟩ | h0
    · exact .inl ⟨w, hw, fun h => he ((land r w).symm.trans h),
        fun i hi => (land r i).le.trans ((hm i hi).trans (land r w).ge)⟩
    · exact .inr h0
  exact ⟨F, final _ _ hx, final _ _ hy, final _ _ hz⟩

/-- Freeze each writer at its first issue and each cell at the landing
of its winning write. At those six sites the same three starts win. -/
theorem moving_necessary (h : MovingFinal X) : FourPointGap X 0 := by
  obtain ⟨E, hx, hy, hz⟩ := h
  let a : Fin 9 → Body X := fun i => E.line (program.thread i)
  let b : Fin 3 → Body X := E.regLine
  let t : Fin 9 → ℝ := fun i => E.time i
  let land (r : Fin 3) (i : Fin 9) := (a i).arrive (b r) (t i)
  let pt (i : Fin 9) := (a i).pos (t i)
  let cell (r : Fin 3) (w : Fin 9) := (b r).pos (land r w)
  have win {r : Fin 3} {v : ℕ} {w : Fin 9} (hf : E.Final r v) (hv : v ≠ 0)
      (hw : ∀ i, program.act i = write r v → i = w) (u : Fin 9) (hu : program.IsWrite u r) :
      land r u ≤ land r w := by
    obtain ⟨i, hi, _, hm⟩ := hf.resolve_right (fun he => hv he.1)
    rw [← hw i hi]
    exact (WithTop.coe_le_coe (α := (Set.univ : Set ℝ))).mp (hm _ hu)
  have wx := win (w := 0) hx (by decide) (by intro i hi; fin_cases i <;> first | rfl | cases hi)
  have wy := win (w := 3) hy (by decide) (by intro i hi; fin_cases i <;> first | rfl | cases hi)
  have wz := win (w := 6) hz (by decide) (by intro i hi; fin_cases i <;> first | rfl | cases hi)
  have beats {i j w : Fin 9} {r : Fin 3} (hb : program.Before i j) (hj : land r j ≤ land r w) :
      t i + dist (pt i) (cell r w) < t w + dist (pt w) (cell r w) := by
    have eq : a i = a j := congrArg E.line hb.1
    have hlt : land r i < land r w := by
      apply lt_of_lt_of_le _ hj
      unfold land
      rw [eq]
      exact (a j).arrive_strictMono (b r) (E.time_lt i j hb)
    have h₁ : dist (pt i) (cell r w) < land r w - t i := ((a i).arrive_lt_iff (b r)).1 hlt
    have h₂ : land r w - t w = dist (pt w) (cell r w) := (a w).arrive_spec (b r) (t w)
    linarith
  exact of_three_starts (pt 0) (pt 3) (pt 6) (cell 0 0) (cell 1 3) (cell 2 6) (t 0) (t 3) (t 6)
    ⟨beats (j := 5) ⟨rfl, by decide⟩ (wx 5 ⟨2, rfl⟩), beats (j := 7) ⟨rfl, by decide⟩ (wx 7 ⟨3, rfl⟩)⟩
    ⟨beats (j := 1) ⟨rfl, by decide⟩ (wy 1 ⟨1, rfl⟩), beats (j := 8) ⟨rfl, by decide⟩ (wy 8 ⟨3, rfl⟩)⟩
    ⟨beats (j := 2) ⟨rfl, by decide⟩ (wz 2 ⟨1, rfl⟩), beats (j := 4) ⟨rfl, by decide⟩ (wz 4 ⟨2, rfl⟩)⟩

theorem necessary (h : PossibleFinal X) : FourPointGap X 0 :=
  moving_necessary (moving_of_rest h)

private theorem avoid {l u : ℝ} (h : l < u) (s : ℝ) :
    ∃ t, l < t ∧ t < u ∧ t ≠ s := by
  obtain ⟨t, ht, ht'⟩ := exists_between h
  by_cases he : t = s
  · obtain ⟨v, hv, hv'⟩ := exists_between ht
    exact ⟨v, hv, hv'.trans ht', hv'.ne.trans_eq he⟩
  · exact ⟨t, ht, ht', he⟩

/-- Each register has one winner and two losers. The losers cannot tie either. -/
private def Wins (l : Fin 3 → Fin 9 → ℝ) (r : Fin 3) (v : ℕ) : Prop :=
  ∃ i j k, program.act i = write r v ∧ (∀ w, program.IsWrite w r → w = i ∨ w = j ∨ w = k) ∧
    l r j < l r i ∧ l r k < l r i ∧ l r j ≠ l r k

private theorem realize (a b : Fin 3 → X) (t : Fin 9 → ℝ)
    (ht : ∀ i j, program.Before i j → t i < t j)
    (hw : ∀ r, Wins (fun r i => t i + dist (a (program.thread i)) (b r)) r (r.val + 1)) :
    PossibleFinal X := by
  let E := Execution.ofTimes (P := program) (Delays.metric X) a b t ht (by
    intro r u w hu hw' hne
    obtain ⟨i, j, k, _, hj, h1, h2, h3⟩ := hw r
    rcases hj _ hu with rfl | rfl | rfl <;> rcases hj _ hw' with rfl | rfl | rfl
    exacts [False.elim (hne rfl), h1.ne', h2.ne', h1.ne, False.elim (hne rfl),
      h3, h2.ne, h3.symm, False.elim (hne rfl)])
  have hf (r : Fin 3) : E.Final r (r.val + 1) := by
    obtain ⟨i, j, k, hi, hj, h1, h2, _⟩ := hw r
    refine .inl ⟨i, hi, E.lands _ _, fun w hw' => (E.land_le _ _ _).2 ?_⟩
    rcases hj _ hw' with rfl | rfl | rfl
    exacts [le_rfl, h1.le, h2.le]
  exact ⟨E, hf 0, hf 1, hf 2⟩

set_option maxHeartbeats 800000 in
/-- B and C stand at z and y. They start just late enough to beat A
there. The last issue time of each thread can avoid one forbidden value. -/
theorem sufficient (h : FourPointGap X 0) : PossibleFinal X := by
  obtain ⟨p, q, r, s, h₁, h₂⟩ := h
  have h₃ : dist p r < dist p s + dist r s := by
    linarith [dist_triangle p s q, dist_comm s q]
  have h₄ : dist p s < dist p r + dist r s := by
    linarith [dist_triangle p r q, dist_comm r q]
  obtain ⟨e, he, h'⟩ := exists_between (show 0 < min
    ((dist p q + dist r s - dist p r - dist q s)/8)
    (min ((dist p q + dist r s - dist p s - dist q r)/8)
    (min ((dist p s + dist r s - dist p r)/4) ((dist p r + dist r s - dist p s)/4))) by
      simp only [lt_min_iff]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  simp only [lt_min_iff] at h'
  let b := dist p s - dist r s + 4*e
  let c := dist p r - dist r s + 4*e
  obtain ⟨u, hu, hu', nu⟩ := avoid (show 2*e < 3*e by linarith) (b+e - dist p r)
  obtain ⟨v, hv, hv', nv⟩ := avoid (show b+2*e < b+3*e by linarith) (c+e + dist s q - dist r q)
  obtain ⟨w, hw, hw', nw⟩ := avoid (show c+2*e < c+3*e by linarith) (e + dist p s)
  let t : Fin 9 → ℝ := ![0, e, u, b, b+e, v, c, c+e, w]
  refine realize ![p,r,s] ![q,s,r] t ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by unfold Program.Before; decide)
            | dsimp [t]; linarith only [he, hu, hv, hw]
  · intro i
    fin_cases i
    · refine ⟨0, 5, 7, rfl, ?_, ?_, ?_, ?_⟩
      · intro j hj
        fin_cases j <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
                              | obtain ⟨_, ha⟩ := hj; cases ha
      · change v + dist r q < 0 + dist p q
        unfold b at hv'; linarith [dist_comm r q]
      · change c+e + dist s q < 0 + dist p q
        unfold c; linarith [dist_comm s q]
      · exact fun heq => nv (eq_sub_of_add_eq heq)
    · refine ⟨3, 1, 8, rfl, ?_, ?_, ?_, ?_⟩
      · intro j hj
        fin_cases j <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
                              | obtain ⟨_, ha⟩ := hj; cases ha
      · change e + dist p s < b + dist r s
        unfold b; linarith
      · change w + dist s s < b + dist r s
        unfold b; unfold c at hw'; linarith [dist_self s]
      · change e + dist p s ≠ w + dist s s
        simpa using nw.symm
    · refine ⟨6, 2, 4, rfl, ?_, ?_, ?_, ?_⟩
      · intro j hj
        fin_cases j <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
                              | obtain ⟨_, ha⟩ := hj; cases ha
      · change u + dist p r < c + dist s r
        unfold c; linarith [dist_comm s r]
      · change b+e + dist r r < c + dist s r
        unfold b c; linarith [dist_comm s r, dist_self r]
      · change u + dist p r ≠ b+e + dist r r
        rw [dist_self, add_zero]
        exact fun heq => nu (eq_sub_of_add_eq heq)

theorem possible_iff : PossibleFinal X ↔ FourPointGap X 0 := ⟨necessary, sufficient⟩

theorem moving_iff : MovingFinal X ↔ FourPointGap X 0 :=
  ⟨moving_necessary, fun h => moving_of_rest (sufficient h)⟩

theorem line : ¬ PossibleFinal ℝ := by
  intro h
  obtain ⟨p, q, r, s, h₁, h₂⟩ := necessary h
  simp only [Real.dist_eq, add_zero] at h₁ h₂
  rcases le_total p q with hp | hp <;> rcases le_total r s with hr | hr
  · rw [abs_of_nonpos (sub_nonpos.mpr hp), abs_of_nonpos (sub_nonpos.mpr hr)] at h₂
    linarith [neg_le_abs (p-s), le_abs_self (q-r)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hp), abs_of_nonneg (sub_nonneg.mpr hr)] at h₁
    linarith [neg_le_abs (p-r), le_abs_self (q-s)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hp), abs_of_nonpos (sub_nonpos.mpr hr)] at h₁
    linarith [le_abs_self (p-r), neg_le_abs (q-s)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hp), abs_of_nonneg (sub_nonneg.mpr hr)] at h₂
    linarith [le_abs_self (p-s), neg_le_abs (q-r)]

theorem moving_line : ¬ MovingFinal ℝ := fun h => line (sufficient (moving_necessary h))

theorem plane : PossibleFinal (EuclideanSpace ℝ (Fin 2)) := by
  apply sufficient
  refine ⟨!₂[0,0], !₂[1,1], !₂[0,1], !₂[1,0], ?_, ?_⟩ <;>
    norm_num [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

end NineWrites
end PhysicalMemory
