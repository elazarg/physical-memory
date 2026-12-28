module

public import PhysicalMemory.TwentyNineProgram
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Three loops excluding Euclidean distances in every dimension

The 29-operation example of `notes/ORDERS.md`. The reads alone force
inequalities between distances among three threads and one register.
The register positions x, y, z disappear by the triangle inequality.
-/

@[expose] public section

namespace PhysicalMemory.TwentyNine

open Action

/-- Every tag identifies one write at its register. -/
private def source : Action (Fin 4) → Fin 29
  | write 0 1 => 21
  | write 0 2 => 10
  | write 0 3 => 1
  | write 0 4 => 11
  | write 0 5 => 24
  | write 0 6 => 3
  | write 0 7 => 15
  | write 0 8 => 8
  | write 0 9 => 17
  | write 0 10 => 26
  | write 1 1 => 4
  | write 1 2 => 12
  | write 1 3 => 7
  | write 1 4 => 23
  | write 2 1 => 13
  | write 2 2 => 20
  | write 3 1 => 27
  | write 3 2 => 6
  | _ => 0

private theorem unique {i : Fin 29} {r : Fin 4} {v : ℕ} (hi : program.act i = write r v) :
    i = source (write r v) := by
  rw [← hi]
  fin_cases i <;> first | rfl | cases hi

variable {X : Type} [MetricSpace X] [Nonempty X]

/-- For each read of another thread's write, record both the time needed
to see that write and the ordering forced on the reader's own writes. -/
private theorem observation {E : Execution program (Delays.metric X).world} (hr : E.Produces values)
    (i w : Fin 29) (r : Fin 4) (hi : program.act i = read r)
    (hw : program.act w = write r (values i)) (hv : values i ≠ 0)
    (hn : program.thread w ≠ program.thread i) :
    E.landing r w + @dist X _ (E.regLine r) (E.line (program.thread i)) ≤ E.issue i ∧
      ∀ u, program.IsWrite u r → program.Before u i → E.landing r u ≤ E.landing r w := by
  obtain ⟨hk, hm⟩ := (hr i r hi).remote hv (w := w)
    (fun _ h => (unique h).trans (unique hw).symm) (fun h => hn h.1)
  exact ⟨(E.known_iff _ _ _).1 hk, hm⟩

def Conditions (A B C o : X) : Prop :=
  3 * dist A o + dist C o < dist A B + dist B C ∧
  3 * dist C o - dist A o < dist A B + dist B C ∧
  2 * dist B o < dist C A

set_option maxHeartbeats 1200000 in
theorem necessary {E : Execution program (Delays.metric X).world} (hr : E.Produces values) :
    Conditions (X := X) (E.line 0) (E.line 1) (E.line 2) (E.regLine 0) := by
  let A : X := E.line 0
  let B : X := E.line 1
  let C : X := E.line 2
  let o : X := E.regLine 0
  let x : X := E.regLine 1
  let y : X := E.regLine 2
  let z : X := E.regLine 3
  have g (i j : Fin 29) (h : program.Before i j) : E.issue i < E.issue j := E.time_lt i j h
  have a₁ := (observation hr 0 10 0 rfl rfl (by decide) (by decide)).1
  obtain ⟨a₃, ao⟩ := observation hr 2 11 0 rfl rfl (by decide) (by decide)
  have a₆ := (observation hr 5 12 1 rfl rfl (by decide) (by decide)).2 4 ⟨1,rfl⟩ ⟨rfl,by decide⟩
  have a₁₀ := (observation hr 9 23 1 rfl rfl (by decide) (by decide)).2 7 ⟨3,rfl⟩ ⟨rfl,by decide⟩
  have b₅ := (observation hr 14 3 0 rfl rfl (by decide) (by decide)).1
  obtain ⟨b₇, bo⟩ := observation hr 16 8 0 rfl rfl (by decide) (by decide)
  have b₉ := (observation hr 18 20 2 rfl rfl (by decide) (by decide)).2 13 ⟨1,rfl⟩ ⟨rfl,by decide⟩
  have b₁₀ := (observation hr 19 26 0 rfl rfl (by decide) (by decide)).2 17 ⟨9,rfl⟩ ⟨rfl,by decide⟩
  obtain ⟨c₃, co⟩ := observation hr 22 10 0 rfl rfl (by decide) (by decide)
  have c₆ := (observation hr 25 3 0 rfl rfl (by decide) (by decide)).2 24 ⟨5,rfl⟩ ⟨rfl,by decide⟩
  have c₉ := (observation hr 28 6 3 rfl rfl (by decide) (by decide)).2 27 ⟨1,rfl⟩ ⟨rfl,by decide⟩
  have a₂ := ao 1 ⟨3,rfl⟩ ⟨rfl,by decide⟩
  have b₆ := bo 15 ⟨7,rfl⟩ ⟨rfl,by decide⟩
  have c₂ := co 21 ⟨1,rfl⟩ ⟨rfl,by decide⟩
  change E.issue 10 + dist B o + dist o A ≤ E.issue 0 at a₁
  change E.issue 1 + dist A o ≤ E.issue 11 + dist B o at a₂
  change E.issue 11 + dist B o + dist o A ≤ E.issue 2 at a₃
  change E.issue 4 + dist A x ≤ E.issue 12 + dist B x at a₆
  change E.issue 7 + dist A x ≤ E.issue 23 + dist C x at a₁₀
  change E.issue 3 + dist A o + dist o B ≤ E.issue 14 at b₅
  change E.issue 15 + dist B o ≤ E.issue 8 + dist A o at b₆
  change E.issue 8 + dist A o + dist o B ≤ E.issue 16 at b₇
  change E.issue 13 + dist B y ≤ E.issue 20 + dist C y at b₉
  change E.issue 17 + dist B o ≤ E.issue 26 + dist C o at b₁₀
  change E.issue 21 + dist C o ≤ E.issue 10 + dist B o at c₂
  change E.issue 10 + dist B o + dist o C ≤ E.issue 22 at c₃
  change E.issue 24 + dist C o ≤ E.issue 3 + dist A o at c₆
  change E.issue 27 + dist C z ≤ E.issue 6 + dist A z at c₉
  rw [dist_comm o A] at a₁ a₃
  rw [dist_comm o B] at b₅ b₇
  rw [dist_comm o C] at c₃
  -- Shared path from A's write to x through B and C to B's first write.
  have path : E.issue 4 + dist C o < E.issue 10 + dist B o + dist A B + dist B C := by
    linarith only [a₆, b₉, c₂, g 12 13 ⟨rfl,by decide⟩, g 20 21 ⟨rfl,by decide⟩,
      dist_triangle B A x, dist_triangle C B y, dist_comm A B, dist_comm B C]
  change Conditions A B C o
  refine ⟨?_, ?_, ?_⟩
  · linarith only [path, a₁, a₂, a₃, g 0 1 ⟨rfl,by decide⟩, g 2 4 ⟨rfl,by decide⟩]
  · linarith only [path, c₃, c₆, g 22 24 ⟨rfl,by decide⟩, g 3 4 ⟨rfl,by decide⟩]
  · linarith only [b₆, b₇, b₁₀, c₉, a₁₀, c₆, b₅, g 16 17 ⟨rfl,by decide⟩,
      g 26 27 ⟨rfl,by decide⟩, g 6 7 ⟨rfl,by decide⟩, g 23 24 ⟨rfl,by decide⟩,
      g 14 15 ⟨rfl,by decide⟩, dist_triangle A C z, dist_triangle C A x, dist_comm C A]

section Vectors

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Sum of squares certificate. A sufficiently long AC bounds the
combined lengths of AB and BC in terms of the two distances from o. -/
private theorem length_bound (a b c : V) (h : 2 * ‖b‖ ≤ ‖a-c‖) :
    9 * (‖a-b‖ + ‖b-c‖)^2 ≤ 60 * ‖a‖^2 + 40 * ‖c‖^2 := by
  let v := (3:ℝ) • a + (3:ℝ) • b + (2:ℝ) • c
  have identity : 120 * ‖a‖^2 + 80 * ‖c‖^2 =
      45 * ‖a-b‖^2 + 30 * ‖b-c‖^2 + 5 * ‖v‖^2 + 30 * (‖a-c‖^2 - 4 * ‖b‖^2) := by
    unfold v
    norm_num [norm_sub_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, norm_smul]
    ring
  have hs := (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 h
  nlinarith only [identity, hs, sq_nonneg ‖v‖, sq_nonneg (3 * ‖a-b‖ - 2 * ‖b-c‖)]

/-- At least one of the first two loops forces the combined length to
exceed the bound from the third loop. -/
theorem impossible_vectors (a b c : V)
    (h₁ : 3 * ‖a‖ + ‖c‖ < ‖a-b‖ + ‖b-c‖)
    (h₂ : 3 * ‖c‖ - ‖a‖ < ‖a-b‖ + ‖b-c‖)
    (h₃ : 2 * ‖b‖ < ‖a-c‖) : False := by
  have bound := length_bound a b c h₃.le
  rcases le_total ‖c‖ (2 * ‖a‖) with h | h
  · have hs := (sq_lt_sq₀ (by positivity) (by positivity)).2 h₁
    nlinarith only [bound, hs, sq_nonneg ‖a‖,
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 8*‖a‖ + 31*‖c‖ by positivity)]
  · have hs := (sq_lt_sq₀ (show 0 ≤ 3 * ‖c‖ - ‖a‖ by linarith [norm_nonneg c]) (by positivity)).2 h₂
    nlinarith only [bound, hs, sq_nonneg ‖a‖,
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 28*‖a‖ + 41*‖c‖ by positivity)]

/-- It suffices to compare the three hinges at o with a single triple of
vectors at the same radial distances. The comparison can increase any
of the three distances between threads. -/
theorem impossible_of_comparison
    (compare : ∀ A B C o : X, ∃ a b c : V,
      ‖a‖ = dist A o ∧ ‖b‖ = dist B o ∧ ‖c‖ = dist C o ∧
      dist A B ≤ ‖a-b‖ ∧ dist B C ≤ ‖b-c‖ ∧ dist C A ≤ ‖a-c‖) :
    ¬ Possible (World.rest X) program values := by
  rintro ⟨E, hr⟩
  have h := necessary (X := X) (E := E) hr
  obtain ⟨a,b,c,ha,hb,hc,hAB,hBC,hCA⟩ :=
    compare (E.line 0) (E.line 1) (E.line 2) (E.regLine 0)
  apply impossible_vectors a b c
  · rw [ha,hc]
    exact h.1.trans_le (add_le_add hAB hBC)
  · rw [ha,hc]
    exact h.2.1.trans_le (add_le_add hAB hBC)
  · rw [hb]
    exact h.2.2.trans_le hCA

/-- The read outcome is impossible in any real inner product space, with
all positions free and at rest. -/
theorem impossible (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ¬ Possible (World.rest V) program values := by
  apply impossible_of_comparison (V := V)
  intro A B C o
  refine ⟨A-o,B-o,C-o,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [sub_sub_sub_cancel_right, dist_eq_norm, norm_sub_rev C A, le_refl]

end Vectors

end PhysicalMemory.TwentyNine
