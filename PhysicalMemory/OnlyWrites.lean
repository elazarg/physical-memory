module

public import PhysicalMemory.Delays
public import PhysicalMemory.PatternProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Replaying final values on a circle or in the plane

Theorem 2 of `notes/RECALL.md`. Only the final register values are observed.
In particular this covers every program consisting entirely of writes.
Reads may also be present if their return values are left unspecified.
-/

@[expose] public section

namespace PhysicalMemory.OnlyWrites

variable {P : Program} {M : World} {f : P.Reg → ℕ}

/-- Each written register must finish with some thread's last write there. -/
def Candidate (P : Program) (r : P.Reg) (v : ℕ) : Prop :=
  (∃ w, P.act w = .write r v ∧ ∀ u, P.IsWrite u r → P.thread u = P.thread w → u ≤ w) ∨
  (v = 0 ∧ ∀ u, ¬ P.IsWrite u r)

theorem candidate (E : Execution P M) {r : P.Reg} {v : ℕ} (hf : E.Final r v) :
    Candidate P r v := by
  rcases hf with ⟨w, hw, hfin, hl⟩ | h
  · refine .inl ⟨w, hw, fun u hu he => le_of_not_gt fun h => (hl u hu).not_gt ?_⟩
    have cmp {p q : M.Line} (hp : p = q) (s : M.clock p) (t : M.clock q)
        (hlt : (s : ℝ) < t) (hs : M.arr p (E.regLine r) s ≠ ⊤) :
        M.arr p (E.regLine r) s < M.arr q (E.regLine r) t := by
      subst q
      exact M.arr_lt hlt hs
    exact cmp (congrArg E.line he.symm) _ _ (E.time_lt w u ⟨he.symm, h⟩) hfin
  · exact .inr h

/-- Spread the issues inside an interval shorter than every positive difference
between delays to the same register. Equal delays are separated by issue order. -/
private theorem times (P : Program) (d : P.Op → P.Reg → ℝ) :
    ∃ t : P.Op → ℝ, StrictMono t ∧
      ∀ i j r, d i r < d j r → t i + d i r < t j + d j r := by
  let S : Set (P.Op × P.Op × P.Reg) := {q | d q.1 q.2.2 < d q.2.1 q.2.2}
  let gap (q : P.Op × P.Op × P.Reg) := d q.2.1 q.2.2 - d q.1 q.2.2
  have pos : ∃ ε : ℝ, 0 < ε ∧ ∀ i j r, d i r < d j r → ε ≤ d j r - d i r := by
    by_cases h : S.Nonempty
    · obtain ⟨q, hq, hm⟩ := S.exists_min_image gap S.toFinite h
      exact ⟨gap q, sub_pos.mpr hq, fun i j r h => hm (i,j,r) h⟩
    · exact ⟨1, one_pos, fun i j r hd => False.elim (h ⟨(i,j,r),hd⟩)⟩
  obtain ⟨ε,hε,hm⟩ := pos
  obtain ⟨t,ht,hu⟩ := exists_strictMono_between (A := P.Op) hε
  exact ⟨t, ht, fun i j r hd => by linarith [(hu i).2, (hu j).1, hm i j r hd]⟩

variable {X : Type} [MetricSpace X] [Nonempty X]

/-- For the given thread positions a, each thread is uniquely farthest
from its own target b. Assign each written cell to its winning thread's
target and issue all operations in one short burst. -/
theorem realize (a b : P.Thread → X)
    (far : ∀ i j, i ≠ j → dist (a i) (b j) < dist (a j) (b j))
    (hf : ∀ r, Candidate P r (f r)) :
    ∃ F : Execution P (World.rest X), ∀ r, F.Final r (f r) := by
  classical
  have place (r : P.Reg) : ∃ y : X,
      (∃ w, P.act w = .write r (f r) ∧ y = b (P.thread w) ∧
        ∀ u, P.IsWrite u r → P.thread u = P.thread w → u ≤ w) ∨
      (f r = 0 ∧ ∀ u, ¬ P.IsWrite u r) := by
    rcases hf r with ⟨w,hw,hl⟩ | h
    · exact ⟨b (P.thread w), .inl ⟨w, hw, rfl, hl⟩⟩
    · exact ⟨Classical.arbitrary X, .inr h⟩
  choose y hy using place
  let d (i : P.Op) (r : P.Reg) := dist (a (P.thread i)) (y r)
  obtain ⟨t,ht,order⟩ := times P d
  let F := Execution.ofTimes (P := P) (Delays.metric X) a y t
    (fun _ _ h => ht h.2) (by
      intro r i j _ _ hne
      change t i + d i r ≠ t j + d j r
      rcases lt_trichotomy (d i r) (d j r) with h | h | h
      · exact (order i j r h).ne
      · rw [h]
        exact fun he => hne (ht.injective (add_right_cancel he))
      · exact (order j i r h).ne')
  refine ⟨F, fun r => ?_⟩
  rcases hy r with ⟨w,hw,hb,hl⟩ | h
  · refine .inl ⟨w, hw, F.lands _ _, fun u hu => (F.land_le _ _ _).2 ?_⟩
    change t u + d u r ≤ t w + d w r
    by_cases he : P.thread u = P.thread w
    · unfold d
      rw [he]
      exact add_le_add_left (ht.monotone (hl u hu he)) _
    · apply (order u w r _).le
      unfold d
      rw [hb]
      exact far _ _ he
  · exact .inr h

private theorem coordinates (T : Type) [Finite T] {l : ℝ} (hl : 0 < l) :
    ∃ t : T → ℝ, Function.Injective t ∧ ∀ i, 0 < t i ∧ t i < l := by
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat T
  obtain ⟨g, hg, hg'⟩ := exists_strictMono_between (A := ℕ) hl
  exact ⟨g ∘ n, hg.injective.comp hn, fun i => hg' (n i)⟩

/-- In the Euclidean plane place the writers on a unit circle and use
their antipodes. The parallelogram law makes each maximum strict. -/
theorem plane_positions (T : Type) [Finite T] :
    ∃ a b : T → EuclideanSpace ℝ (Fin 2),
      ∀ i j, i ≠ j → dist (a i) (b j) < dist (a j) (b j) := by
  obtain ⟨t, hinj, ht⟩ := coordinates T (show (0:ℝ) < 1 from one_pos)
  let a : T → EuclideanSpace ℝ (Fin 2) := fun i => !₂[t i, √(1 - t i ^ 2)]
  have unit (i) : ‖a i‖ ^ 2 = 1 := by
    have h : 0 ≤ 1 - t i ^ 2 := by nlinarith [(ht i).1, (ht i).2]
    simp [a, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.sq_sqrt h]
  refine ⟨a, fun i => -a i, ?_⟩
  intro i j hne
  have h : a i ≠ a j :=
    fun he => hne (hinj (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) he))
  rw [dist_eq_norm, dist_eq_norm, sub_neg_eq_add, sub_neg_eq_add]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have hp := parallelogram_law_with_norm ℝ (a i) (a j)
  have hq := parallelogram_law_with_norm ℝ (a j) (a j)
  rw [sub_self, norm_zero] at hq
  linarith [unit i, unit j, pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2]

/-- Every vector of final values possible in a world is possible in the plane. -/
theorem plane (E : Execution P M) (hf : ∀ r, E.Final r (f r)) :
    ∃ F : Execution P (World.rest (EuclideanSpace ℝ (Fin 2))), ∀ r, F.Final r (f r) := by
  obtain ⟨a, b, far⟩ := plane_positions P.Thread
  exact realize a b far (fun r => candidate E (hf r))

/-- With the intrinsic distance on a circle, the two representatives of
the antipode differ by L. Choose the one that gives the shorter arc. -/
private theorem antipode {L : ℝ} (hL : 0 < L) {s t : ℝ}
    (hs : 0 < s ∧ s < L/2) (ht : 0 < t ∧ t < L/2) (hne : s ≠ t) :
    dist (s : AddCircle L) ((t + L/2 : ℝ) : AddCircle L) <
      dist (t : AddCircle L) ((t + L/2 : ℝ) : AddCircle L) := by
  rw [dist_comm (t : AddCircle L), dist_eq_norm, dist_eq_norm,
    ← AddCircle.coe_sub, ← AddCircle.coe_sub, add_sub_cancel_left, AddCircle.norm_half_period_eq,
    abs_of_pos hL]
  have short (x : ℝ) (hx : - (L/2) < x ∧ x < L/2) : ‖(x : AddCircle L)‖ < L/2 := by
    have h := abs_lt.mpr hx
    rw [(AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr (by rw [abs_of_pos hL]; exact h.le)]
    exact h
  rcases lt_or_gt_of_ne hne with h | h
  · rw [← AddCircle.coe_add_period L (s - (t + L/2))]
    exact short _ ⟨by linarith, by linarith⟩
  · exact short _ ⟨by linarith, by linarith⟩

/-- The same final values also occur at rest on a circle of any positive circumference. -/
theorem circle (L : ℝ) [hL : Fact (0 < L)] (E : Execution P M) (hf : ∀ r, E.Final r (f r)) :
    ∃ F : Execution P (World.rest (AddCircle L)), ∀ r, F.Final r (f r) := by
  obtain ⟨t, hinj, ht⟩ := coordinates P.Thread (half_pos hL.out)
  exact realize (fun i => (t i : AddCircle L)) (fun i => ((t i + L/2 : ℝ) : AddCircle L))
    (fun i j h => antipode hL.out (ht i) (ht j) (hinj.ne h)) (fun r => candidate E (hf r))

end PhysicalMemory.OnlyWrites
