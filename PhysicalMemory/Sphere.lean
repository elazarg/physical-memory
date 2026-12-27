module

public import PhysicalMemory.Subsets
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# A sphere and a plane

Proposition 7.4 of the memory paper: a program with 38 operations and an outcome that is possible on every round
sphere, with everything at rest, and not in the plane.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-! ### The program -/

/-- The pairs `i < j` of the numbers `0, 1, 2, 3`. -/
abbrev Pair := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- The pair of the numbers `i < j` that remain if `l` is left out, where `i` and `j` are counted without `l`. -/
def Pair.without (l : Fin 4) (i j : Fin 3) (h : i < j) : Pair :=
  ⟨(l.succAbove i, l.succAbove j), Fin.strictMono_succAbove l h⟩

/-- A number for every operation of the program below, which increases along every thread. -/
def spherePlaneIndex : Fin 4 ⊕ ((Pair × Fin 3) ⊕ (Fin 4 × Fin 4)) → ℕ :=
  Sum.elim (fun i => i) (Sum.elim (fun o => 4 + 3 * (4 * o.1.1.1 + o.1.1.2) + o.2) fun o => 100 + 4 * o.1 + o.2)

theorem spherePlaneIndex_injective : Function.Injective spherePlaneIndex := by
  rintro (i | ⟨⟨⟨i, j⟩, h⟩, n⟩ | ⟨l, n⟩) (i' | ⟨⟨⟨i', j'⟩, h'⟩, n'⟩ | ⟨l', n'⟩) h <;>
    simp only [spherePlaneIndex, Sum.elim_inl, Sum.elim_inr] at h <;>
    first
      | (exfalso; omega)
      | (simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq]; omega)

/-- The registers `x i` and `y p`. The threads `writer i` write the `x i`, the thread `pair p` for `p = (i, j)` runs
`read (x i); read (x j); write (y p) 1`, and the thread `triple l` reads the three `y p` for the pairs `p` without `l`,
and then `x l`. Operations are pairs of a thread and a position in it. -/
def spherePlane : Program where
  Thread := Fin 4 ⊕ (Pair ⊕ Fin 4)
  Reg := Fin 4 ⊕ Pair
  Op := Fin 4 ⊕ ((Pair × Fin 3) ⊕ (Fin 4 × Fin 4))
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := LinearOrder.lift' spherePlaneIndex spherePlaneIndex_injective
  thread := Sum.map id (Sum.map Prod.fst Prod.fst)
  act := Sum.elim (fun i => .write (.inl i) 1) (Sum.elim
    (fun o => ![.read (.inl o.1.1.1), .read (.inl o.1.1.2), .write (.inr o.1) 1] o.2)
    fun o => ![.read (.inr (.without o.1 0 1 (by decide))), .read (.inr (.without o.1 0 2 (by decide))),
      .read (.inr (.without o.1 1 2 (by decide))), .read (.inl o.1)] o.2)

/-- The last read of every thread `triple l` returns `0`, and all other reads return `1`. -/
def spherePlaneOutcome : spherePlane.Op → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun o => if o.2 = 3 then 0 else 1)

theorem card_spherePlane : Nat.card spherePlane.Op = 38 := by
  change Nat.card (Fin 4 ⊕ ((Pair × Fin 3) ⊕ (Fin 4 × Fin 4))) = 38
  rw [Nat.card_eq_fintype_card]
  rfl

/-! ### The sphere -/

/-- The sphere of radius `R`, with the length of the shortest arc as distance. -/
def RoundSphere (_ : Ioi (0 : ℝ)) : Type := {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}

variable {R : Ioi (0 : ℝ)}

theorem RoundSphere.ne_zero (v : RoundSphere R) : v.1 ≠ 0 := fun h => by
  have := v.2; rw [h, norm_zero] at this; exact zero_ne_one this

noncomputable instance : MetricSpace (RoundSphere R) where
  dist v w := R * InnerProductGeometry.angle v.1 w.1
  dist_self v := by rw [InnerProductGeometry.angle_self v.ne_zero, mul_zero]
  dist_comm v w := by rw [InnerProductGeometry.angle_comm]
  dist_triangle v w u := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (InnerProductGeometry.angle_le_angle_add_angle _ _ _) R.2.le
  eq_of_dist_eq_zero {v w} h := by
    have h1 : InnerProductGeometry.angle v.1 w.1 = 0 := (mul_eq_zero.1 h).resolve_left R.2.ne'
    refine Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) v.2 w.2).1 ?_)
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one v.2 w.2, h1, Real.cos_zero]

theorem RoundSphere.dist_eq (v w : RoundSphere R) : dist v w = R * Real.arccos (inner ℝ v.1 w.1) := by
  change R * InnerProductGeometry.angle v.1 w.1 = _
  rw [InnerProductGeometry.angle, v.2, w.2, mul_one, div_one]

/-- The vertices of a regular tetrahedron. -/
noncomputable def vertex (i : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  (√3)⁻¹ • !₂[![1, 1, -1, -1] i, ![1, -1, 1, -1] i, ![1, -1, -1, 1] i]

theorem inner_vertex (i j : Fin 4) : inner ℝ (vertex i) (vertex j) = if i = j then 1 else -(1 / 3 : ℝ) := by
  have h : (√3)⁻¹ * (√3)⁻¹ = (1 / 3 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold vertex
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, h]
  fin_cases i <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three,
    EuclideanSpace.norm_sq_eq] <;> norm_num

/-! ### Executions among moving bodies -/

section Moving

variable {P : Program} {X : Type} [MetricSpace X] [Nonempty X]

theorem coe_le_coe' {s t : ℝ} : ((⟨s, trivial⟩ : (univ : Set ℝ)) : WithTop (univ : Set ℝ)) ≤
    (⟨t, trivial⟩ : (univ : Set ℝ)) ↔ s ≤ t := WithTop.coe_le_coe

theorem coe_lt_coe' {s t : ℝ} : ((⟨s, trivial⟩ : (univ : Set ℝ)) : WithTop (univ : Set ℝ)) <
    (⟨t, trivial⟩ : (univ : Set ℝ)) ↔ s < t := WithTop.coe_lt_coe

/-- An execution with everything at rest. -/
noncomputable def Execution.atRest (a : P.Thread → X) (b : P.Reg → X) (t : P.Op → ℝ)
    (ht : ∀ o o', P.Before o o' → t o < t o')
    (hb : ∀ r w w', P.IsWrite w r → P.IsWrite w' r → w = w') : Execution P (World.moving X) where
  line k := Body.atRest (a k)
  regLine r := Body.atRest (b r)
  time o := ⟨t o, trivial⟩
  time_lt := ht
  land_ne r w w' hw hw' hne := absurd (hb r w w' hw hw') hne

theorem Execution.known_atRest {a : P.Thread → X} {b : P.Reg → X} {t : P.Op → ℝ} {ht hb} {r : P.Reg} {w i : P.Op} :
    (Execution.atRest a b t ht hb).Known r w i ↔
      t w + dist (a (P.thread w)) (b r) + dist (b r) (a (P.thread i)) ≤ t i := by
  have h1 : (Execution.atRest a b t ht hb).land r w =
      ((⟨t w + dist (a (P.thread w)) (b r), trivial⟩ : (univ : Set ℝ)) : WithTop (univ : Set ℝ)) :=
    congrArg (fun s : (univ : Set ℝ) => (s : WithTop (univ : Set ℝ))) (Subtype.ext (Body.arrive_atRest _ _ _))
  have h2 : ∀ s : ℝ, (Body.atRest (b r)).arrive (Body.atRest (a (P.thread i))) s ≤ t i ↔
      s + dist (b r) (a (P.thread i)) ≤ t i := fun s => by rw [Body.arrive_atRest]
  constructor
  · rintro ⟨ℓ, h3, h4⟩
    rw [h1] at h3
    rw [← WithTop.coe_injective h3] at h4
    exact (h2 _).1 (coe_le_coe'.1 h4)
  · exact fun h => ⟨_, h1, coe_le_coe'.2 ((h2 _).2 h)⟩

/-- An event over `X`, and the relation that a signal from one can arrive at the other, in time or early. -/
def Reach (e f : ℝ × X) : Prop := dist e.2 f.2 ≤ f.1 - e.1

/-- A signal can arrive early. -/
def ReachEarly (e f : ℝ × X) : Prop := dist e.2 f.2 < f.1 - e.1

omit [Nonempty X] in
theorem Reach.trans {e f g : ℝ × X} (h : Reach e f) (h' : Reach f g) : Reach e g := by
  have := dist_triangle e.2 f.2 g.2; unfold Reach at *; linarith

omit [Nonempty X] in
theorem ReachEarly.trans {e f g : ℝ × X} (h : ReachEarly e f) (h' : Reach f g) : ReachEarly e g := by
  have := dist_triangle e.2 f.2 g.2; unfold Reach ReachEarly at *; linarith

omit [Nonempty X] in
theorem Reach.trans_early {e f g : ℝ × X} (h : Reach e f) (h' : ReachEarly f g) : ReachEarly e g := by
  have := dist_triangle e.2 f.2 g.2; unfold Reach ReachEarly at *; linarith

omit [Nonempty X] in
theorem ReachEarly.reach {e f : ℝ × X} (h : ReachEarly e f) : Reach e f := le_of_lt h

omit [Nonempty X] in
theorem Reach.refl (e : ℝ × X) : Reach e e := by unfold Reach; simp

/-- What happens at the body `c` at the time `t`. -/
def Body.at (c : Body X) (t : ℝ) : ℝ × X := (t, c.pos t)

omit [Nonempty X] in
theorem Body.reachEarly_at (c : Body X) {s t : ℝ} (h : s < t) : ReachEarly (c.at s) (c.at t) :=
  (c.slow s t h.ne).trans_eq (abs_of_pos (sub_pos.2 h))

variable (E : Execution P (World.moving X))

/-- The event at which the operation `o` is performed. -/
def Execution.opAt (o : P.Op) : ℝ × X := (show Body X from E.line (P.thread o)).at (E.time o : (univ : Set ℝ))

/-- The event at which the write `w` lands on `r`. -/
noncomputable def Execution.landAt (r : P.Reg) (w : P.Op) : ℝ × X :=
  (show Body X from E.regLine r).at
    ((show Body X from E.line (P.thread w)).arrive (E.regLine r) (E.time w : (univ : Set ℝ)))

variable {E}

theorem Execution.reach_landAt (r : P.Reg) (w : P.Op) : Reach (E.opAt w) (E.landAt r w) :=
  (Body.arrive_le_iff _ _).1 le_rfl

theorem Execution.known_iff_reach {r : P.Reg} {w i : P.Op} : E.Known r w i ↔ Reach (E.landAt r w) (E.opAt i) := by
  refine Iff.trans ?_ (Body.arrive_le_iff _ _)
  constructor
  · rintro ⟨ℓ, h1, h2⟩
    rw [← WithTop.coe_injective h1] at h2
    exact coe_le_coe'.1 h2
  · exact fun h => ⟨_, rfl, coe_le_coe'.2 h⟩

theorem Execution.Strict.reachEarly (hE : E.Strict) {r : P.Reg} {w i : P.Op} (hw : P.IsWrite w r)
    (hi : P.act i = .read r) (h : E.Known r w i) : ReachEarly (E.landAt r w) (E.opAt i) := by
  refine (Body.arrive_lt_iff _ _).1 ?_
  obtain ⟨ℓ, h1, h2⟩ := hE r w i hw hi h
  rw [← WithTop.coe_injective h1] at h2
  exact coe_lt_coe'.1 h2

end Moving

/-! ### The operations of the program -/

namespace SpherePlane

def w (i : Fin 4) : spherePlane.Op := Sum.inl i
def p (q : Pair) (n : Fin 3) : spherePlane.Op := Sum.inr (Sum.inl (q, n))
def z (l n : Fin 4) : spherePlane.Op := Sum.inr (Sum.inr (l, n))

theorem cases (o : spherePlane.Op) : (∃ i, o = w i) ∨ (∃ q n, o = p q n) ∨ ∃ l n, o = z l n := by
  obtain i | ⟨q, n⟩ | ⟨l, n⟩ : Fin 4 ⊕ ((Pair × Fin 3) ⊕ (Fin 4 × Fin 4)) := o
  exacts [.inl ⟨i, rfl⟩, .inr (.inl ⟨q, n, rfl⟩), .inr (.inr ⟨l, n, rfl⟩)]

theorem before_p {q : Pair} {n m : Fin 3} : spherePlane.Before (p q n) (p q m) ↔ n < m := by
  refine (and_iff_right rfl).trans ?_
  change 4 + 3 * (4 * (q.1.1 : ℕ) + q.1.2) + n < 4 + 3 * (4 * (q.1.1 : ℕ) + q.1.2) + m ↔ (n : ℕ) < m
  omega

theorem before_z {l n m : Fin 4} : spherePlane.Before (z l n) (z l m) ↔ n < m := by
  refine (and_iff_right rfl).trans ?_
  change 100 + 4 * (l : ℕ) + n < 100 + 4 * (l : ℕ) + m ↔ (n : ℕ) < m
  omega

/-- Operations of one thread. -/
theorem before_cases {o o' : spherePlane.Op} (h : spherePlane.Before o o') :
    (∃ q n m, o = p q n ∧ o' = p q m ∧ n < m) ∨ ∃ l n m, o = z l n ∧ o' = z l m ∧ n < m := by
  obtain ⟨i, rfl⟩ | ⟨q, n, rfl⟩ | ⟨l, n, rfl⟩ :=
    cases o <;> obtain ⟨i', rfl⟩ | ⟨q', n', rfl⟩ | ⟨l', n', rfl⟩ := cases o' <;>
    have ht := h.1 <;>
    simp only [spherePlane, w, p, z, Sum.map_inl, Sum.map_inr, id, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at ht
  · subst ht; exact absurd h.2 (lt_irrefl _)
  · subst ht; exact .inl ⟨q, n, n', rfl, rfl, before_p.1 h⟩
  · subst ht; exact .inr ⟨l, n, n', rfl, rfl, before_z.1 h⟩

theorem isWrite_x {o : spherePlane.Op} {i : Fin 4} : spherePlane.IsWrite o (.inl i) ↔ o = w i := by
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨j, rfl⟩ | ⟨q, n, rfl⟩ | ⟨l, n, rfl⟩ := cases o
    · have h : Action.write (Sum.inl j : Fin 4 ⊕ Pair) 1 = .write (.inl i) v := h
      simp only [Action.write.injEq, Sum.inl.injEq] at h; rw [h.1]
    · fin_cases n <;> simp [spherePlane, p] at h
    · fin_cases n <;> simp [spherePlane, z] at h
  · rintro rfl; exact ⟨1, rfl⟩

theorem isWrite_y {o : spherePlane.Op} {q : Pair} : spherePlane.IsWrite o (.inr q) ↔ o = p q 2 := by
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨j, rfl⟩ | ⟨q, n, rfl⟩ | ⟨l, n, rfl⟩ := cases o
    · simp [spherePlane, w] at h
    · fin_cases n <;> simp [spherePlane, p] at h
      rw [h.1]; rfl
    · fin_cases n <;> simp [spherePlane, z] at h
  · rintro rfl; exact ⟨1, rfl⟩

theorem write_unique (r : spherePlane.Reg) (o o' : spherePlane.Op) (h : spherePlane.IsWrite o r)
    (h' : spherePlane.IsWrite o' r) : o = o' := by
  obtain i | q : Fin 4 ⊕ Pair := r
  exacts [(isWrite_x.1 h).trans (isWrite_x.1 h').symm, (isWrite_y.1 h).trans (isWrite_y.1 h').symm]

/-! ### The outcome on the sphere -/

noncomputable def v (i : Fin 4) : RoundSphere R := ⟨vertex i, by
  have h := inner_vertex i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h⟩

instance : Nonempty (RoundSphere R) := ⟨v 0⟩

/-- The point opposite to a vertex. -/
noncomputable def opposite (i : Fin 4) : RoundSphere R := ⟨-vertex i, by rw [norm_neg]; exact (v (R := R) i).2⟩

theorem inner_mid (i j k : Fin 4) (h : i < j) : inner ℝ (vertex k) ((√3 / 2) • (vertex i + vertex j)) =
    if k = i ∨ k = j then √3 / 3 else -(√3 / 3) := by
  rw [real_inner_smul_right, inner_add_right, inner_vertex, inner_vertex]
  by_cases h1 : k = i
  · rw [ite_eq_left h1, ite_eq_right (h1 ▸ h.ne), ite_eq_left (.inl h1)]; ring
  · by_cases h2 : k = j
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (.inr h2)]; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.2 ⟨h1, h2⟩)]; ring

/-- The midpoint of two vertices. -/
noncomputable def mid (q : Pair) : RoundSphere R := ⟨(√3 / 2) • (vertex q.1.1 + vertex q.1.2), by
  have h : inner ℝ ((√3 / 2) • (vertex q.1.1 + vertex q.1.2)) ((√3 / 2) • (vertex q.1.1 + vertex q.1.2)) = (1 : ℝ) := by
    rw [real_inner_smul_left, inner_add_left, inner_mid _ _ _ q.2, inner_mid _ _ _ q.2, ite_eq_left (.inl rfl),
      ite_eq_left (.inr rfl)]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    linear_combination this / 3
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h⟩

/-- The distance from a vertex to a midpoint next to it, on the sphere with radius one. -/
noncomputable def arc : ℝ := Real.arccos (√3 / 3)

theorem arc_lt : 2 * arc < Real.pi := by
  have : arc < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 (by positivity)
  linarith

theorem dist_v_mid {i : Fin 4} {q : Pair} (h : i = q.1.1 ∨ i = q.1.2) :
    dist (v i : RoundSphere R) (mid q) = R * arc := by
  rw [RoundSphere.dist_eq]; change _ * Real.arccos (inner ℝ (vertex i) _) = _
  rw [mid, inner_mid _ _ _ q.2, ite_eq_left h]; rfl

theorem dist_mid_opposite {l : Fin 4} {q : Pair} (h : ¬ (l = q.1.1 ∨ l = q.1.2)) :
    dist (mid q : RoundSphere R) (opposite l) = R * arc := by
  rw [dist_comm, RoundSphere.dist_eq]; change _ * Real.arccos (inner ℝ (-vertex l) _) = _
  rw [mid, inner_neg_left, inner_mid _ _ _ q.2, ite_eq_right h, neg_neg]; rfl

theorem dist_v_opposite (l : Fin 4) : dist (v l : RoundSphere R) (opposite l) = R * Real.pi := by
  rw [RoundSphere.dist_eq]; change _ * Real.arccos (inner ℝ (vertex l) (-vertex l)) = _
  rw [inner_neg_right, inner_vertex, ite_eq_left rfl, Real.arccos_neg_one]

theorem not_mem_without (l : Fin 4) (i j : Fin 3) (h : i < j) :
    ¬ (l = (Pair.without l i j h).1.1 ∨ l = (Pair.without l i j h).1.2) :=
  not_or.2 ⟨(l.succAbove_ne i).symm, (l.succAbove_ne j).symm⟩

/-- Proposition 7.4, the first part. All threads and registers are at rest. -/
theorem possible_sphere (R : Ioi (0 : ℝ)) : ∃ E : Execution spherePlane (World.moving (RoundSphere R)),
    (∀ k, ∃ x, E.line k = Body.atRest x) ∧ (∀ r, ∃ x, E.regLine r = Body.atRest x) ∧
      E.Produces spherePlaneOutcome := by
  have hR : (0 : ℝ) < R := R.2
  let ε : ℝ := (Real.pi - 2 * arc) / 8
  have hε : 0 < ε := div_pos (sub_pos.2 arc_lt) (by norm_num)
  have hε' : 2 * arc + 8 * ε = Real.pi := by simp only [ε]; ring
  have hRε : 0 < R * ε := mul_pos hR hε
  let t : spherePlane.Op → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun o => R * arc + (o.2 + 1) * (R * ε))
    fun o => 2 * (R * arc) + (o.2 + 4) * (R * ε))
  have ht : ∀ o o', spherePlane.Before o o' → t o < t o' := by
    intro o o' h
    rcases before_cases h with ⟨q, n, m, rfl, rfl, hnm⟩ | ⟨l, n, m, rfl, rfl, hnm⟩
    · change R * arc + ((n : ℕ) + 1) * (R * ε) < R * arc + ((m : ℕ) + 1) * (R * ε)
      have h' : ((n : ℕ) : ℝ) < (m : ℕ) := Nat.cast_lt.2 hnm
      nlinarith
    · change 2 * (R * arc) + ((n : ℕ) + 4) * (R * ε) < 2 * (R * arc) + ((m : ℕ) + 4) * (R * ε)
      have h' : ((n : ℕ) : ℝ) < (m : ℕ) := Nat.cast_lt.2 hnm
      nlinarith
  let a : spherePlane.Thread → RoundSphere R := Sum.elim v (Sum.elim mid opposite)
  let b : spherePlane.Reg → RoundSphere R := Sum.elim v mid
  let E := Execution.atRest a b t ht write_unique
  have hx : ∀ (q : Pair) (n : Fin 3) (i : Fin 4), (i = q.1.1 ∨ i = q.1.2) → E.Known (.inl i) (w i) (p q n) := by
    intro q n i hi
    refine Execution.known_atRest.2 ?_
    change 0 + dist (v i : RoundSphere R) (v i) + dist (v i : RoundSphere R) (mid q) ≤
      R * arc + ((n : ℕ) + 1) * (R * ε)
    rw [dist_self, dist_v_mid hi]
    have := mul_pos (Nat.cast_add_one_pos (α := ℝ) (n : ℕ)) hRε
    linarith
  have hy : ∀ (l n : Fin 4) (q : Pair), ¬ (l = q.1.1 ∨ l = q.1.2) → E.Known (.inr q) (p q 2) (z l n) := by
    intro l n q hq
    refine Execution.known_atRest.2 ?_
    change R * arc + (((2 : Fin 3) : ℕ) + 1) * (R * ε) + dist (mid q : RoundSphere R) (mid q) +
      dist (mid q : RoundSphere R) (opposite l) ≤ 2 * (R * arc) + ((n : ℕ) + 4) * (R * ε)
    rw [dist_self, dist_mid_opposite hq]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n : ℕ)) hRε.le
    norm_num
    linarith
  have hz : ∀ l, ¬ E.Known (.inl l) (w l) (z l 3) := by
    intro l h
    have h := Execution.known_atRest.1 h
    change 0 + dist (v l : RoundSphere R) (v l) + dist (v l : RoundSphere R) (opposite l) ≤
      2 * (R * arc) + (((3 : Fin 4) : ℕ) + 4) * (R * ε) at h
    rw [dist_self, dist_v_opposite, ← hε'] at h
    norm_num at h
    linarith
  have h1 : ∀ i j, E.Known (.inl i) (w i) j → E.Returns (.inl i) j 1 := fun i j h =>
    Execution.returns_of_unique (w := w i) rfl (fun _ h' => isWrite_x.1 h') h
  have h2 : ∀ q j, E.Known (.inr q) (p q 2) j → E.Returns (.inr q) j 1 := fun q j h =>
    Execution.returns_of_unique (w := p q 2) rfl (fun _ h' => isWrite_y.1 h') h
  refine ⟨E, fun k => ⟨_, rfl⟩, fun r => ⟨_, rfl⟩, fun o r ho => ?_⟩
  obtain ⟨i, rfl⟩ | ⟨q, n, rfl⟩ | ⟨l, n, rfl⟩ := cases o
  · exact absurd ho (by simp [spherePlane, w])
  · fin_cases n
    · cases (Action.read.inj ho : Sum.inl q.1.1 = r); exact h1 _ _ (hx q 0 _ (.inl rfl))
    · cases (Action.read.inj ho : Sum.inl q.1.2 = r); exact h1 _ _ (hx q 1 _ (.inr rfl))
    · exact absurd ho (by simp [spherePlane, p])
  · fin_cases n
    · cases (Action.read.inj ho : Sum.inr _ = r); exact h2 _ _ (hy l 0 _ (not_mem_without l _ _ _))
    · cases (Action.read.inj ho : Sum.inr _ = r); exact h2 _ _ (hy l 1 _ (not_mem_without l _ _ _))
    · cases (Action.read.inj ho : Sum.inr _ = r); exact h2 _ _ (hy l 2 _ (not_mem_without l _ _ _))
    · cases (Action.read.inj ho : Sum.inl l = r)
      refine .inr ⟨fun o ho hb => ?_, .inr ⟨rfl, fun o ho => ?_⟩⟩
      · cases isWrite_x.1 ho; exact absurd hb.1 Sum.inl_ne_inr
      · cases isWrite_x.1 ho; exact hz l

/-! ### The order of the subsets -/

/-- The names of the 14 subsets: one element, two elements, or all but one. -/
abbrev Name := Fin 4 ⊕ (Pair ⊕ Fin 4)

def Name.set : Name → Finset (Fin 4) := Sum.elim (fun l => {l}) (Sum.elim (fun q => {q.1.1, q.1.2}) fun l => {l}ᶜ)

theorem Name.exists_set : ∀ S : Finset (Fin 4), S.Nonempty ∧ S ≠ Finset.univ → ∃ k : Name, k.set = S := by decide

theorem Name.set_injective : Function.Injective Name.set := by
  have : ∀ k k' : Name, k.set = k'.set → k = k' := by decide
  exact fun k k' => this k k'

variable {X : Type} [MetricSpace X] [Nonempty X]

/-- If the outcome is possible, the subsets occur over `X`. -/
theorem occursOver_of_possible (h : Possible (World.moving X) spherePlane spherePlaneOutcome) :
    OccursOver X fun S T : Middle 4 => S.1 ⊂ T.1 := by
  obtain ⟨E, hS, hE⟩ := exists_strict h
  -- a read of `1` knows the write
  have h1 : ∀ {r j o}, spherePlane.act j = .read r → spherePlaneOutcome j = 1 → spherePlane.IsWrite o r →
      ¬ spherePlane.Before o j → ReachEarly (E.landAt r o) (E.opAt j) := by
    intro r j o hj hv ho hb
    have h2 := hE j r hj
    rw [hv] at h2
    obtain ⟨o', ho', h3⟩ := h2.exists_write one_ne_zero
    obtain rfl := write_unique r o' o ⟨_, ho'⟩ ho
    exact hS.reachEarly ho hj (h3.resolve_left hb)
  have h2 : ∀ {q : Pair} {n m : Fin 3}, n < m → ReachEarly (E.opAt (p q n)) (E.opAt (p q m)) := fun h =>
    Body.reachEarly_at _ (E.time_lt _ _ (before_p.2 h))
  have h3 : ∀ {l n m : Fin 4}, n < m → ReachEarly (E.opAt (z l n)) (E.opAt (z l m)) := fun h =>
    Body.reachEarly_at _ (E.time_lt _ _ (before_z.2 h))
  let e : Name → ℝ × X := Sum.elim (fun l => E.landAt (.inl l) (w l))
    (Sum.elim (fun q => E.opAt (p q 2)) fun l => E.opAt (z l 3))
  have hxy : ∀ (l : Fin 4) (q : Pair), (l = q.1.1 ∨ l = q.1.2) → ReachEarly (e (.inl l)) (e (.inr (.inl q))) := by
    rintro l q (rfl | rfl)
    · exact (h1 (j := p q 0) rfl rfl (isWrite_x.2 rfl) fun h => Sum.inl_ne_inr h.1).trans (h2 (by decide)).reach
    · exact (h1 (j := p q 1) rfl rfl (isWrite_x.2 rfl) fun h => Sum.inl_ne_inr h.1).trans (h2 (by decide)).reach
  have hyz : ∀ (q : Pair) (l : Fin 4), ¬ (l = q.1.1 ∨ l = q.1.2) →
      ReachEarly (e (.inr (.inl q))) (e (.inr (.inr l))) := by
    intro q l hq
    have h4 : ∃ n : Fin 4, n < 3 ∧ spherePlane.act (z l n) = .read (.inr q) ∧ spherePlaneOutcome (z l n) = 1 := by
      have : ∀ (q : Pair) (l : Fin 4), ¬ (l = q.1.1 ∨ l = q.1.2) → q = .without l 0 1 (by decide) ∨
        q = .without l 0 2 (by decide) ∨ q = .without l 1 2 (by decide) := by decide
      rcases this q l hq with rfl | rfl | rfl
      exacts [⟨0, by decide, rfl, rfl⟩, ⟨1, by decide, rfl, rfl⟩, ⟨2, by decide, rfl, rfl⟩]
    obtain ⟨n, hn, hr, hv⟩ := h4
    exact ((E.reach_landAt (.inr q) (p q 2)).trans_early (h1 hr hv (isWrite_y.2 rfl) fun h =>
      Sum.inl_ne_inr (Sum.inr_injective h.1))).trans (h3 hn).reach
  have hlt : ∀ k k' : Name, k.set ⊂ k'.set → ReachEarly (e k) (e k') := by
    have d1 : ∀ l l' : Fin 4, ¬ ({l} : Finset (Fin 4)) ⊂ {l'} := by decide
    have d2 : ∀ (l : Fin 4) (q : Pair), ({l} : Finset (Fin 4)) ⊂ {q.1.1, q.1.2} → l = q.1.1 ∨ l = q.1.2 := by decide
    have d3 : ∀ l l' : Fin 4, ({l} : Finset (Fin 4)) ⊂ {l'}ᶜ →
      ∃ q : Pair, (l = q.1.1 ∨ l = q.1.2) ∧ ¬ (l' = q.1.1 ∨ l' = q.1.2) := by decide
    have d4 : ∀ (q : Pair) (l : Fin 4), ¬ ({q.1.1, q.1.2} : Finset (Fin 4)) ⊂ {l} := by decide
    have d5 : ∀ q q' : Pair, ¬ ({q.1.1, q.1.2} : Finset (Fin 4)) ⊂ {q'.1.1, q'.1.2} := by decide
    have d6 : ∀ (q : Pair) (l : Fin 4), ({q.1.1, q.1.2} : Finset (Fin 4)) ⊂ {l}ᶜ →
      ¬ (l = q.1.1 ∨ l = q.1.2) := by decide
    have d7 : ∀ l l' : Fin 4, ¬ ({l}ᶜ : Finset (Fin 4)) ⊂ {l'} := by decide
    have d8 : ∀ (l : Fin 4) (q : Pair), ¬ ({l}ᶜ : Finset (Fin 4)) ⊂ {q.1.1, q.1.2} := by decide
    have d9 : ∀ l l' : Fin 4, ¬ ({l}ᶜ : Finset (Fin 4)) ⊂ {l'}ᶜ := by decide
    rintro (l | q | l) (l' | q' | l') h
    · exact absurd h (d1 l l')
    · exact hxy l q' (d2 l q' h)
    · obtain ⟨q, h5, h6⟩ := d3 l l' h
      exact (hxy l q h5).trans (hyz q l' h6).reach
    · exact absurd h (d4 q l')
    · exact absurd h (d5 q q')
    · exact hyz q l' (d6 q l' h)
    · exact absurd h (d7 l l')
    · exact absurd h (d8 l q')
    · exact absurd h (d9 l l')
  have hle : ∀ k k' : Name, k.set ⊆ k'.set → Reach (e k) (e k') := fun k k' h => by
    by_cases hk : k = k'
    · exact hk ▸ Reach.refl _
    · exact (hlt k k' (lt_of_le_of_ne h fun h => hk (Name.set_injective h))).reach
  -- the last read of `x l` returns `0`
  have hz : ∀ l, ¬ Reach (e (.inl l)) (e (.inr (.inr l))) := by
    intro l h
    have h5 : E.Known (.inl l) (w l) (z l 3) := Execution.known_iff_reach.2 h
    rcases hE (z l 3) (.inl l) rfl with ⟨o, ho, -⟩ | ⟨-, ⟨o, ho, -⟩ | ⟨-, hn⟩⟩
    · cases isWrite_x.1 ⟨_, ho⟩; exact absurd (Action.write.inj ho).2 one_ne_zero
    · cases isWrite_x.1 ⟨_, ho⟩; exact absurd (Action.write.inj ho).2 one_ne_zero
    · exact hn _ (isWrite_x.2 rfl) h5
  have hnot : ∀ k k' : Name, ¬ k.set ⊆ k'.set → ¬ Reach (e k) (e k') := by
    intro k k' h h'
    obtain ⟨l, hl, hl'⟩ := Finset.not_subset.1 h
    refine hz l (((hle (.inl l) k (Finset.singleton_subset_iff.2 hl)).trans h').trans (hle k' (.inr (.inr l)) ?_))
    exact fun m hm => Finset.mem_compl.2 (by rw [Finset.mem_singleton]; rintro rfl; exact hl' hm)
  choose k hk using fun S : Middle 4 => Name.exists_set S.1 S.2
  refine ⟨fun S => (e (k S)).1, fun S => (e (k S)).2, fun S T h => hlt _ _ (by rw [hk, hk]; exact h),
    fun S T hne h h' => ?_⟩
  have h5 : ¬ S.1 ⊆ T.1 := fun h'' => h (lt_of_le_of_ne h'' fun h => hne (Subtype.ext h))
  have h6 : ¬ T.1 ⊆ S.1 := fun h'' => h' (lt_of_le_of_ne h'' fun h => hne (Subtype.ext h.symm))
  have h7 := not_le.1 (hnot (k S) (k T) (by rw [hk, hk]; exact h5))
  have h8 := not_le.1 (hnot (k T) (k S) (by rw [hk, hk]; exact h6))
  rw [dist_comm] at h8
  exact abs_lt.2 ⟨by linarith, h7⟩

/-- Proposition 7.4, the second part. -/
theorem not_possible_plane :
    ¬ Possible (World.moving (EuclideanSpace ℝ (Fin 2))) spherePlane spherePlaneOutcome := fun h =>
  not_occursOver_euclidean two_pos (occursOver_of_possible h)

end SpherePlane

end PhysicalMemory
