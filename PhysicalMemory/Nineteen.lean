module

public import PhysicalMemory.NineteenProgram
public import PhysicalMemory.Quadrilateral

/-!
# Nineteen operations exclude spaces satisfying the quadrilateral inequality

Theorem 2 of `notes/MINIMAL.md`. Nine strict inequalities follow from
the read values, with no additional observations of landing order.
The certificate from `checks/minimal_check.py` combines these with
triangle and quadrilateral inequalities to give a contradiction.
-/

@[expose] public section

namespace PhysicalMemory.Nineteen

open Action

/-- Slacks of the nine loops in the order of `RING_LOOPS`. -/
structure Slacks {X : Type} [MetricSpace X] (A B C x y z : X) : Prop where
  s₀ : 0 < dist A x + dist B x - (dist A y + dist B y)
  s₁ : 0 < dist A z + dist C x - (dist A x + 2 * dist A y + dist C z)
  s₂ : 0 < dist A z + dist B x - (dist A y + dist B y + dist C x + dist C z)
  s₃ : 0 < dist A y + dist C y - (dist A x + dist C x)
  s₄ : 0 < dist B x + 2 * dist C y - (dist B z + dist C x + dist C z)
  s₅ : 0 < dist A z + 2 * dist C y - (dist A x + 2 * dist B z + dist C x + dist C z)
  s₆ : 0 < dist A z + dist B x + dist C y -
    (dist A x + dist B y + 2 * dist B z + 2 * dist C x + dist C z)
  s₇ : 0 < dist B x + dist C y - (dist A x + dist A y + dist B z + dist C z)
  s₈ : 0 < dist A y + dist B x + dist C y - (dist A x + dist B z + 2 * dist C x + dist C z)

variable {X : Type} [MetricSpace X] [Nonempty X]
  {E : Execution program (Delays.metric X).world}

/-- A unique tag from another thread rules out forwarding. Its write
landed at least as late as each known write and every earlier local write. -/
private theorem seen (r : Fin 3) (w i : Fin 19) (v : ℕ)
    (h : E.Returns r i v) (hv : v ≠ 0) (hn : ¬ program.Before w i)
    (hu : ∀ j, program.act j = write r v → j = w) : E.Known r w i ∧
    ∀ u, program.IsWrite u r → program.Before u i ∨ E.Known r u i → E.landing r u ≤ E.landing r w := by
  rcases h with ⟨j, hj, hb, -⟩ | ⟨ho, ⟨j, hj, hk, hl⟩ | ⟨h0, -⟩⟩
  · exact False.elim (hn (hu _ hj ▸ hb))
  · obtain rfl := hu _ hj
    exact ⟨hk, fun u h' hb => (E.land_le _ _ _).1 (hl _ h' (hb.elim (ho _ h') id))⟩
  · exact False.elim (hv h0)

private theorem miss_x (h : E.Returns 0 10 0) : ¬ E.Known 0 0 10 := by
  have hw : ∀ j, program.act j ≠ write 0 0 := by
    intro j hj
    fin_cases j <;> cases hj
  rcases h with ⟨j, hj, -⟩ | ⟨-, ⟨j, hj, -⟩ | ⟨-, hm⟩⟩
  exacts [False.elim (hw _ hj), False.elim (hw _ hj), hm 0 ⟨1, rfl⟩]

set_option maxHeartbeats 1200000 in
/-- Each strict comparison comes from following a loop of dependencies
between the three threads. -/
theorem necessary (hr : E.Produces values) :
    Slacks (X := X) (E.line 0) (E.line 1) (E.line 2) (E.regLine 0) (E.regLine 1) (E.regLine 2) := by
  let A : X := E.line 0
  let B : X := E.line 1
  let C : X := E.line 2
  let x : X := E.regLine 0
  let y : X := E.regLine 1
  let z : X := E.regLine 2
  have g (i j : Fin 19) (h : program.Before i j) : E.issue i < E.issue j := E.time_lt i j h
  obtain ⟨a₄, l₄⟩ := seen 1 13 3 2 (hr 3 1 rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)
  obtain ⟨a₆, l₆⟩ := seen 0 17 5 3 (hr 5 0 rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)
  obtain ⟨_, l₇⟩ := seen 1 13 6 2 (hr 6 1 rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)
  have b₁ := (seen 2 15 7 1 (hr 7 2 rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)).1
  have b₃ := (seen 1 13 9 2 (hr 9 1 rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)).1
  have b₄ := miss_x (hr 10 0 rfl)
  have b₅ := (seen 2 18 11 3 (hr 11 2 rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)).1
  obtain ⟨_, l'₆⟩ := seen 2 1 12 4 (hr 12 2 rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)
  have c₄ := (seen 0 0 16 1 (hr 16 0 rfl) (by decide) (by unfold Program.Before; decide)
    (by intro j hj; fin_cases j <;> first | rfl | cases hj)).1
  -- A's two hits order the first two writes on y and the last two on x.
  have ly := l₄ 2 ⟨1, rfl⟩ (.inl ⟨rfl, by decide⟩)
  have lx := l₆ 4 ⟨2, rfl⟩ (.inl ⟨rfl, by decide⟩)
  -- B sees z = 3 and then z = 4. The write of 3 remains known at the second read.
  have lz := l'₆ 18 ⟨3, rfl⟩ (.inr (by
    rw [E.known_iff] at b₅ ⊢
    exact b₅.trans (g 11 12 ⟨rfl, by decide⟩).le))
  have lz' := l'₆ 8 ⟨2, rfl⟩ (.inl ⟨rfl, by decide⟩)
  -- A still reads y = 2 and must miss C's later write.
  have a₇ : ¬ E.Known 1 14 6 := fun hk =>
    (add_lt_add_left (g 13 14 ⟨rfl, by decide⟩) (dist C y)).not_ge (l₇ 14 ⟨3, rfl⟩ (.inr hk))
  rw [E.known_iff] at a₄ a₆ a₇ b₁ b₃ b₄ c₄
  change E.issue 2 + dist A y ≤ E.issue 13 + dist C y at ly
  change E.issue 4 + dist A x ≤ E.issue 17 + dist C x at lx
  change E.issue 18 + dist C z ≤ E.issue 1 + dist A z at lz
  change E.issue 8 + dist B z ≤ E.issue 1 + dist A z at lz'
  change E.issue 13 + dist C y + dist y A ≤ E.issue 3 at a₄
  change E.issue 17 + dist C x + dist x A ≤ E.issue 5 at a₆
  change ¬ E.issue 14 + dist C y + dist y A ≤ E.issue 6 at a₇
  change E.issue 15 + dist C z + dist z B ≤ E.issue 7 at b₁
  change E.issue 13 + dist C y + dist y B ≤ E.issue 9 at b₃
  change ¬ E.issue 0 + dist A x + dist x B ≤ E.issue 10 at b₄
  change E.issue 0 + dist A x + dist x C ≤ E.issue 16 at c₄
  rw [dist_comm y A] at a₄ a₇
  rw [dist_comm x A] at a₆
  rw [dist_comm z B] at b₁
  rw [dist_comm y B] at b₃
  rw [dist_comm x B] at b₄
  rw [dist_comm x C] at c₄
  change Slacks A B C x y z
  constructor
  · linarith only [ly, b₃, b₄, g 0 2 ⟨rfl, by decide⟩, g 9 10 ⟨rfl, by decide⟩]
  · linarith only [ly, a₄, lx, lz, g 1 2 ⟨rfl, by decide⟩, g 3 4 ⟨rfl, by decide⟩,
      g 17 18 ⟨rfl, by decide⟩]
  · linarith only [ly, b₃, b₄, c₄, lz, g 1 2 ⟨rfl, by decide⟩, g 9 10 ⟨rfl, by decide⟩,
      g 16 18 ⟨rfl, by decide⟩]
  · linarith only [a₆, a₇, g 5 6 ⟨rfl, by decide⟩, g 14 17 ⟨rfl, by decide⟩]
  · linarith only [ly, a₆, a₇, b₁, b₄, g 0 2 ⟨rfl, by decide⟩, g 13 17 ⟨rfl, by decide⟩,
      g 5 6 ⟨rfl, by decide⟩, g 14 15 ⟨rfl, by decide⟩, g 7 10 ⟨rfl, by decide⟩]
  · linarith only [ly, a₆, a₇, b₁, lz', g 1 2 ⟨rfl, by decide⟩, g 13 17 ⟨rfl, by decide⟩,
      g 5 6 ⟨rfl, by decide⟩, g 14 15 ⟨rfl, by decide⟩, g 7 8 ⟨rfl, by decide⟩]
  · linarith only [ly, b₃, b₄, c₄, a₆, a₇, b₁, lz', g 1 2 ⟨rfl, by decide⟩, g 9 10 ⟨rfl, by decide⟩,
      g 16 17 ⟨rfl, by decide⟩, g 5 6 ⟨rfl, by decide⟩, g 14 15 ⟨rfl, by decide⟩, g 7 8 ⟨rfl, by decide⟩]
  · linarith only [ly, a₄, lx, a₆, a₇, b₁, b₄, g 0 2 ⟨rfl, by decide⟩, g 3 4 ⟨rfl, by decide⟩,
      g 5 6 ⟨rfl, by decide⟩, g 14 15 ⟨rfl, by decide⟩, g 7 10 ⟨rfl, by decide⟩]
  · linarith only [a₆, a₇, b₁, b₄, c₄, g 5 6 ⟨rfl, by decide⟩, g 14 15 ⟨rfl, by decide⟩,
      g 7 10 ⟨rfl, by decide⟩, g 16 17 ⟨rfl, by decide⟩]

set_option maxHeartbeats 1000000 in
omit [Nonempty X] in
/-- The eighteen products of loop and triangle slacks, grouped by common
factors. Adding the four quadrilateral slacks makes the sum identically zero. -/
theorem Slacks.contradiction {A B C x y z : X} (h : Slacks A B C x y z)
    (hq : Quadrilateral X) : False := by
  have tri (p q r : X) : 0 ≤ dist p q + dist q r - dist p r :=
    sub_nonneg.mpr (dist_triangle p q r)
  have p₀ := mul_pos h.s₀ (add_pos_of_pos_of_nonneg h.s₁ (tri A x z))
  have p₂ := mul_pos h.s₂ (add_pos_of_pos_of_nonneg h.s₃
    (add_nonneg (add_nonneg (tri A x C) (tri C A y)) (add_nonneg (tri y B z) (tri C z y))))
  have p₄ := mul_nonneg h.s₄.le (tri x C z)
  have p₅ := mul_nonneg h.s₅.le (tri B z x)
  have p₆ := mul_pos h.s₆ (add_pos_of_pos_of_nonneg (add_pos h.s₃ h.s₇) (tri x A z))
  have p₃ := mul_pos h.s₃ (add_pos_of_pos_of_nonneg h.s₁
    (add_nonneg (add_nonneg (tri A y B) (tri A B z)) (add_nonneg (tri A x C) (tri A C z))))
  have p₈ := mul_nonneg h.s₈.le (tri A x z)
  have products := add_pos_of_pos_of_nonneg (add_pos (add_pos p₀ p₂) (add_pos p₆ p₃))
    (add_nonneg (add_nonneg p₄ p₅) p₈)
  have quads := add_nonneg
    (add_nonneg (sub_nonneg.mpr (hq A x C y)) (sub_nonneg.mpr (hq A y z C)))
    (add_nonneg (sub_nonneg.mpr (hq B y x C)) (sub_nonneg.mpr (hq B z C y)))
  have hs := add_pos_of_pos_of_nonneg products quads
  simp only [dist_comm x A, dist_comm x C, dist_comm y B, dist_comm z y, dist_comm z x,
    dist_comm C A, dist_comm y C, dist_comm z C, dist_comm y x] at hs
  exact hs.ne' (by ring)

theorem impossible (hq : Quadrilateral X) : ¬ Possible (World.rest X) program values := by
  rintro ⟨E, hr⟩
  exact (necessary (X := X) (E := E) hr).contradiction hq

theorem impossible_inner (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ¬ Possible (World.rest V) program values :=
  impossible (quadrilateral_inner V)

end PhysicalMemory.Nineteen
