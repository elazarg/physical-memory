module

public import PhysicalMemory.BendLinks

/-!
# The three comparisons forced by the 55-operation program

Each main thread's three round trips to O are bounded by a loop of
directed links. The AB loop uses one link in each direction. The BC
and CA loops each use two. Neither the placement of the link registers nor the
identity of the helper writes is prescribed.
-/

@[expose] public section

namespace PhysicalMemory.Bend

variable {X : Type} [MetricSpace X] [Nonempty X]

/-- All possible sources of a one on each link register, in thread order. -/
private theorem sources (r : Fin 7) (j : Fin 55) (h : program.act j = .write r 1) :
    match r.val with
    | 1 => j = 17
    | 2 => j = 0
    | 3 => j = 32 ∨ j = 45
    | 4 => j = 15 ∨ j = 22
    | 5 => j = 2 ∨ j = 12
    | 6 => j = 30 ∨ j = 37
    | _ => True := by
  fin_cases j <;> cases h <;> first | exact trivial | rfl | exact Or.inl rfl | exact Or.inr rfl

/-- The reads alone force the three strict comparisons, with arbitrary
placements of all the threads and registers. -/
theorem necessary {E : Execution program (Delays.metric X).world} (hr : E.Produces values) :
    Conditions (X := X) (E.regLine 0) (E.line 0) (E.line 1) (E.line 2) := by
  let t := E.issue
  let o : X := E.regLine 0
  let A : X := E.line 0
  let B : X := E.line 1
  let C : X := E.line 2
  have g (i j : Fin 55) (h : program.Before i j) : t i < t j := E.time_lt i j h
  change Conditions o A B C
  refine ⟨?_, ?_, ?_⟩
  · have a₁ : t 1 + 2 * dist A o < t 4 := center hr 1 4 rfl rfl ⟨rfl, by decide⟩
    have a₂ : t 5 + 2 * dist A o < t 7 := center hr 5 7 rfl rfl ⟨rfl, by decide⟩
    have a₃ : t 8 + 2 * dist A o < t 9 := center hr 8 9 rfl rfl ⟨rfl, by decide⟩
    have ab : t 10 < t 17 + dist A B :=
      link hr 1 10 11 17 rfl rfl ⟨rfl, by decide⟩ (by decide) (sources 1)
    have ba : t 18 < t 0 + dist B A :=
      link hr 2 18 19 0 rfl rfl ⟨rfl, by decide⟩ (by decide) (sources 2)
    linarith only [g 0 1 ⟨rfl, by decide⟩, a₁, g 4 5 ⟨rfl, by decide⟩, a₂,
      g 7 8 ⟨rfl, by decide⟩, a₃, g 9 10 ⟨rfl, by decide⟩, ab,
      g 17 18 ⟨rfl, by decide⟩, ba, dist_comm B A]
  · have b₁ : t 16 + 2 * dist B o < t 20 := center hr 16 20 rfl rfl ⟨rfl, by decide⟩
    have b₂ : t 21 + 2 * dist B o < t 25 := center hr 21 25 rfl rfl ⟨rfl, by decide⟩
    have b₃ : t 26 + 2 * dist B o < t 27 := center hr 26 27 rfl rfl ⟨rfl, by decide⟩
    obtain ⟨bc₁, bc₂⟩ : t 23 < t 32 + dist B C ∧ t 28 < t 45 + dist B C :=
      links hr 3 23 24 32 28 29 45 rfl rfl ⟨rfl, by decide⟩ rfl rfl ⟨rfl, by decide⟩
        ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (by decide) (sources 3)
    obtain ⟨cb₁, cb₂⟩ : t 33 < t 15 + dist C B ∧ t 46 < t 22 + dist C B :=
      links hr 4 33 36 15 46 47 22 rfl rfl ⟨rfl, by decide⟩ rfl rfl ⟨rfl, by decide⟩
        ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (by decide) (sources 4)
    linarith only [g 15 16 ⟨rfl, by decide⟩, b₁, g 20 21 ⟨rfl, by decide⟩, b₂,
      g 25 26 ⟨rfl, by decide⟩, b₃, g 27 28 ⟨rfl, by decide⟩, bc₂,
      g 45 46 ⟨rfl, by decide⟩, cb₂, g 22 23 ⟨rfl, by decide⟩, bc₁,
      g 32 33 ⟨rfl, by decide⟩, cb₁, dist_comm C B]
  · have c₁ : t 31 + 2 * dist C o < t 34 := center hr 31 34 rfl rfl ⟨rfl, by decide⟩
    have c₂ : t 35 + 2 * dist C o < t 40 := center hr 35 40 rfl rfl ⟨rfl, by decide⟩
    have c₃ : t 41 + 2 * dist C o < t 42 := center hr 41 42 rfl rfl ⟨rfl, by decide⟩
    obtain ⟨ca₁, ca₂⟩ : t 38 < t 2 + dist C A ∧ t 43 < t 12 + dist C A :=
      links hr 5 38 39 2 43 44 12 rfl rfl ⟨rfl, by decide⟩ rfl rfl ⟨rfl, by decide⟩
        ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (by decide) (sources 5)
    obtain ⟨ac₁, ac₂⟩ : t 3 < t 30 + dist A C ∧ t 13 < t 37 + dist A C :=
      links hr 6 3 6 30 13 14 37 rfl rfl ⟨rfl, by decide⟩ rfl rfl ⟨rfl, by decide⟩
        ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (by decide) (sources 6)
    linarith only [g 30 31 ⟨rfl, by decide⟩, c₁, g 34 35 ⟨rfl, by decide⟩, c₂,
      g 40 41 ⟨rfl, by decide⟩, c₃, g 42 43 ⟨rfl, by decide⟩, ca₂,
      g 12 13 ⟨rfl, by decide⟩, ac₂, g 37 38 ⟨rfl, by decide⟩, ca₁,
      g 2 3 ⟨rfl, by decide⟩, ac₁, dist_comm A C]

end PhysicalMemory.Bend
