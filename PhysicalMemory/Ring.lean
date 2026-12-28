module

public import PhysicalMemory.FourPoint
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Twelve operations for more than a tree or a circle

The seven-read test in `notes/RING.md`, distinct from the six-read test
in `FourPoint.lean`. Three inequalities are necessary and sufficient at
fixed sites. They exclude both tree metrics and intrinsic circle metrics.
-/

@[expose] public section

namespace PhysicalMemory.Ring

open Action

abbrev program := Program.numbered (![0,0,0,0,1,1,1,1,2,2,2,2] : Fin 12 → Fin 3)
  (![read 0, read 1, read 1, read 2, read 0, read 1, read 2, write 1 2,
    write 1 1, write 2 1, write 2 2, write 0 1] : Fin 12 → Action (Fin 3))

def values : Fin 12 → ℕ := ![1,0,2,1,1,0,1,0,0,0,0,0]

private theorem writes_x (i : Fin 12) (hi : program.IsWrite i 0) : i = 11 := by
  fin_cases i <;> first | rfl | obtain ⟨_, h⟩ := hi; cases h

private theorem ypair : WritePair program 1 8 7 1 2 := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  intro i hi
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | obtain ⟨_, h⟩ := hi; cases h

private theorem zpair : WritePair program 2 9 10 1 2 := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  intro i hi
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | obtain ⟨_, h⟩ := hi; cases h

variable {X : Type} [MetricSpace X] [Nonempty X]

def Fits (a b : Fin 3 → X) : Prop :=
  ∃ E : Execution program (World.rest X), E.line = a ∧ E.regLine = b ∧ E.Produces values

def Conditions (A B C x y z : X) : Prop :=
  dist A x + dist B y + dist B z + dist C x < dist A z + dist C y ∧
  dist A y + dist B x + dist B y + dist C x < dist A z + dist C z ∧
  dist A y + dist B x + dist B z + dist C x < dist A z + dist C y

/-- These comparisons hold even without prescribing the order of the writes to y. -/
private theorem necessary {a b : Fin 3 → X} (hf : Fits a b) :
    Conditions (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) := by
  change ∃ E : Execution program (Delays.metric X).world, _ at hf
  obtain ⟨E, rfl, rfl, r⟩ := hf
  let A : X := E.line 0
  let B : X := E.line 1
  let C : X := E.line 2
  let x : X := E.regLine 0
  let y : X := E.regLine 1
  let z : X := E.regLine 2
  have g (i j : Fin 12) (h : program.Before i j) : E.issue i < E.issue j := E.time_lt i j h
  have order : E.landing 2 9 < E.landing 2 10 := add_lt_add_left (g 9 10 ⟨rfl, by decide⟩) _
  have ax := ((show E.Returns 0 0 1 from r 0 0 rfl).remote (w := (11 : Fin 12)) (by decide)
    (fun i hi => writes_x i ⟨_, hi⟩) (by unfold Program.Before; decide)).1
  have bx := ((show E.Returns 0 4 1 from r 4 0 rfl).remote (w := (11 : Fin 12)) (by decide)
    (fun i hi => writes_x i ⟨_, hi⟩) (by unfold Program.Before; decide)).1
  have ay := (ypair.miss_zero (i := (1 : Fin 12)) (r 1 1 rfl) (by decide) (by decide)).1
  have by₀ := (ypair.miss_zero (i := (5 : Fin 12)) (r 5 1 rfl) (by decide) (by decide)).1
  have ay' := ypair.hit_second (i := (2 : Fin 12)) (r 2 1 rfl) (by decide) (by unfold Program.Before; decide)
  have az := zpair.miss_second (i := (3 : Fin 12)) (r 3 2 rfl) order
  have bz := zpair.hit_first (i := (6 : Fin 12)) (r 6 2 rfl) (by decide) (by unfold Program.Before; decide)
  rw [E.known_iff] at ax bx ay by₀ ay' az bz
  change E.issue 11 + dist C x + dist x A ≤ E.issue 0 at ax
  change E.issue 11 + dist C x + dist x B ≤ E.issue 4 at bx
  change ¬ E.issue 8 + dist C y + dist y A ≤ E.issue 1 at ay
  change ¬ E.issue 8 + dist C y + dist y B ≤ E.issue 5 at by₀
  change E.issue 7 + dist B y + dist y A ≤ E.issue 2 at ay'
  change ¬ E.issue 10 + dist C z + dist z A ≤ E.issue 3 at az
  change E.issue 9 + dist C z + dist z B ≤ E.issue 6 at bz
  rw [dist_comm x A] at ax
  rw [dist_comm x B] at bx
  rw [dist_comm y A] at ay ay'
  rw [dist_comm y B] at by₀
  rw [dist_comm z A] at az
  rw [dist_comm z B] at bz
  have ha := g 0 1 ⟨rfl, by decide⟩
  have hb := g 4 5 ⟨rfl, by decide⟩
  have hc := g 8 9 ⟨rfl, by decide⟩
  have hd := g 2 3 ⟨rfl, by decide⟩
  have he := g 6 7 ⟨rfl, by decide⟩
  have hf := g 10 11 ⟨rfl, by decide⟩
  have hg := g 4 7 ⟨rfl, by decide⟩
  change Conditions A B C x y z
  exact ⟨by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 1500000 in
/-- C issues its first pair at 0 and e, its second at T and T+e.
B waits for both its own second read and the first signal through z.
A can read y as soon as B's write reaches it. -/
theorem fits_iff (a b : Fin 3 → X) :
    Fits a b ↔ Conditions (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) := by
  refine ⟨necessary, ?_⟩
  let A := a 0
  let B := a 1
  let C := a 2
  let x := b 0
  let y := b 1
  let z := b 2
  change Conditions A B C x y z → _
  rintro ⟨h₁,h₂,h₃⟩
  have az : dist A z ≤ dist A y + dist B y + dist B z := by
    linarith [dist_triangle A y B, dist_triangle A B z, dist_comm B y]
  have ax : dist A x ≤ dist A y + dist B y + dist B x := by
    linarith [dist_triangle A y B, dist_triangle A B x, dist_comm B y]
  have cy : dist C y ≤ dist C z + dist B z + dist B y := by
    linarith [dist_triangle C z B, dist_triangle C B y, dist_comm B z]
  obtain ⟨T, hl, hu⟩ := exists_between (show max 0 (dist B z + dist B y + dist A y - dist A z) <
      min (dist C y + dist A y - dist C x - dist A x) (dist C y + dist B y - dist C x - dist B x) by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  rw [max_lt_iff] at hl
  rw [lt_min_iff] at hu
  obtain ⟨e, he, hs⟩ := exists_between (show 0 < min T (min
    ((dist C y + dist A y - dist C x - dist A x - T)/3) (min
    ((dist C y + dist B y - dist C x - dist B x - T)/3) (min
    ((dist A z + dist C z - dist A y - dist B x - dist B y - dist C x)/6)
    ((T + dist A z - dist B z - dist B y - dist A y)/4)))) by
      simp only [lt_min_iff]
      exact ⟨hl.1, by linarith, by linarith, by linarith, by linarith⟩)
  simp only [lt_min_iff] at hs
  let L := T+e + dist C x
  let U := max (L + dist B x + 2*e) (e + dist C z + dist B z)
  let V := U+e + dist B y + dist A y
  have hB : L + dist B x + 2*e ≤ U := le_max_left _ _
  have hZ : e + dist C z + dist B z ≤ U := le_max_right _ _
  have hV : V+e < T + dist C z + dist A z := by
    unfold V U L
    rcases max_choice (T+e + dist C x + dist B x + 2*e) (e + dist C z + dist B z)
      with hu | hu <;> rw [hu] <;> linarith
  have hA : L + dist A x + e < V := by unfold V; linarith
  let t : Fin 12 → ℝ := ![L + dist A x, L + dist A x + e, V, V+e,
    L + dist B x, L + dist B x + e, U, U+e, 0, e, T, T+e]
  have ht : ∀ i j, program.Before i j → t i < t j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by unfold Program.Before; decide)
            | dsimp [t]; linarith only [he, hs.1, hB, hA]
  have ly : 0 + dist C y < U+e + dist B y := by linarith
  have lz : e + dist C z < T + dist C z := by linarith
  let E := Execution.ofTimes (P := program) (Delays.metric X) a b t ht (by
    intro r
    fin_cases r
    · exact fun i j hi hj hne => False.elim (hne ((writes_x i hi).trans (writes_x j hj).symm))
    · exact ypair.distinct (l := fun i => t i + dist (a (program.thread i)) y) ly
    · exact zpair.distinct (l := fun i => t i + dist (a (program.thread i)) z) lz)
  have known (r : Fin 3) (w i : Fin 12) : E.Known r w i ↔
      t w + dist (a (program.thread w)) (b r) + dist (a (program.thread i)) (b r) ≤ t i := by
    rw [dist_comm (a (program.thread i))]
    exact E.known_iff _ _ _
  have miss (i : Fin 12) (n₁ : ¬ program.Before 8 i) (n₂ : ¬ program.Before 7 i)
      (hi : t i < 0 + dist C y + dist (a (program.thread i)) y) : E.Returns 1 i 0 := by
    have hn : ¬ E.Known 1 8 i := mt (known _ _ _).1 hi.not_ge
    exact ypair.read_zero n₁ n₂ hn (fun hk => hn (E.known_of_earlier (w := 7) ly.le hk))
  refine ⟨E, rfl, rfl, ?_⟩
  intro i r hi
  fin_cases i <;> cases hi
  · exact Execution.returns_of_unique (w := (11 : Fin 12)) rfl writes_x ((known 0 11 0).2 le_rfl)
  · apply miss 1 (by unfold Program.Before; decide) (by unfold Program.Before; decide)
    change L + dist A x + e < 0 + dist C y + dist A y
    unfold L; linarith
  · exact ypair.read_second ly ((known 1 7 2).2 le_rfl)
  · refine zpair.read_first (.inr ((known 2 9 3).2 ?_)) (by unfold Program.Before; decide)
      (mt (known 2 10 3).1 hV.not_ge)
    change e + dist C z + dist A z ≤ V+e
    unfold V; linarith
  · exact Execution.returns_of_unique (w := (11 : Fin 12)) rfl writes_x ((known 0 11 4).2 le_rfl)
  · apply miss 5 (by unfold Program.Before; decide) (by unfold Program.Before; decide)
    change L + dist B x + e < 0 + dist C y + dist B y
    unfold L; linarith
  · refine zpair.read_first (.inr ((known 2 9 6).2 hZ)) (by unfold Program.Before; decide)
      (mt (known 2 10 6).1 (not_le.mpr ?_))
    change U < T + dist C z + dist B z
    unfold V at hV; linarith

omit [Nonempty X] in
/-- Move register x to C. This minimizes both detours via x. -/
private theorem reduce {A B C x y z : X} (h : Conditions A B C x y z) :
    dist A C + dist B y + dist B z < dist A z + dist C y ∧
    dist A y + dist B C + dist B y < dist A z + dist C z ∧
    dist A y + dist B C + dist B z < dist A z + dist C y := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have ha := dist_triangle A x C
  have hb := dist_triangle B x C
  rw [dist_comm x C] at ha hb
  exact ⟨by linarith, by linarith, by linarith⟩

theorem Fits.relocate {a b : Fin 3 → X} (h : Fits a b) : Fits a ![a 2, b 1, b 2] := by
  apply (fits_iff _ _).2
  simpa [Conditions] using reduce (necessary h)

/-- With free placement x can stand at C. -/
theorem possible_iff : Possible (World.rest X) program values ↔
    ∃ A B C y z : X, dist A C + dist B y + dist B z < dist A z + dist C y ∧
      dist A y + dist B C + dist B y < dist A z + dist C z ∧
      dist A y + dist B C + dist B z < dist A z + dist C y := by
  constructor
  · rintro ⟨E, hr⟩
    let a : Fin 3 → X := E.line
    let b : Fin 3 → X := E.regLine
    exact ⟨a 0, a 1, a 2, b 1, b 2, reduce (necessary (a := a) (b := b) ⟨E, rfl, rfl, hr⟩)⟩
  · rintro ⟨A,B,C,y,z,h₁,h₂,h₃⟩
    obtain ⟨E, _, _, hr⟩ := (fits_iff ![A,B,C] ![C,y,z]).2 (by
      simp [Conditions]; exact ⟨h₁,h₂,h₃⟩)
    exact ⟨E, hr⟩

omit [Nonempty X] in
private theorem pairing {A B C y z : X}
    (h₁ : dist A C + dist B y + dist B z < dist A z + dist C y)
    (h₃ : dist A y + dist B C + dist B z < dist A z + dist C y) :
    dist A C + dist z y < dist A z + dist C y ∧ dist A y + dist z C < dist A z + dist C y :=
  ⟨by linarith [dist_triangle z B y, dist_comm z B],
   by linarith [dist_triangle z B C, dist_comm z B]⟩

theorem four_point (h : Possible (World.rest X) program values) : FourPointGap X 0 := by
  obtain ⟨A,B,C,y,z,h₁,_,h₃⟩ := possible_iff.mp h
  exact ⟨A,z,C,y,by simpa only [add_zero] using pairing h₁ h₃⟩

omit [Nonempty X] in
/-- None of C, y, z lies on a shortest path from B to another of the three. -/
private theorem separate {A B C y z : X}
    (h₁ : dist A C + dist B y + dist B z < dist A z + dist C y)
    (h₂ : dist A y + dist B C + dist B y < dist A z + dist C z)
    (h₃ : dist A y + dist B C + dist B z < dist A z + dist C y) :
    |dist B C - dist B y| < dist C y ∧ |dist B C - dist B z| < dist C z ∧
    |dist B y - dist B z| < dist y z := by
  have az₁ := dist_triangle A C z
  have az₂ := dist_triangle A y z
  have cy : dist C y ≤ dist B C + dist B y := by rw [dist_comm B C]; exact dist_triangle _ _ _
  have cz : dist C z ≤ dist B C + dist B z := by rw [dist_comm B C]; exact dist_triangle _ _ _
  have yz : dist y z ≤ dist B y + dist B z := by rw [dist_comm B y]; exact dist_triangle _ _ _
  simp only [abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Five actual sites in every successful placement, even with x left in place. -/
theorem Fits.five_sites {a b : Fin 3 → X} (h : Fits a b) :
    [a 0, a 1, a 2, b 1, b 2].Nodup := by
  obtain ⟨h₁,h₂,h₃⟩ := reduce (necessary h)
  obtain ⟨p,q⟩ := pairing h₁ h₃
  obtain ⟨u,v,w⟩ := separate h₁ h₂ h₃
  generalize a 0 = A, a 1 = B, a 2 = C, b 1 = y, b 2 = z at *
  have diff (r s : X) (hr : |dist B r - dist B s| < dist r s) :
      B ≠ r ∧ B ≠ s ∧ r ≠ s := by
    refine ⟨?_, ?_, dist_pos.mp ((abs_nonneg _).trans_lt hr)⟩
    · rintro rfl
      simp [abs_of_nonneg dist_nonneg] at hr
    · rintro rfl
      rw [dist_comm r B] at hr
      simp [abs_of_nonneg dist_nonneg] at hr
  obtain ⟨bc,by',cy⟩ := diff _ _ u
  obtain ⟨_,bz,cz⟩ := diff _ _ v
  have yz := (diff _ _ w).2.2
  have ab : A ≠ B := by
    rintro rfl
    linarith [dist_triangle C A y, dist_comm C A]
  have ac : A ≠ C := by
    rintro rfl
    linarith [dist_comm z A]
  have ay : A ≠ y := by
    rintro rfl
    linarith [dist_comm z A, dist_comm C A]
  have az : A ≠ z := by
    rintro rfl
    linarith [dist_self A, dist_triangle C A y, dist_comm C A]
  simp [ab, ac, ay, az, bc, by', bz, cy, cz, yz]

/-- On the intrinsic circle, two of three shortest arcs from B start
in the same direction. Their endpoints are the difference of their lengths apart. -/
private theorem circle_arcs {L : ℝ} [hp : Fact (0 < L)] (B : AddCircle L) :
    ∃ side : AddCircle L → Prop, ∀ p q, (side p ↔ side q) →
      dist p q = |dist B p - dist B q| := by
  let t (p : AddCircle L) : ℝ := (AddCircle.equivIco L (-L/2) (p-B)).val
  have ht (p) : (t p : AddCircle L) = p - B := AddCircle.coe_equivIco
  have bound (p) : -L/2 ≤ t p ∧ t p < -L/2+L := (AddCircle.equivIco L (-L/2) (p-B)).property
  have norm (x : ℝ) (hx : -L/2 ≤ x ∧ x ≤ L/2) : ‖(x : AddCircle L)‖ = |x| := by
    apply (AddCircle.norm_coe_eq_abs_iff L hp.out.ne').mpr
    rw [abs_of_pos hp.out, abs_le]
    constructor <;> linarith
  have d (p) : dist B p = |t p| := by
    rw [dist_comm, dist_eq_norm, ← ht, norm]
    constructor <;> linarith [bound p]
  refine ⟨fun p => 0 ≤ t p, fun p q h => ?_⟩
  rw [d, d, ← dist_sub_right p q B, dist_eq_norm, ← ht, ← ht, ← AddCircle.coe_sub]
  by_cases h₁ : 0 ≤ t p
  · have h₂ := h.mp h₁
    rw [abs_of_nonneg h₁, abs_of_nonneg h₂, norm]
    constructor <;> linarith [bound p, bound q]
  · have h₂ := lt_of_not_ge (mt h.mpr h₁)
    rw [abs_of_neg (lt_of_not_ge h₁), abs_of_neg h₂, neg_sub_neg, abs_sub_comm, norm]
    constructor <;> linarith [bound p, bound q]

/-- The circle has its intrinsic arc length distance. -/
theorem circle (L : ℝ) [Fact (0 < L)] : ¬ Possible (World.rest (AddCircle L)) program values := by
  intro h
  obtain ⟨A,B,C,y,z,h₁,h₂,h₃⟩ := possible_iff.mp h
  obtain ⟨side, hd⟩ := circle_arcs B
  obtain ⟨u,v,w⟩ := separate h₁ h₂ h₃
  have same : (side C ↔ side y) ∨ (side C ↔ side z) ∨ (side y ↔ side z) := by tauto
  rcases same with he | he | he
  · exact u.ne (hd C y he).symm
  · exact v.ne (hd C z he).symm
  · exact w.ne (hd y z he).symm

/-- Integer distances from the five-site example in the notes. -/
theorem plane : Possible (World.rest (EuclideanSpace ℝ (Fin 2))) program values := by
  apply possible_iff.mpr
  refine ⟨!₂[0,12], !₂[13,0], !₂[0,84], !₂[0,0], !₂[35,0], ?_⟩
  norm_num [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]

end PhysicalMemory.Ring
