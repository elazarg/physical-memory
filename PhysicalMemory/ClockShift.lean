module

public import PhysicalMemory.Delays
public import Mathlib.Tactic.FieldSimp

/-!
# Changing clock origins and units

The execution transport in `notes/MOTION.md` works for every finite
program, including forwarding and repeated writes of the same value.
No hypothesis about distinct positions is needed.
-/

@[expose] public section

namespace PhysicalMemory

variable {X Y : Type} [Nonempty X] [Nonempty Y] {D : Delays X} {D' : Delays Y}
  {P : Program} {k : ℝ}

/-- All observations, including the entire order of landings on each register. -/
structure Execution.Agrees {M N : World} (E : Execution P M) (F : Execution P N) : Prop where
  known : ∀ r w i, E.Known r w i ↔ F.Known r w i
  order : ∀ r u w, E.land r u ≤ E.land r w ↔ F.land r u ≤ F.land r w
  reads : ∀ v, E.Produces v ↔ F.Produces v
  final : ∀ r v, E.Final r v ↔ F.Final r v

/-- Distinct writes to the same register have distinct real landing times. -/
theorem Execution.landing_ne (E : Execution P D.world) {r : P.Reg} {i j : P.Op}
    (hi : P.IsWrite i r) (hj : P.IsWrite j r) (hne : i ≠ j) :
    E.landing r i ≠ E.landing r j := by
  intro he
  apply E.land_ne _ _ _ hi hj hne ⟨E.landing r i, trivial⟩ rfl
  exact congrArg (fun t : ℝ => ((⟨t,trivial⟩ : (Set.univ : Set ℝ)) : WithTop (Set.univ : Set ℝ))) he.symm

/-- For tables where all writes land, the comparison of actual writes
suffices for both the read values and the final register contents. -/
theorem Execution.observations_of_known_order (E : Execution P D.world) (F : Execution P D'.world)
    (known : ∀ r w i, E.Known r w i ↔ F.Known r w i)
    (order : ∀ r u w, P.IsWrite u r → P.IsWrite w r →
      (E.land r u ≤ E.land r w ↔ F.land r u ≤ F.land r w)) :
    (∀ v, E.Produces v ↔ F.Produces v) ∧ ∀ r v, E.Final r v ↔ F.Final r v := by
  constructor
  · intro v
    constructor
    · exact fun h i r hi => Execution.returns_congr (fun w _ => known r w i)
        (fun u w hu hw _ _ => (order r u w hu hw).mp) (h i r hi)
    · exact fun h i r hi => Execution.returns_congr (fun w _ => (known r w i).symm)
        (fun u w hu hw _ _ => (order r u w hu hw).mpr) (h i r hi)
  · intro r v
    constructor
    · rintro (⟨w, hw, _, hm⟩ | h)
      exacts [.inl ⟨w, hw, F.lands _ _, fun j hj => (order r j w hj ⟨_, hw⟩).mp (hm j hj)⟩, .inr h]
    · rintro (⟨w, hw, _, hm⟩ | h)
      exacts [.inl ⟨w, hw, E.lands _ _, fun j hj => (order r j w hj ⟨_, hw⟩).mpr (hm j hj)⟩, .inr h]

theorem Execution.agrees_of_known_order (E : Execution P D.world) (F : Execution P D'.world)
    (known : ∀ r w i, E.Known r w i ↔ F.Known r w i)
    (order : ∀ r u w, E.land r u ≤ E.land r w ↔ F.land r u ≤ F.land r w) : E.Agrees F := by
  obtain ⟨reads, final⟩ := E.observations_of_known_order F known (fun r u w _ _ => order r u w)
  exact ⟨known, order, reads, final⟩

/-- Map sites by f, multiply durations by k and shift each local clock by o.
A landing acquires the offset of the register, independently of the writer. -/
theorem Delays.transport (f : X → Y) (o : X → ℝ) (hk : 0 < k)
    (hd : ∀ p q, D' (f p) (f q) = k * D p q + o q - o p) (E : Execution P D.world) :
    ∃ F : Execution P D'.world, F.line = f ∘ E.line ∧ F.regLine = f ∘ E.regLine ∧
      (∀ i, F.issue i = k * E.issue i + o (E.line (P.thread i))) ∧ E.Agrees F := by
  let a : P.Thread → X := E.line
  let b : P.Reg → X := E.regLine
  let t := fun i => k * E.issue i + o (a (P.thread i))
  have land (r : P.Reg) (i : P.Op) :
      t i + D' (f (a (P.thread i))) (f (b r)) =
        k * E.landing r i + o (b r) := by
    rw [hd]
    unfold t Execution.landing a b
    ring
  let F := Execution.ofTimes (P := P) D' (f ∘ a) (f ∘ b) t (by
      intro i j hij
      unfold t
      rw [hij.1]
      exact add_lt_add_left (mul_lt_mul_of_pos_left (E.time_lt i j hij) hk) _) (by
      intro r i j hi hj hne heq
      change t i + D' (f (a (P.thread i))) (f (b r)) = t j + D' (f (a (P.thread j))) (f (b r)) at heq
      rw [land, land, add_left_inj, mul_right_inj' hk.ne'] at heq
      exact E.landing_ne hi hj hne heq)
  have landing (r : P.Reg) (w : P.Op) : F.landing r w = k * E.landing r w + o (b r) :=
    land r w
  have kord (r : P.Reg) (u w : P.Op) : E.land r u ≤ E.land r w ↔ F.land r u ≤ F.land r w := by
    rw [E.land_le, F.land_le, landing, landing, add_le_add_iff_right, mul_le_mul_iff_right₀ hk]
  have known (r : P.Reg) (w i : P.Op) : E.Known r w i ↔ F.Known r w i := by
    rw [E.known_iff, F.known_iff, landing]
    change _ ↔ k * E.landing r w + o (b r) +
      D' (f (b r)) (f (a (P.thread i))) ≤ t i
    rw [hd, ← mul_le_mul_iff_right₀ hk, mul_add]
    unfold t a b
    constructor <;> intro h <;> linarith
  exact ⟨F, rfl, rfl, fun _ => rfl, E.agrees_of_known_order F known kord⟩

/-- If all target sites are available, the two tables admit the same read
outcomes, for every program. The reverse transport uses a choice of preimages. -/
theorem Delays.possible_iff (f : X → Y) (o : X → ℝ) (hk : 0 < k) (hf : Function.Surjective f)
    (hd : ∀ p q, D' (f p) (f q) = k * D p q + o q - o p) (P : Program) (v : P.Op → ℕ) :
    Possible D.world P v ↔ Possible D'.world P v := by
  constructor
  · rintro ⟨E, hr⟩
    obtain ⟨F, _, _, _, ha⟩ := Delays.transport f o hk hd E
    exact ⟨F, (ha.reads _).1 hr⟩
  · rintro ⟨F, hr⟩
    obtain ⟨g, hg⟩ := hf.hasRightInverse
    have rev (p q : Y) : D (g p) (g q) = k⁻¹ * D' p q + (-o (g q) / k) - (-o (g p) / k) := by
      have h := hd (g p) (g q)
      rw [hg p, hg q] at h
      rw [h]
      field_simp
      ring
    obtain ⟨E, _, _, _, ha⟩ := Delays.transport g (fun p => -o (g p) / k) (inv_pos.mpr hk) rev F
    exact ⟨E, (ha.reads _).1 hr⟩

end PhysicalMemory
