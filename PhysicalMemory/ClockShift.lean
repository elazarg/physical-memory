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
      apply E.land_ne r i j hi hj hne ⟨E.landing r i, trivial⟩ rfl
      exact congrArg (fun u : ℝ => ((⟨u, trivial⟩ : (Set.univ : Set ℝ)) : WithTop (Set.univ : Set ℝ))) heq.symm)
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
  refine ⟨F, rfl, rfl, fun _ => rfl, known, kord, ?_, ?_⟩
  · intro v
    constructor
    · exact fun hr i r hi => Execution.returns_congr (fun w _ => known r w i)
        (fun u w _ _ _ _ => (kord r u w).1) (hr i r hi)
    · exact fun hr i r hi => Execution.returns_congr (fun w _ => (known r w i).symm)
        (fun u w _ _ _ _ => (kord r u w).2) (hr i r hi)
  · intro r v
    constructor
    · rintro (⟨w, hw, _, h⟩ | h)
      exacts [.inl ⟨w, hw, F.lands _ _, fun j hj => (kord r j w).1 (h j hj)⟩, .inr h]
    · rintro (⟨w, hw, _, h⟩ | h)
      exacts [.inl ⟨w, hw, E.lands _ _, fun j hj => (kord r j w).2 (h j hj)⟩, .inr h]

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
