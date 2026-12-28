module

public import PhysicalMemory.SeventeenSchedule
import PhysicalMemory.IntegerSchedule

/-!
# The strict schedule realizes the seventeen-operation test

A slot describes the order of landings and observations on one register.
B and C may see x = 1 in either order, so those two reads have the same
slot. No write shares a slot on its register.
-/

@[expose] public section

namespace PhysicalMemory.Seventeen.Schedule

open Action

private def reg (i : Fin 17) : Fin 3 :=
  match program.act i with
  | .write r _ | .read r => r

private def slot : Fin 17 → ℕ := ![1,0,3,4,3,0,2,1,2,5,5,0,1,2,1,3,4]

private def threads : List (Fin 17 × Fin 17) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),
   (6,7),(7,8),(8,9),(9,10),(10,11),
   (12,13),(13,14),(14,15),(15,16)]

private def registers : List (Fin 17 × Fin 17) :=
  [(1,7),(1,14),(7,8),(14,8),(8,2),(2,3),(3,9),
   (11,0),(0,13),(13,4),
   (5,12),(12,6),(6,15),(15,16),(16,10)]

/-- Each required comparison is either listed or splits into two shorter ones. -/
private def Covers (g : Fin 17 → Fin 3) (s : Fin 17 → ℕ) (edges : List (Fin 17 × Fin 17)) : Prop :=
  ∀ i j, g i = g j → s i < s j →
    (i,j) ∈ edges ∨ ∃ k, g i = g k ∧ s i < s k ∧ s k < s j

private theorem along {g : Fin 17 → Fin 3} {s : Fin 17 → ℕ} {edges : List (Fin 17 × Fin 17)}
    (hc : Covers g s edges) (f : Fin 17 → ℝ) (he : ∀ p ∈ edges, f p.1 < f p.2)
    (i j : Fin 17) (hg : g i = g j) (hs : s i < s j) : f i < f j := by
  induction hn : s j - s i using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    rcases hc i j hg hs with h | ⟨k, hk, hl, hr⟩
    · exact he (i,j) h
    · exact (ih (s k - s i) (by omega) i k hk hl rfl).trans
        (ih (s j - s k) (by omega) k j (hk.symm.trans hg) hr rfl)

private theorem covers_threads : Covers program.thread Fin.val threads := by
  unfold Covers
  decide +kernel

private theorem covers_registers : Covers reg slot registers := by
  unfold Covers
  decide +kernel

private theorem slot_unique : ∀ r i j, program.IsWrite i r → reg j = r → slot i = slot j → i = j := by
  decide +kernel

private theorem slot_reads : ∀ i r, program.act i = read r →
    ReadsValue program i r (values i) (fun w => slot w ≤ slot i) (fun u w => slot u ≤ slot w) := by
  unfold ReadsValue Program.Before
  decide +kernel

variable {X : Type} [MetricSpace X]

private noncomputable def view (a b : Fin 3 → X) (t : Fin 17 → ℝ) (i : Fin 17) : ℝ :=
  match program.act i with
  | .write r _ => t i + dist (a (program.thread i)) (b r)
  | .read r => t i - dist (a (program.thread i)) (b r)

private theorem write_reg {i : Fin 17} {r : Fin 3} (hi : program.IsWrite i r) : reg i = r := by
  obtain ⟨_, hi⟩ := hi
  unfold reg
  rw [hi]

private theorem write_view {a b : Fin 3 → X} {t : Fin 17 → ℝ} {i : Fin 17} {r : Fin 3}
    (hi : program.IsWrite i r) : view a b t i = t i + dist (a (program.thread i)) (b r) := by
  obtain ⟨_, hi⟩ := hi
  unfold view
  rw [hi]

/-- Realize the required reads with the given thread and register sites. -/
theorem at_sites [Nonempty X] {A B C x y z : X} {t : Fin 17 → ℝ}
    (h : Schedule (dist A x) (dist A y) (dist A z) (dist B x) (dist B y) (dist B z)
      (dist C x) (dist C y) (dist C z) t) :
    ∃ E : Execution program (World.rest X), E.line = ![A,B,C] ∧ E.regLine = ![x,y,z] ∧
      E.Produces values := by
  let a : Fin 3 → X := ![A,B,C]
  let b : Fin 3 → X := ![x,y,z]
  let f := view a b t
  obtain ⟨a₁,a₂,a₃,a₄,a₅,b₁,b₂,b₃,b₄,b₅,c₁,c₂,c₃,c₄,cell⟩ := h
  have ht : ∀ p ∈ threads, t p.1 < t p.2 := by
    simp only [threads, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨a₁,a₂,a₃,a₄,a₅,b₁,b₂,b₃,b₄,b₅,c₁,c₂,c₃,c₄⟩
  have hc : ∀ p ∈ registers, f p.1 < f p.2 := by
    simp only [registers, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact cell
  have lt := along covers_registers f hc
  have le {r : Fin 3} {i j : Fin 17} (hi : program.IsWrite i r) (hj : reg j = r) :
      slot i ≤ slot j ↔ f i ≤ f j := by
    have hg := (write_reg hi).trans hj.symm
    constructor
    · intro hij
      rcases hij.eq_or_lt with he | hlt
      · rw [slot_unique r i j hi hj he]
      · exact (lt i j hg hlt).le
    · exact fun hle => le_of_not_gt fun hgt => (lt j i hg.symm hgt).not_ge hle
  let E := Execution.ofTimes (P := program) (Delays.metric X) a b t
    (fun i j hij => along covers_threads t ht i j hij.1 hij.2) (by
      intro r i j hi hj hn he
      have eq : f i = f j := (write_view hi).trans (he.trans (write_view hj).symm)
      exact hn (slot_unique r i j hi (write_reg hj) (le_antisymm
        ((le hi (write_reg hj)).2 eq.le) ((le hj (write_reg hi)).2 eq.ge))))
  refine ⟨E, rfl, rfl, ?_⟩
  change E.Produces values
  intro i r hi
  refine ReadsValue.congr ?_ ?_ (slot_reads i r hi)
  · intro w hw
    have ri : reg i = r := by unfold reg; rw [hi]
    rw [E.known_iff, le hw ri]
    change view a b t w ≤ view a b t i ↔
      t w + dist (a (program.thread w)) (b r) + dist (b r) (a (program.thread i)) ≤ t i
    rw [write_view hw, dist_comm (b r)]
    unfold view
    rw [hi]
    exact le_sub_iff_add_le
  · intro u w hu hw _ _ h
    rw [E.land_le]
    have hle := (le hu (write_reg hw)).mp h
    unfold f at hle
    rw [write_view hu, write_view hw] at hle
    exact hle

end PhysicalMemory.Seventeen.Schedule
