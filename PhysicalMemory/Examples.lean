module

public import PhysicalMemory.Program
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.Fin.Basic

/-!
# Bodies at rest, and load buffering

Bodies at rest in a metric space form a world, so the definition of a world is not empty. Proposition 6.3
of the memory paper: load buffering is impossible in every world.
-/

@[expose] public section

namespace PhysicalMemory

/-- Time-independent signal travel times. Changing local clock origins can
make an individual delay negative. The relay condition still ensures that
every round trip has nonnegative duration. -/
structure Delays (X : Type) where
  delay : X → X → ℝ
  self : ∀ p, delay p p = 0
  triangle : ∀ p q r, delay p r ≤ delay p q + delay q r

variable {X : Type}

instance : CoeFun (Delays X) (fun _ => X → X → ℝ) := ⟨Delays.delay⟩

theorem Delays.round (D : Delays X) (p q : X) : 0 ≤ D p q + D q p :=
  (D.self p).symm.le.trans (D.triangle p q p)

noncomputable def Delays.metric (X : Type) [MetricSpace X] : Delays X :=
  ⟨dist, dist_self, dist_triangle⟩

variable [Nonempty X] (D : Delays X)

noncomputable def Delays.world : World where
  Line := X
  nonempty := inferInstanceAs (Nonempty X)
  clock _ := Set.univ
  clock_isOpen _ := isOpen_univ
  clock_ordConnected _ := Set.ordConnected_univ
  clock_nonempty _ := Set.univ_nonempty
  arr p q s := ((⟨s + D p q, trivial⟩ : (Set.univ : Set ℝ)) : WithTop (Set.univ : Set ℝ))
  arr_self p s := by simp [D.self]
  arr_isArrival p q := by
    have hran : ∀ t : (Set.univ : Set ℝ), ∃ s : (Set.univ : Set ℝ),
        ((⟨s + D p q, trivial⟩ : (Set.univ : Set ℝ)) : WithTop (Set.univ : Set ℝ)) = t :=
      fun t => ⟨⟨(t : ℝ) - D p q, trivial⟩, by simp⟩
    refine ⟨fun _ _ _ _ => WithTop.coe_ne_top, by simp, fun s _ t _ h => ?_, fun _ t _ _ => hran t, ?_⟩
    · exact WithTop.coe_lt_coe.2 (add_lt_add_left (show (s : ℝ) < t from h) (D p q))
    · rw [Set.eq_univ_of_forall (s := {t | ∃ s, _ = _}) hran]
      exact isOpen_univ
  relay p q r s t h := by
    have h' : (s : ℝ) + D p q = t := congrArg Subtype.val (WithTop.coe_injective h)
    refine WithTop.coe_le_coe.2 (show (s : ℝ) + D p r ≤ t + D q r from ?_)
    linarith [D.triangle p q r]

/-- Bodies at rest in the space `X`. A signal needs the time `dist p q` from `p` to `q`. -/
noncomputable def World.rest (X : Type) [MetricSpace X] [Nonempty X] : World :=
  (Delays.metric X).world

theorem Delays.metric_world [MetricSpace X] : (Delays.metric X).world = World.rest X := rfl

/-- Load buffering: one thread runs `read x; y := 1` and another `read y; x := 1`. The registers `x`
and `y` are `false` and `true`. -/
def loadBuffering : Program where
  Thread := Bool
  Reg := Bool
  Op := Fin 4
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := inferInstance
  thread := ![false, false, true, true]
  act := ![.read false, .write true 1, .read true, .write false 1]

/-- Proposition 6.3. In no world can both reads return `1`. -/
theorem loadBuffering_impossible (M : World) (v : Fin 4 → ℕ) (hx : v 0 = 1) (hy : v 2 = 1) :
    ¬ Possible M loadBuffering v := by
  rintro ⟨E, hE⟩
  have h1 : E.Known false (3 : Fin 4) (0 : Fin 4) := by
    obtain ⟨w, hw, h⟩ := (hE (0 : Fin 4) false rfl).exists_write (by rw [hx]; exact one_ne_zero)
    change Fin 4 at w
    fin_cases w
    · cases hw
    · cases hw
    · cases hw
    · exact h.resolve_left fun h => Bool.noConfusion h.1
  have h2 : E.Known true (1 : Fin 4) (2 : Fin 4) := by
    obtain ⟨w, hw, h⟩ := (hE (2 : Fin 4) true rfl).exists_write (by rw [hy]; exact one_ne_zero)
    change Fin 4 at w
    fin_cases w
    · cases hw
    · exact h.resolve_left fun h => Bool.noConfusion h.1
    · cases hw
    · cases hw
  let p := E.line false
  let q := E.line true
  let r0 : M.clock p := E.time (0 : Fin 4)
  let w1 : M.clock p := E.time (1 : Fin 4)
  let r2 : M.clock q := E.time (2 : Fin 4)
  let w3 : M.clock q := E.time (3 : Fin 4)
  have h01 : r0 < w1 := E.time_lt (0 : Fin 4) (1 : Fin 4) ⟨rfl, show (0 : Fin 4) < 1 by decide⟩
  have h23 : r2 < w3 := E.time_lt (2 : Fin 4) (3 : Fin 4) ⟨rfl, show (2 : Fin 4) < 3 by decide⟩
  have hpq : M.arr p q w1 ≤ r2 := by
    obtain ⟨ℓ, hℓ, hle⟩ := h2
    exact (M.arr_le_of_arr_le (le_of_eq hℓ) q).trans hle
  have hqp : M.arr q p w3 ≤ r0 := by
    obtain ⟨ℓ, hℓ, hle⟩ := h1
    exact (M.arr_le_of_arr_le (le_of_eq hℓ) p).trans hle
  have h := (M.arr_le_of_arr_le hpq p).trans ((M.arr_mono h23.le).trans hqp)
  rw [M.arr_self] at h
  exact absurd (WithTop.coe_le_coe.1 h) h01.not_ge

end PhysicalMemory
