module

public import PhysicalMemory.CircleOrders
import PhysicalMemory.Torus

/-!
# Three chains on a circle

Write copies of the chains in the order ABCABC… . A step of weight `d`
from `i` to `j` means that the label of `i` must precede that of `j`
lifted `d` columns away. Two successive steps of opposite signs can
be replaced by one. We first find integral weak bounds, then separate
the ties. See THREE-CHAINS.
-/

@[expose] public section

namespace PhysicalMemory.CircleOrders

variable {E : Type} {r : E → E → Prop} {c : E → Fin 3}

private structure Step (r : E → E → Prop) (c : E → Fin 3) (i j : E) (d : ℤ) : Prop where
  lo : -1 ≤ d
  hi : d ≤ 2
  col : ((c i).val + d - (c j).val) % (3 : ℤ) = 0
  forward : ¬ r j i
  small : d ≤ 0 → r i j

variable [IsStrictOrder E r]
variable (hc : ∀ i j, c i = c j → i = j ∨ r i j ∨ r j i)

private theorem Step.ne {i j : E} {d : ℤ} (h : Step r c i j d) : i ≠ j := by
  rintro rfl
  exact irrefl _ (h.small (by have := h.lo; have := h.hi; have := h.col; omega))

include hc in
private theorem combine {i j k : E} {a b : ℤ} (h : Step r c i j a) (g : Step r c j k b)
    (opp : (a ≤ 0 ∧ 0 ≤ b) ∨ (0 ≤ a ∧ b ≤ 0)) : Step r c i k (a+b) := by
  have hi := h.hi
  have gi := g.hi
  have hl := h.lo
  have gl := g.lo
  have col : ((c i).val + (a+b) - (c k).val) % (3 : ℤ) = 0 := by
    have := h.col
    have := g.col
    omega
  have ne : i ≠ k := by
    rintro rfl
    rcases opp with h' | h'
    · exact g.forward (h.small h'.1)
    · exact h.forward (g.small h'.2)
  have rev : ¬ r k i := by
    intro e
    rcases opp with h' | h'
    · exact g.forward (_root_.trans e (h.small h'.1))
    · exact h.forward (_root_.trans (g.small h'.2) e)
  refine ⟨by omega, by omega, col, rev, ?_⟩
  intro hs
  rcases hs.lt_or_eq with hlt | heq
  · exact _root_.trans (h.small (by omega)) (g.small (by omega))
  · have same : c i = c k := Fin.ext (by omega)
    exact ((hc i k same).resolve_left ne).resolve_right rev

/-- The total gain of a path using only nonpositive steps. -/
private inductive Gain (r : E → E → Prop) (c : E → Fin 3) : E → ℤ → Prop
  | start (i : E) : Gain r c i 0
  | more {i j : E} {d a : ℤ} : Gain r c i a → Step r c i j d → d ≤ 0 → Gain r c j (a-d)

variable [Finite E]

private theorem bounded (i : E) : ∃ b, ∀ m : ℤ, Gain r c i m → m ≤ b := by
  classical
  let := Fintype.ofFinite E
  let past := fun i => Finset.univ.filter fun j => r j i
  have mem (i j) : i ∈ past j ↔ r i j := by simp [past]
  refine ⟨((past i).card : ℤ), ?_⟩
  intro m hm
  induction hm with
  | start => omega
  | @more i j d a _ e hd ih =>
    have hij := e.small hd
    have sub : past i ⊂ past j :=
      ⟨fun k hk => (mem k j).mpr (_root_.trans ((mem k i).mp hk) hij),
        fun h => irrefl _ ((mem i i).mp (h ((mem i j).mpr hij)))⟩
    have := Finset.card_lt_card sub
    have := e.lo
    omega

include hc in
private theorem potentials :
    ∃ H : E → ℤ, ∀ {i j d}, Step r c i j d → H i ≤ H j + d := by
  have maxgain (i : E) := Int.exists_greatest_of_bdd (bounded (r := r) (c := c) i)
    ⟨0, Gain.start _⟩
  choose H hH hmax using maxgain
  have weak : ∀ i m, Gain r c i m → ∀ j d, Step r c i j d → m ≤ H j + d := by
    intro i m hm
    induction hm with
    | start i =>
      intro j d e
      by_cases hd : d ≤ 0
      · have := hmax j _ (.more (.start i) e hd)
        omega
      · have := hmax j _ (.start j)
        omega
    | @more i y a m h g ha ih =>
      intro j d e
      by_cases hd : d ≤ 0
      · have := hmax j _ (.more (.more h g ha) e hd)
        omega
      · have := ih j _ (combine hc g e (Or.inl ⟨ha, by omega⟩))
        omega
  exact ⟨H, fun {i j d} e => weak i _ (hH i) j d e⟩

include hc in
omit [Finite E] in
/-- At a vertex of least potential, a tight incoming and outgoing
step can always be combined. Insert this vertex last. -/
private theorem break_ties (H : E → ℤ) (s : Finset E) :
    ∃ g : E → ℝ, (∀ i ∈ s, g i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ i ∈ s, ∀ j ∈ s, Step r c i j (H i - H j) → g i < g j := by
  classical
  induction s using Finset.induction_on_min_value H with
  | empty => exact ⟨0, by simp⟩
  | insert x s hx hm ih =>
    obtain ⟨g, hg, he⟩ := ih
    let a := s.filter fun i => Step r c i x (H i - H x)
    let b := s.filter fun j => Step r c x j (H x - H j)
    have below : ∀ i ∈ a, ∀ j ∈ b, g i < g j := by
      intro i hi j hj
      obtain ⟨hi, e⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj, e'⟩ := Finset.mem_filter.mp hj
      have h := combine hc e e'
        (Or.inr ⟨sub_nonneg.mpr (hm i hi), sub_nonpos.mpr (hm j hj)⟩)
      rw [sub_add_sub_cancel] at h
      exact he i hi j hj h
    obtain ⟨v, hl, hr⟩ := separate (insert 0 (a.image g)) (insert 1 (b.image g)) (by
      simp only [Finset.mem_insert, Finset.mem_image]
      rintro _ (rfl | ⟨i, hi, rfl⟩) _ (rfl | ⟨j, hj, rfl⟩)
      · exact zero_lt_one
      · exact (hg j (Finset.mem_filter.mp hj).1).1
      · exact (hg i (Finset.mem_filter.mp hi).1).2
      · exact below i hi j hj)
    have ne : ∀ i ∈ s, i ≠ x := fun i hi e => hx (e ▸ hi)
    refine ⟨Function.update g x v, ?_, ?_⟩
    · intro i hi'
      rcases Finset.mem_insert.mp hi' with rfl | hi
      · rw [Function.update_self]
        exact ⟨hl 0 (Finset.mem_insert_self ..), hr 1 (Finset.mem_insert_self ..)⟩
      · rw [Function.update_of_ne (ne i hi)]
        exact hg i hi
    · intro i hi' j hj' e
      rcases Finset.mem_insert.mp hi' with rfl | hi
      · rcases Finset.mem_insert.mp hj' with rfl | hj
        · exact (e.ne rfl).elim
        · rw [Function.update_self, Function.update_of_ne (ne j hj)]
          exact hr (g j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (show j ∈ b from Finset.mem_filter.mpr ⟨hj, e⟩)))
      · rw [Function.update_of_ne (ne i hi)]
        rcases Finset.mem_insert.mp hj' with rfl | hj
        · rw [Function.update_self]
          exact hl (g i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨hi, e⟩)))
        · rw [Function.update_of_ne (ne j hj)]
          exact he i hi j hj e

include hc in
private theorem strict :
    ∃ p : E → ℝ, ∀ {i j d}, Step r c i j d → p i < p j + d := by
  let := Fintype.ofFinite E
  obtain ⟨H, hH⟩ := potentials hc
  obtain ⟨g, hg, he⟩ := break_ties hc H Finset.univ
  simp only [Finset.mem_univ, forall_const] at hg he
  refine ⟨fun i => (H i : ℝ) + g i, ?_⟩
  intro i j d e
  rcases (hH e).lt_or_eq with h | h
  · have hl : (H i : ℝ) + 1 ≤ H j + (d : ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [(hg i).2, (hg j).1]
  · rw [show d = H i - H j by omega] at e
    have heq : (H i : ℝ) = H j + (d : ℝ) := by exact_mod_cast h
    linarith [he i j e]

/-! ## Reading the labels once around the circle -/

private def gap (c : E → Fin 3) (i j : E) : ℤ :=
  ((c j).val - (c i).val : ℤ) % 3

include hc in
omit [Finite E] [IsStrictOrder E r] in
private theorem gap_bounds {i j : E} (hne : i ≠ j) (hij : ¬r i j) (hji : ¬r j i) :
    1 ≤ gap c i j ∧ gap c i j ≤ 2 ∧ gap c i j + gap c j i = 3 := by
  have : c i ≠ c j := fun e => hji (((hc i j e).resolve_left hne).resolve_left hij)
  unfold gap
  omega

include hc in
omit [Finite E] [IsStrictOrder E r] in
private theorem gap_step {i j : E} (hne : i ≠ j) (hij : ¬r i j) (hji : ¬r j i) :
    Step r c i j (gap c i j) := by
  obtain ⟨h₁, h₂, _⟩ := gap_bounds hc hne hij hji
  exact ⟨by omega, h₂, by unfold gap; omega, hji, fun h => by omega⟩

omit [Finite E] in
private theorem same_fraction (c : E → Fin 3) (i j : E) (p : ℝ) :
    Int.fract ((p + (c i).val + gap c i j)/3) =
      Int.fract ((p + (c j).val)/3) := by
  have h : (c i).val + gap c i j = ((c j).val : ℤ) ∨
      (c i).val + gap c i j = ((c j).val : ℤ) + 3 := by unfold gap; omega
  rcases h with h | h
  · have e : ((c i).val : ℝ) + gap c i j = (c j).val := by exact_mod_cast h
    rw [add_assoc, e]
  · have e : ((c i).val : ℝ) + gap c i j = (c j).val + (3 : ℝ) := by exact_mod_cast h
    rw [add_assoc, e, show (p + ((c j).val + 3))/3 = (p + (c j).val)/3 + 1 by ring,
      Int.fract_add_one]

private theorem turn {z a b : ℝ} (hza : z < a) (hab : a < b) (hbz : b < z+1) :
    (Int.fract a < Int.fract b ∧ Int.fract b < Int.fract z) ∨
    (Int.fract b < Int.fract z ∧ Int.fract z < Int.fract a) ∨
    (Int.fract z < Int.fract a ∧ Int.fract a < Int.fract b) := by
  have h₁ := Int.floor_mono hza.le
  have h₂ := Int.floor_mono hab.le
  have h₃ := Int.floor_mono hbz.le
  rw [Int.floor_add_one] at h₃
  simp only [← Int.self_sub_floor]
  rcases h₁.lt_or_eq with h | h
  · rw [show ⌊a⌋ = ⌊z⌋ + 1 by omega, show ⌊b⌋ = ⌊z⌋ + 1 by omega]
    push_cast
    exact Or.inl ⟨by linarith, by linarith⟩
  · rw [← h]
    rcases h₂.lt_or_eq with h' | h'
    · rw [show ⌊b⌋ = ⌊z⌋ + 1 by omega]
      push_cast
      exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · rw [← h', ← h]
      exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

include hc in
/-- Every finite strict order covered by three chains occurs over a spatial
circle. The chains may be empty. No sites or dates are prescribed. -/
theorem of_three_chains : OccursOver (AddCircle (1 : ℝ)) r := by
  obtain ⟨p, hp⟩ := strict hc
  let u := fun i => Int.fract ((p i + (c i).val)/3)
  obtain ⟨f, hf⟩ := number u
  apply sweep_iff.mpr
  refine ⟨f, ?_⟩
  intro a b z rab naz nza nbz nzb
  have za : z ≠ a := fun e => nzb (e ▸ rab)
  have zb : z ≠ b := fun e => naz (e ▸ rab)
  have hza := hp (gap_step hc za nza naz)
  have hbz := hp (gap_step hc zb.symm nbz nzb)
  obtain ⟨ba, ea, _⟩ := gap_bounds hc za nza naz
  obtain ⟨bb, eb, hsum⟩ := gap_bounds hc zb nzb nbz
  have step : Step r c a b (gap c z b - gap c z a) :=
    ⟨by omega, by omega, by unfold gap; omega, asymm rab, fun _ => rab⟩
  have hab := hp step
  rw [Int.cast_sub] at hab
  have hs : (gap c z b : ℝ) + gap c b z = 3 := by exact_mod_cast hsum
  have h := turn (z := (p z + (c z).val)/3) (a := (p a + (c z).val + gap c z a)/3)
    (b := (p b + (c z).val + gap c z b)/3) (by linarith) (by linarith) (by linarith)
  simp only [same_fraction] at h
  rcases h with h | h | h
  · exact Or.inl ⟨hf h.1, hf h.2⟩
  · exact Or.inr (Or.inl ⟨hf h.1, hf h.2⟩)
  · exact Or.inr (Or.inr ⟨hf h.1, hf h.2⟩)

/-! ## The read outcomes of a world on at most three lines -/

theorem shortest_paths : ShortestPaths (AddCircle (1 : ℝ)) := by
  intro x y
  rw [dist_comm, dist_eq_norm]
  obtain ⟨r, hr, hr'⟩ := AddCircle.exists_coe_eq_abs (y-x)
  let a := fun u : ℝ => if 0 ≤ r then u else -u
  have he : a ‖y-x‖ = r := by
    rw [← hr']
    unfold a
    split
    · exact abs_of_nonneg ‹_›
    · rw [abs_of_neg (by linarith : r < 0), neg_neg]
  refine ⟨fun u => x + ↑(a u), by simp [a],
    by dsimp only; rw [he, hr, add_comm, sub_add_cancel], ?_⟩
  intro u hu v hv
  rw [dist_add_left, dist_eq_norm, ← AddCircle.coe_sub]
  have h : |a u - a v| = |v - u| := by
    unfold a
    split
    · exact abs_sub_comm _ _
    · rw [neg_sub_neg]
  rw [AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero |>.mpr ?_, h]
  rw [h]
  apply le_trans _ (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := y-x))
  exact abs_le.mpr ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩

/-- Restrict the moving world to the specified family of bodies. -/
noncomputable def onCircle (M : World) (B : M.Line → Body (AddCircle (1 : ℝ))) : World where
  Line := M.Line
  nonempty := M.nonempty
  clock i := (World.moving (AddCircle (1 : ℝ))).clock (B i)
  clock_isOpen _ := isOpen_univ
  clock_ordConnected _ := Set.ordConnected_univ
  clock_nonempty _ := Set.univ_nonempty
  arr i j := (World.moving (AddCircle (1 : ℝ))).arr (B i) (B j)
  arr_self i := (World.moving (AddCircle (1 : ℝ))).arr_self (B i)
  arr_isArrival i j := (World.moving (AddCircle (1 : ℝ))).arr_isArrival (B i) (B j)
  relay i j k := (World.moving (AddCircle (1 : ℝ))).relay (B i) (B j) (B k)

variable {M : World}

/-- Even when several chains use one physical line, its marks can all
be placed on a single moving body. -/
theorem copy_pattern (c : M.Line ↪ Fin 3) {Q : Pattern} (h : Occurs Q M) :
    ∃ B, Occurs Q (onCircle M B) := by
  obtain ⟨O, hgen⟩ := h.exists_generic
  let p := fun e => O.line (Q.chain e)
  let r := fun e f => M.arr _ (p f) (O.time e) < O.time f
  have : IsStrictOrder Q.Event r :=
    { irrefl := fun e => by simp [r, p, M.arr_self]
      trans := fun _ _ _ h h' => (M.arr_le_of_arr_le (le_of_lt h) _).trans_lt h' }
  have hc : ∀ e f, p e = p f → e = f ∨ r e f ∨ r f e := by
    intro e f he
    by_cases hef : e = f
    · exact Or.inl hef
    right
    rcases lt_or_gt_of_ne (hgen e f hef) with h' | h'
    · exact Or.inl h'
    · exact Or.inr ((M.arr_lt_iff he.symm).mpr ((M.lt_arr_iff he).mp h'))
  obtain ⟨t, x, hreach, hmiss⟩ := of_three_chains (r := r) (c := fun e => c (p e))
    (fun e f eq => hc e f (c.injective eq))
  have ht : ∀ {i j}, r i j → t i < t j := by
    intro i j e
    exact sub_pos.mp (dist_nonneg.trans_lt (hreach i j e))
  have bodies : ∀ a, ∃ b : Body (AddCircle (1 : ℝ)),
      ∀ i : {i // p i = a}, b.pos (t i) = x i := by
    intro a
    refine exists_body_through shortest_paths (fun i : {i // p i = a} => t i)
      (fun i => x i) ?_ ?_
    · intro i j hij
      rcases hc i j (i.2.trans j.2.symm) with e | e | e
      · exact (hij.ne (congrArg t e)).elim
      · exact hreach i j e
      · exact (hij.not_ge (ht e).le).elim
    · intro i j hij
      rcases hc i j (i.2.trans j.2.symm) with e | e | e
      · exact congrArg x e
      · exact ((ht e).ne hij).elim
      · exact ((ht e).ne hij.symm).elim
  choose B hB using bodies
  have hb : ∀ i, (B (p i)).pos (t i) = x i := fun i => hB (p i) ⟨i, rfl⟩
  refine ⟨B, ⟨⟨O.line, fun i => ⟨t i, trivial⟩, ?_, ?_, ?_⟩⟩⟩
  · intro i j e hij
    exact ht ((M.arr_lt_iff (congrArg O.line e)).mpr (O.time_lt i j e hij))
  · intro i j e
    apply WithTop.coe_lt_coe.mpr
    change (B (p i)).arrive (B (p j)) (t i) < t j
    rw [Body.arrive_lt_iff, hb, hb]
    exact hreach i j (O.reaches i j e)
  · intro i j e
    apply WithTop.coe_lt_coe.mpr
    change t j < (B (p i)).arrive (B (p j)) (t i)
    rw [Body.lt_arrive_iff, hb, hb]
    by_cases h' : r j i
    · exact lt_of_lt_of_le (sub_neg.mpr (ht h')) dist_nonneg
    · exact (abs_lt.mp (hmiss i j (fun e' => Q.misses_ne i j e (congrArg Q.chain e'))
        (O.misses i j e).not_gt h')).2

/-- For each program outcome we may choose a fresh family of at most
three bodies. This includes source worlds with horizons. -/
theorem copy_reads (c : M.Line ↪ Fin 3) {P : Program} {v : P.Op → ℕ} (h : Possible M P v) :
    ∃ B, Possible (onCircle M B) P v := by
  obtain ⟨Q, hQ, k⟩ := exists_pattern h
  obtain ⟨B, hB⟩ := copy_pattern c hQ
  exact ⟨B, k _ hB⟩

end PhysicalMemory.CircleOrders
