module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinguishable states with identical local records

Finite ensembles of unnormalized complex vectors represent the states.
Use an explicit basis of signed flips on a binary product. This works
for mixed quantum states and for classical distributions with any bias.
See LOCAL-STATES.md.
-/

@[expose] public section

noncomputable section

namespace PhysicalMemory.Knowledge.LocalStates

open Finset
open scoped ComplexConjugate

abbrev Bits (I : Type) := I → Bool
abbrev Label (I : Type) := Bits I × Bits I
abbrev Ensemble (I R : Type) := R → Bits I → ℂ

variable {I R M : Type}

def flip (x u : Bits I) : Bits I := fun i ↦ x i ^^ u i

private theorem unflip (x u : Bits I) : flip (flip x u) u = x := by
  funext i
  simp [flip]

private def shift (u : Bits I) : Bits I ≃ Bits I :=
  ⟨fun x ↦ flip x u, fun x ↦ flip x u, fun x ↦ unflip x u, fun x ↦ unflip x u⟩

def sign (x y : Bool) : ℝ := if x && y then -1 else 1

variable [Fintype I]

def walsh (x y : Bits I) : ℝ := ∏ i, sign (x i) (y i)

private theorem add_sign (x y z : Bits I) :
    walsh x (flip y z) = walsh x y * walsh x z := by
  unfold walsh
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [flip]
  cases x i <;> cases y i <;> cases z i <;> norm_num [sign]

private theorem swap_sign (x y : Bits I) : walsh x y = walsh y x := by
  unfold walsh
  refine prod_congr rfl fun i _ ↦ ?_
  simp [sign, Bool.and_comm]

private theorem empty_sign (x : Bits I) : walsh x (fun _ ↦ false) = 1 := by
  simp [walsh,sign]

variable [DecidableEq I]

private theorem walsh_sum (x y : Bits I) :
    ∑ z : Bits I, walsh z x * walsh z y =
      if x = y then (Fintype.card (Bits I) : ℝ) else 0 := by
  have eq : (∑ z : Bits I, walsh z x * walsh z y) =
      ∏ i, ∑ b : Bool, sign b (x i) * sign b (y i) := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun z _ ↦ by rw [walsh, walsh, prod_mul_distrib]
  rw [eq]
  split
  next h =>
    subst y
    have two (b : Bool) : ∑ j : Bool, sign j b * sign j b = 2 := by
      cases b <;> norm_num [Fintype.sum_bool,sign]
    simp only [two]
    simp [Bits]
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! he
      exact h (funext he)
    apply prod_eq_zero (mem_univ i)
    cases ex : x i <;> cases ey : y i <;>
      simp [ex,ey] at hi <;> norm_num [Fintype.sum_bool,sign]

private def transform (f : Bits I → ℂ) (z : Bits I) : ℂ :=
  ∑ y, (walsh z y : ℂ) * f y

private theorem shifted (f g : Bits I → ℂ) (u : Bits I) :
    ∑ z, (walsh z u : ℂ) * (transform f z * conj (transform g z)) =
      (Fintype.card (Bits I) : ℂ) * ∑ y, f y * conj (g (flip y u)) := by
  simp only [transform, map_sum, map_mul, Complex.conj_ofReal, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm]
  have inner (b : Bits I) :
      (∑ z, (walsh z u : ℂ) * (walsh z y * f y * (walsh z b * conj (g b)))) =
      ((∑ z, walsh z (flip y u) * walsh z b : ℝ) : ℂ) * (f y * conj (g b)) := by
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [add_sign, Complex.ofReal_mul]
    ring
  simp_rw [inner, walsh_sum]
  rw [sum_eq_single (flip y u)]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

variable [Fintype R]

/-- Density matrix in Gram form. An ensemble can include zero columns. -/
def density (v : Ensemble I R) (a b : Bits I) : ℂ :=
  ∑ r, v r a * conj (v r b)

/-- Each input has total probability one. -/
def Normalized (v : Ensemble I R) : Prop :=
  ∑ a, density v a a = 1

/-- Orthogonal supports. No component for one message has any overlap
with a component for another. -/
def Distinct (v : M → Ensemble I R) : Prop :=
  ∀ x y, x ≠ y → ∀ r s, ∑ a, v x r a * conj (v y s a) = 0

/-- Slots outside Q carry classical bits. -/
def ClassicalOn (Q : Set I) (v : Ensemble I R) : Prop :=
  ∀ a b, (∃ i, i ∉ Q ∧ a i ≠ b i) → density v a b = 0

/-- Coefficient in the signed flip basis, with an immaterial phase
relative to the Hermitian Pauli convention. -/
private def coeff (v : Ensemble I R) (p : Label I) : ℂ :=
  transform (fun a ↦ density v a (flip a p.1)) p.2

/-- A character of the label group, indexed by two binary strings. -/
def character (u v : Bits I) (p : Label I) : ℝ :=
  walsh p.1 v * walsh p.2 u

omit [Fintype I] [DecidableEq I] in
private theorem flip_exchange (x u y : Bits I) :
    flip (flip x u) (flip y x) = flip y u := by
  funext i
  simp only [flip]
  cases x i <;> cases y i <;> cases u i <;> rfl

omit [Fintype I] [DecidableEq I] in
private theorem flip_cancel (x y : Bits I) : flip x (flip y x) = y := by
  funext i
  simp only [flip]
  cases x i <;> cases y i <;> rfl

private def overlap (a b : Ensemble I R) (u v : Bits I) (r s : R) : ℂ :=
  ∑ y, (walsh y v : ℂ) * a r y * conj (b s (flip y u))

/-- Change from a displacement to the second matrix index, then sum
the Gram entries. -/
private theorem gram (a b : Ensemble I R) (u v : Bits I) :
    (∑ f, (walsh f v : ℂ) * ∑ y, density a y (flip y f) *
      conj (density b (flip y u) (flip (flip y u) f))) =
    ∑ r, ∑ s, (Complex.normSq (overlap a b u v r s) : ℂ) := by
  simp only [mul_sum, Complex.normSq_eq_conj_mul_self, overlap, map_sum, map_mul,
    Complex.conj_ofReal, starRingEnd_self_apply]
  rw [sum_comm]
  have inner (y : Bits I) :
      (∑ f, (walsh f v : ℂ) * (density a y (flip y f) *
        conj (density b (flip y u) (flip (flip y u) f)))) =
      ∑ z, ∑ r, ∑ s,
        ((walsh z v : ℂ) * conj (a r z) * b s (flip z u)) *
        (walsh y v * a r y * conj (b s (flip y u))) := by
    rw [← Equiv.sum_comp (shift y)]
    refine sum_congr rfl fun z _ ↦ ?_
    change (walsh (flip z y) v : ℂ) * (density a y (flip y (flip z y)) *
      conj (density b (flip y u) (flip (flip y u) (flip z y)))) = _
    rw [flip_exchange,flip_cancel,swap_sign,add_sign,swap_sign v z,swap_sign v y]
    simp only [density,map_sum,map_mul,starRingEnd_self_apply,Complex.ofReal_mul,sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  simp_rw [inner]
  simp only [sum_mul]
  have exchange (f : Bits I → Bits I → R → R → ℂ) :
       (∑ y, ∑ z, ∑ r, ∑ s, f y z r s) = ∑ r, ∑ s, ∑ y, ∑ z, f y z r s := by
    simpa only [Fintype.sum_prod_type] using sum_comm (s := univ) (t := univ)
      (f := fun (yz : Bits I × Bits I) (rs : R × R) ↦ f yz.1 yz.2 rs.1 rs.2)
  rw [exchange]

private theorem correlation (a b : Ensemble I R) (u v : Bits I) :
    ∑ p, (character u v p : ℂ) * (coeff a p * conj (coeff b p)) =
      (Fintype.card (Bits I) : ℂ) *
      ∑ r, ∑ s, (Complex.normSq (overlap a b u v r s) : ℂ) := by
  rw [Fintype.sum_prod_type, ← gram]
  have by_flip (f : Bits I) :
      (∑ z, (character u v (f,z) : ℂ) * (coeff a (f,z) * conj (coeff b (f,z)))) =
      (Fintype.card (Bits I) : ℂ) * (walsh f v * ∑ y, density a y (flip y f) *
        conj (density b (flip y u) (flip (flip y u) f))) := by
    simp only [character, Complex.ofReal_mul, coeff, mul_assoc]
    rw [← mul_sum, shifted]
    ring
  simp_rw [by_flip, mul_sum]

/-- Character, optionally multiplied by the sign of transposition.
The two cases give the usual and shadow inequalities. -/
def kernel (trans : Bool) (u v : Bits I) (p : Label I) : ℝ :=
  (if trans then walsh p.1 p.2 else 1) * character u v p

private def change (trans : Bool) (a : Ensemble I R) : Ensemble I R :=
  if trans then fun r y ↦ conj (a r y) else a

private theorem transpose_coeff (trans : Bool) (a : Ensemble I R) (p : Label I) :
    coeff (change trans a) p =
      ((if trans then walsh p.1 p.2 else 1 : ℝ) : ℂ) * coeff a p := by
  cases trans
  · simp [change]
  · simp only [coeff,transform,change,ite_true]
    rw [← Equiv.sum_comp (shift p.1), mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    change (walsh p.2 (flip y p.1) : ℂ) *
      density (fun r x ↦ conj (a r x)) (flip y p.1) (flip (flip y p.1) p.1) = _
    rw [unflip, add_sign, swap_sign p.2 p.1]
    simp only [density,starRingEnd_self_apply,Complex.ofReal_mul,mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring

private theorem positive (a : Ensemble I R) (trans : Bool) (u v : Bits I) :
    0 ≤ ∑ p, kernel trans u v p * Complex.normSq (coeff a p) := by
  have eq := correlation (change trans a) a u v
  have he := congrArg Complex.re eq
  simp only [transpose_coeff, ← mul_assoc, ← Complex.ofReal_mul] at he
  simp only [mul_assoc (Complex.ofReal _), Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at he
  unfold kernel
  simp_rw [mul_comm (if trans then _ else (1:ℝ)) (character u v _)]
  rw [he]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    Complex.normSq_nonneg _)

private theorem orthogonal {v : M → Ensemble I R} (h : Distinct v) {x y : M} (hne : x ≠ y) :
    ∑ p, coeff (v x) p * conj (coeff (v y) p) = 0 := by
  let o : Bits I := fun _ ↦ false
  have he (r s : R) : overlap (v x) (v y) o o r s = 0 := by
    have hflip (a : Bits I) : flip a (fun _ ↦ false) = a := by funext i; simp [flip]
    simpa [overlap,o,empty_sign,hflip] using h x y hne r s
  simpa [he,character,o,empty_sign] using correlation (v x) (v y) o o

/-- Entry at (a,b) after tracing out the slots outside S. -/
def reduced (v : Ensemble I R) (S : Finset I) (a b : S → Bool) : ℂ :=
  ∑ y : Bits I, if (fun i : S ↦ y i) = a then
      density v y (fun i ↦ if h : i ∈ S then b ⟨i,h⟩ else y i) else 0

def supp (p : Label I) : Finset I := univ.filter fun i ↦ p.1 i || p.2 i

def emptyLabel (I : Type) : Label I := (fun _ ↦ false, fun _ ↦ false)

omit [DecidableEq I] in
private theorem outside {p : Label I} {S : Finset I} (hp : supp p ⊆ S) {i : I} (hi : i ∉ S) :
    p.1 i = false ∧ p.2 i = false := by
  have h : i ∉ supp p := fun h ↦ hi (hp h)
  simpa [supp] using h

private theorem from_reduced (v : Ensemble I R) {S : Finset I} {p : Label I}
    (hp : supp p ⊆ S) :
    coeff v p = ∑ a : S → Bool,
      (walsh p.2 (fun i ↦ if h : i ∈ S then a ⟨i,h⟩ else false) : ℂ) *
        reduced v S a (fun i ↦ a i ^^ p.1 i) := by
  simp only [coeff, transform, reduced, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun (a : S → Bool) (y : Bits I) ↦ _)]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_eq_single (fun i : S ↦ y i)]
  · rw [ite_eq_left rfl]
    congr 2
    · exact prod_congr rfl fun i _ ↦ by
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [sign, (outside hp hi).2]
    · funext i
      by_cases hi : i ∈ S
      · simp [flip,hi]
      · simp [flip,hi,(outside hp hi).1]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private theorem classical_zero {v : Ensemble I R} {Q : Set I} (hc : ClassicalOn Q v)
    {p : Label I} {i : I} (hi : i ∉ Q) (hf : p.1 i = true) : coeff v p = 0 := by
  refine sum_eq_zero fun y _ ↦ ?_
  dsimp
  rw [hc y (flip y p.1) ⟨i, hi, by simp [flip,hf]⟩, mul_zero]

private theorem unit {v : Ensemble I R} (h : Normalized v) : coeff v (emptyLabel I) = 1 := by
  have hz (y : Bits I) : walsh (fun _ ↦ false) y = 1 := by rw [swap_sign, empty_sign]
  have hflip (y : Bits I) : flip y (fun _ ↦ false) = y := by funext i; simp [flip]
  simpa only [Normalized,coeff,emptyLabel,transform,hz,Complex.ofReal_one,one_mul,hflip] using h

variable [Fintype M]

private theorem complex_square (f : M → ℂ) :
    Complex.normSq (∑ x, f x) ≤ Fintype.card M * ∑ x, Complex.normSq (f x) := by
  simpa only [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, sum_add_distrib,
    mul_add, sq, card_univ] using add_le_add
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ (f i).re))
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ (f i).im))

private theorem sum_orthogonal {v : M → Ensemble I R} (h : Distinct v) :
    ∑ p, Complex.normSq (∑ x, coeff (v x) p) =
      ∑ p, ∑ x, Complex.normSq (coeff (v x) p) := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.mul_conj,map_sum,sum_mul]
  rw [sum_comm, sum_comm (f := fun p x ↦ coeff (v x) p * conj (coeff (v x) p))]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [mul_sum]
  rw [sum_comm, sum_eq_single x]
  · intro y _ hy
    exact orthogonal h (Ne.symm hy)
  · simp

omit [DecidableEq I] in
private theorem character_sq (u v : Bits I) (p : Label I) : character u v p * character u v p = 1 := by
  have w (x y : Bits I) : walsh x y * walsh x y = 1 := by
    rw [← add_sign]
    have e : flip y y = fun _ ↦ false := by funext i; simp [flip]
    rw [e,empty_sign]
  rw [character,mul_mul_mul_comm,w,w,one_mul]

omit [DecidableEq I] in
private theorem kernel_le (trans : Bool) (u v : Bits I) (p : Label I) :
    kernel trans u v p ≤ 1 := by
  have e : kernel trans u v p * kernel trans u v p = 1 := by
    rw [kernel,mul_mul_mul_comm,character_sq,mul_one]
    split
    · rw [← add_sign]
      have e : flip p.2 p.2 = fun _ ↦ false := by funext i; simp [flip]
      rw [e,empty_sign]
    · simp
  nlinarith [sq_nonneg (kernel trans u v p - 1)]

omit [DecidableEq I] in
private theorem empty_character (u v : Bits I) : character u v (emptyLabel I) = 1 := by
  rw [character,emptyLabel,swap_sign,empty_sign,swap_sign,empty_sign,one_mul]

omit [DecidableEq I] in
private theorem empty_kernel (trans : Bool) (u v : Bits I) :
    kernel trans u v (emptyLabel I) = 1 := by
  simp [kernel,empty_character,show walsh (emptyLabel I).1 (emptyLabel I).2 = 1 from empty_sign _]

/-- A nonnegative array with nonnegative Fourier and shadow transforms. The first component
of a label records flips, forbidden on classical slots. -/
structure Spectrum (Q : Set I) (F : Set (Finset I)) (A : Label I → ℝ) : Prop where
  nonnegative : ∀ p, 0 ≤ A p
  unit : A (emptyLabel I) = 1
  classical : ∀ p i, i ∉ Q → p.1 i = true → A p = 0
  vanish : ∀ S ∈ F, ∀ p, supp p ⊆ S → p ≠ emptyLabel I → A p = 0
  inequalities : ∀ trans u v, 0 ≤ ∑ p, kernel trans u v p * A p

private theorem no_variance (f : M → ℂ) (h : ∀ x y, f x = f y) [Nonempty M] :
    Fintype.card M * (∑ x, Complex.normSq (f x)) - Complex.normSq (∑ x, f x) = 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have he : f = fun _ ↦ f x := funext fun y ↦ h y x
  rw [he]
  simp [Complex.normSq_apply]
  ring

/-- For orthogonal normalized states with identical reductions on a family F,
there is a spectrum of total mass the number of messages. No condition on the
average state is required. -/
theorem spectrum [Nonempty M] (Q : Set I) (F : Set (Finset I))
    (v : M → Ensemble I R) (hn : ∀ x, Normalized (v x)) (hd : Distinct v)
    (hc : ∀ x, ClassicalOn Q (v x))
    (hl : ∀ S ∈ F, ∀ x y, reduced (v x) S = reduced (v y) S) :
    ∃ A, Spectrum Q F A ∧ ∑ p, A p = Fintype.card M := by
  classical
  let B (p : Label I) := ∑ x, Complex.normSq (coeff (v x) p)
  let D (p : Label I) := Complex.normSq (∑ x, coeff (v x) p)
  let Z := ∑ p, B p
  let W (p : Label I) := (Fintype.card M : ℝ) * B p - D p
  have he : ∑ p, D p = Z := sum_orthogonal hd
  have hZ : 0 < Z := by
    refine sum_pos' (fun _ _ ↦ sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨emptyLabel I, mem_univ _, ?_⟩
    unfold B
    simp [unit (hn _),Fintype.card_pos]
  have same (p : Label I) (h : ∀ x y, coeff (v x) p = coeff (v y) p) : W p = 0 :=
    no_variance (fun x ↦ coeff (v x) p) h
  have w₀ : W (emptyLabel I) = 0 := same _ fun x y ↦ by rw [unit (hn x), unit (hn y)]
  refine ⟨fun p ↦ (if p = emptyLabel I then 1 else 0) + W p / Z, ?_, ?_⟩
  · constructor
    · intro p
      exact add_nonneg (by split <;> norm_num)
        (div_nonneg (sub_nonneg.mpr (complex_square fun x ↦ coeff (v x) p)) hZ.le)
    · simp [w₀]
    · intro p i hi hf
      have hp : p ≠ emptyLabel I := by rintro rfl; cases hf
      have hw : W p = 0 := same p fun x y ↦ by
        rw [classical_zero (hc x) hi hf, classical_zero (hc y) hi hf]
      simp [hp, hw]
    · intro S hS p hs hp
      have hw : W p = 0 := same p fun x y ↦ by
        rw [from_reduced (v x) hs, from_reduced (v y) hs, hl S hS x y]
      simp [hp,hw]
    · intro trans u w
      have hb : 0 ≤ ∑ p, kernel trans u w p * B p := by
        simp only [B, mul_sum]
        rw [sum_comm]
        exact sum_nonneg fun x _ ↦ positive (v x) trans u w
      have hlower : ∑ p, kernel trans u w p * D p ≤ Z := by
        rw [← he]
        exact sum_le_sum fun p _ ↦
          mul_le_of_le_one_left (Complex.normSq_nonneg _) (kernel_le _ _ _ _)
      have hw : -Z ≤ ∑ p, kernel trans u w p * W p := by
        simp only [W,mul_sub,mul_left_comm (kernel trans u w _) (Fintype.card M : ℝ),
          sum_sub_distrib, ← mul_sum]
        linarith only [hlower, mul_nonneg (by positivity : (0:ℝ) ≤ Fintype.card M) hb]
      simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq',
        mem_univ, ite_true, empty_kernel, ← mul_div_assoc, ← sum_div]
      linarith only [show -1 ≤ (∑ p, kernel trans u w p * W p) / Z from
        (le_div_iff₀ hZ).mpr (by simpa using hw)]
  · have hw : ∑ p, W p = ((Fintype.card M : ℝ) - 1) * Z := by
      simp only [W, sum_sub_distrib, ← mul_sum, he, sub_mul, one_mul]
      rfl
    rw [sum_add_distrib, ← sum_div, hw, mul_div_cancel_right₀ _ hZ.ne']
    simp

private def single (i : I) : Bits I := fun j ↦ if j = i then true else false

private theorem at_single (p : Bits I) (i : I) :
    walsh p (single i) = sign (p i) true := by
  rw [walsh,prod_eq_single i]
  · simp [single]
  · intro j _ hj
    simp [single,hj,sign]
  · simp

/-- Probability of a nonidentity label in a uniform draw at a slot. -/
def price (Q : Set I) (i : I) : ℝ := by
  classical
  exact if i ∈ Q then 3/4 else 1/2

variable {Q : Set I} {F : Set (Finset I)} {A : Label I → ℝ}

theorem Spectrum.fourier (h : Spectrum Q F A) (u v : Bits I) :
    0 ≤ ∑ p, character u v p * A p := by
  simpa [kernel] using h.inequalities false u v

private def cut (A : Label I → ℝ) (a b : Bits I) (p : Label I) : ℝ :=
  ((1 + character a b p)/2) * A p

private theorem Spectrum.cut_char (h : Spectrum Q F A) (a b : Bits I) :
    Spectrum Q F (cut A a b) ∧ (1:ℝ)/2 * (∑ p, A p) ≤ ∑ p, cut A a b p := by
  have average (trans : Bool) (u v : Bits I) :
      ∑ p, kernel trans u v p * cut A a b p =
        ((∑ p, kernel trans u v p * A p) + ∑ p, kernel trans (flip u a) (flip v b) p * A p)/2 := by
    rw [← sum_add_distrib,sum_div]
    exact sum_congr rfl fun p _ ↦ by simp only [cut,kernel,character,add_sign]; ring
  constructor
  · constructor
    · intro p
      exact mul_nonneg (by nlinarith [character_sq a b p, sq_nonneg (character a b p + 1)])
        (h.nonnegative p)
    · norm_num [cut,empty_character,h.unit]
    · intro p i hi hf
      simp [cut,h.classical p i hi hf]
    · intro s hs p hp hn
      simp [cut,h.vanish s hs p hp hn]
    · intro trans u v
      rw [average]
      exact div_nonneg (add_nonneg (h.inequalities _ _ _) (h.inequalities _ _ _)) (by norm_num)
  · refine le_trans (le_add_of_nonneg_right
      (div_nonneg (h.fourier a b) (by norm_num : (0:ℝ) ≤ 2))) ?_
    rw [mul_sum,sum_div,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun p _ ↦ by unfold cut; ring)

/-- Keep the labels which are zero on every slot of S. -/
def keep (A : Label I → ℝ) (S : Finset I) (p : Label I) : ℝ :=
  if Disjoint (supp p) S then A p else 0

/-- Mass at zero on S for the uniform distribution of allowed labels. -/
def fraction (Q : Set I) (S : Finset I) : ℝ := ∏ i ∈ S, (1 - price Q i)

theorem Spectrum.shorten (h : Spectrum Q F A) (S : Finset I) :
    Spectrum Q F (keep A S) ∧ fraction Q S * (∑ p, A p) ≤ ∑ p, keep A S p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have e : keep A ∅ = A := funext fun _ ↦ by simp [keep]
    simpa [e,fraction] using h
  | @insert i S hi ih =>
    let o : Bits I := fun _ ↦ false
    obtain ⟨h₁,t₁⟩ := ih.1.cut_char (single i) o
    rw [fraction,prod_insert hi, mul_assoc]
    by_cases hq : i ∈ Q
    · have e : keep A (insert i S) = cut (cut (keep A S) (single i) o) o (single i) := by
        funext p
        simp only [keep,disjoint_insert_right,cut,character,at_single,o,empty_sign]
        cases hx : p.1 i <;> cases hz : p.2 i <;>
          simp [supp,hx,hz,sign]
      rw [e,price,ite_eq_left hq]
      obtain ⟨h₂,t₂⟩ := h₁.cut_char o (single i)
      refine ⟨h₂,?_⟩
      change (1 - 3/4) * (fraction Q S * _) ≤ _
      linarith only [ih.2,t₁,t₂]
    · have e : keep A (insert i S) = cut (keep A S) (single i) o := by
        funext p
        simp only [keep,disjoint_insert_right,cut,character,at_single,o,empty_sign]
        cases hx : p.1 i
        · cases hz : p.2 i <;> simp [supp,hx,hz,sign]
        · simp [h.classical p i hq hx]
      rw [e,price,ite_eq_right hq]
      refine ⟨h₁,?_⟩
      change (1 - 1/2) * (fraction Q S * _) ≤ _
      linarith only [ih.2,t₁]

variable {J : Type} [Fintype J]

/-- A coverage function. Pay w j once if T meets the set B j. -/
def cost (B : J → Finset I) (w : J → ℝ) (T : Finset I) : ℝ :=
  ∑ j, if Disjoint T (B j) then 0 else w j

theorem Spectrum.bound (h : Spectrum Q F A)
    (B : J → Finset I) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (d : ℝ)
    (test : ∀ T, cost B w T < d → ∃ S ∈ F, T ⊆ S) :
    d * ((∑ p, A p) - 1) ≤ (∑ p, A p) * ∑ j, w j * (1 - fraction Q (B j)) := by
  classical
  have lower : d * ((∑ p, A p) - 1) ≤ ∑ p, cost B w (supp p) * A p := by
    have e : (∑ p, if p = emptyLabel I then A p else 0) = 1 := by simp [h.unit]
    rw [← e, ← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun p _ ↦ ?_
    by_cases hz : p = emptyLabel I
    · subst p
      simp [cost,supp,emptyLabel]
    rw [ite_eq_right hz, sub_zero]
    by_cases ht : cost B w (supp p) < d
    · obtain ⟨S,hS,hs⟩ := test _ ht
      simp [h.vanish S hS p hs hz]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt ht) (h.nonnegative p)
  refine lower.trans ?_
  unfold cost
  simp_rw [sum_mul (s := univ) (f := fun j ↦ if Disjoint (supp _) (B j) then 0 else w j)]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have e (p : Label I) : (if Disjoint (supp p) (B j) then 0 else w j) * A p =
      w j * (A p - keep A (B j) p) := by
    unfold keep
    split <;> simp
  simp_rw [e]
  rw [← mul_sum,sum_sub_distrib]
  linarith only [mul_le_mul_of_nonneg_left (h.shorten (B j)).2 (hw j)]

/-- Any family covering all sets of cost below d obeys the corresponding
weighted bound. The sets charging for access may overlap. -/
theorem weighted_bound [Nonempty M] (Q : Set I) (F : Set (Finset I))
    (v : M → Ensemble I R) (hn : ∀ x, Normalized (v x)) (hd : Distinct v)
    (hc : ∀ x, ClassicalOn Q (v x))
    (hl : ∀ S ∈ F, ∀ x y, reduced (v x) S = reduced (v y) S)
    (B : J → Finset I) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (d : ℝ)
    (test : ∀ T, cost B w T < d → ∃ S ∈ F, T ⊆ S) :
    d * ((Fintype.card M : ℝ) - 1) ≤ Fintype.card M * ∑ j, w j * (1 - fraction Q (B j)) := by
  obtain ⟨A,h,eq⟩ := spectrum Q F v hn hd hc hl
  simpa only [eq] using h.bound B w hw d test

/-- The all-small-sets bound for any mixture of bits and qubits. -/
theorem bound [Nonempty M] (Q : Set I) (t : ℕ)
    (v : M → Ensemble I R) (hn : ∀ x, Normalized (v x)) (hd : Distinct v)
    (hc : ∀ x, ClassicalOn Q (v x))
    (hl : ∀ S : Finset I, S.card ≤ t → ∀ x y, reduced (v x) S = reduced (v y) S) :
    (t + 1 : ℝ) * ((Fintype.card M : ℝ) - 1) ≤ Fintype.card M * ∑ i, price Q i := by
  have test (T : Finset I) (ht : cost (fun i ↦ {i}) (fun _ ↦ 1) T < (t + 1 : ℝ)) :
      ∃ S ∈ {S : Finset I | S.card ≤ t}, T ⊆ S := by
    have eq : cost (fun i ↦ {i}) (fun _ ↦ 1) T = T.card := by
      simp [cost]
    rw [eq] at ht
    exact ⟨T, Nat.le_of_lt_succ (by exact_mod_cast ht), Subset.rfl⟩
  simpa [fraction] using weighted_bound Q _ v hn hd hc hl (fun i ↦ {i}) (fun _ ↦ 1)
    (by simp) _ test

omit [DecidableEq I] in
private theorem full_sign (p : Label I) (hp : supp p = univ) :
    kernel true (fun _ ↦ true) (fun _ ↦ true) p = (-1) ^ Fintype.card I := by
  rw [kernel,character,ite_eq_left rfl,walsh,walsh,walsh, ← prod_mul_distrib, ← prod_mul_distrib]
  conv_rhs => rw [← card_univ, ← prod_const]
  refine prod_congr rfl fun i _ ↦ ?_
  have hi : i ∈ supp p := by rw [hp]; exact mem_univ i
  cases hx : p.1 i <;> cases hz : p.2 i <;>
    simp [supp,hx,hz] at hi <;> norm_num [sign]

/-- For an odd number of slots, equality of all proper reductions
allows at most two orthogonal messages, including with qubits only. -/
theorem odd_bound [Nonempty M] (ho : Odd (Fintype.card I))
    (v : M → Ensemble I R) (hn : ∀ x, Normalized (v x)) (hd : Distinct v)
    (hl : ∀ S : Finset I, S ≠ univ → ∀ x y, reduced (v x) S = reduced (v y) S) :
    Fintype.card M ≤ 2 := by
  classical
  obtain ⟨A,h,ha⟩ := spectrum Set.univ {S | S ≠ univ} v hn hd (by
    intro x a b he
    obtain ⟨i, hi, _⟩ := he
    exact (hi (Set.mem_univ i)).elim) hl
  let one : Bits I := fun _ ↦ true
  have val (p : Label I) : kernel true one one p * A p =
      (if p = emptyLabel I then 2 else 0) - A p := by
    by_cases hp : p = emptyLabel I
    · subst p
      norm_num [empty_kernel,h.unit]
    rw [ite_eq_right hp]
    by_cases hs : supp p = univ
    · unfold one
      rw [full_sign p hs,ho.neg_one_pow]
      ring
    · rw [h.vanish (supp p) hs p (by exact Subset.rfl) hp]
      simp
  have pos := h.inequalities true one one
  simp only [val,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,ha,sub_nonneg] at pos
  exact_mod_cast pos

end PhysicalMemory.Knowledge.LocalStates
