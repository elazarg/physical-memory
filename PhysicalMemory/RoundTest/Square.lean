module

public import PhysicalMemory.RoundTest.Variation
public import PhysicalMemory.RoundTest.Halving

/-!
# Splitting a square of contacts at fourth order

The source can add an affine function of the target time and height
to the leading gap. The target can add an affine function of the two
horizontal coordinates. First cancel fifteen entries, leaving the
corner strictly negative. Then add a small multiple of a second pair
of functions to split all fifteen entries into the required signs.
-/

@[expose] public section

noncomputable section

namespace PhysicalMemory.RoundTest

open Source Target Real Filter Topology

def foot : Source → Vec
  | x₁ => (-1, 0, 0)
  | x₂ _ => (1, 0, 0)
  | x₃ _ => (0, 1, 0)
  | x₄ _ => (0, -1, 0)

def height : Target → ℝ
  | y₁ _ => -1
  | y₂ _ => 0
  | y₃ _ => 1
  | y₄ _ => 2

def time : Target → ℝ
  | y₁ _ => √2
  | y₂ _ => 1
  | y₃ _ => √2
  | y₄ _ => √5

def peak (y : Target) : Vec := (0, 0, height y)

def sectionCoeff (k l : ℝ) : Source → ℝ
  | x₁ | x₂ _ => k
  | x₃ _ | x₄ _ => l

def row (u : Vec) (y : Target) : ℝ := u.1 + u.2.1 * time y + u.2.2 * height y

def col (v : Vec) (x : Source) : ℝ := v.1 + v.2.1 * (foot x).1 + v.2.2 * (foot x).2.1

/-- The response to the first three target groups determines the row. -/
private def fitRow (a b c : ℝ) : Vec :=
  let m := ((a+c)/2 - b)/(√2-1)
  (b-m, m, (c-a)/2)

private def fitCol (a b c : ℝ) : Vec := ((a+b)/2, (b-a)/2, c-(a+b)/2)

private theorem rt : 1 < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

@[simp] private theorem row₁ (a b c : ℝ) (s) : row (fitRow a b c) (y₁ s) = a := by
  have hn := sub_ne_zero.mpr rt.ne'
  unfold row fitRow
  simp only [time, height]
  field_simp
  ring

@[simp] private theorem row₂ (a b c : ℝ) (s) : row (fitRow a b c) (y₂ s) = b := by
  simp [row, fitRow, time, height]

@[simp] private theorem row₃ (a b c : ℝ) (s) : row (fitRow a b c) (y₃ s) = c := by
  have hn := sub_ne_zero.mpr rt.ne'
  unfold row fitRow
  simp only [time, height]
  field_simp
  ring

@[simp] private theorem col₁ (a b c : ℝ) : col (fitCol a b c) x₁ = a := by
  simp [col, fitCol, foot]; ring

@[simp] private theorem col₂ (a b c : ℝ) (s) : col (fitCol a b c) (x₂ s) = b := by
  simp [col, fitCol, foot]; ring

@[simp] private theorem col₃ (a b c : ℝ) (s) : col (fitCol a b c) (x₃ s) = c := by
  simp [col, fitCol, foot]

@[simp] private theorem col₄ (a b c : ℝ) (s) : col (fitCol a b c) (x₄ s) = a+b-c := by
  simp [col, fitCol, foot]; ring

private def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem signed_sign (b : Bool) : Signed b (sign b) := by
  cases b <;> simp [Signed, sign]

private def rows (L : ℝ) : Source → Vec
  | x₁ => fitRow 0 0 0
  | x₂ a => fitRow (sign a) 0 0
  | x₃ s => fitRow (sign s.1) (sign s.2) 0
  | x₄ s => fitRow (L*sign s.val.1) (L*sign s.val.2.1) (L*sign s.val.2.2)

private def cols (L : ℝ) : Target → Vec
  | y₁ a => fitCol (sign a) 0 0
  | y₂ s => fitCol (sign s.1) (sign s.2) 0
  | y₃ s => fitCol (sign s.1) (sign s.2.1) (sign s.2.2)
  | y₄ s => fitCol (L*sign s.val.1) (L*sign s.val.2.1) (L*sign s.val.2.2)

private def corner : Source → Target → Prop
  | x₄ _, y₄ _ => True
  | _, _ => False

private theorem dominates (b : Bool) (r : ℝ) :
    ∀ᶠ L in atTop, Signed b (L*sign b + r) := by
  filter_upwards [eventually_gt_atTop |r|] with L h
  cases b <;> simp [Signed, sign] <;> linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]

private theorem split_signs (x : Source) (y : Target) :
    ∀ᶠ L in atTop, ¬ corner x y → Signed (hit x y) (row (rows L x) y + col (cols L y) x) := by
  cases x <;> cases y <;> simp [corner, rows, cols, hit, signed_sign, -eventually_atTop]
  all_goals first | exact dominates _ _ | simp_rw [add_comm]; exact dominates _ _

/-- The fourth residual, after subtracting the interpolating affine function. -/
private def residual : ℝ := 4 - (√5-1)/(√2-1)

private theorem residual_pos : 0 < residual := by
  have h : √2 < √5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h₂ : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₅ : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have he : residual = (√5-1)*(√5-√2) := by
    unfold residual
    have hinv : (√2-1)⁻¹ = √2+1 := by
      apply inv_eq_of_mul_eq_one_right
      nlinarith
    rw [div_eq_mul_inv, hinv]
    nlinarith
  rw [he]
  exact mul_pos (sub_pos.mpr (rt.trans h)) (sub_pos.mpr h)

private def cancelRow (k l : ℝ) (x : Source) : Vec :=
  fitRow (-sectionCoeff k l x) 0 (-sectionCoeff k l x)

private def cancelCol (k l : ℝ) : Target → Vec
  | y₄ _ => fitCol (-k*residual) (-k*residual) (-l*residual)
  | _ => fitCol 0 0 0

def gap (k l : ℝ) (x : Source) (y : Target) (u v : Vec) : ℝ :=
  sectionCoeff k l x * height y ^ 2 + row u y + col v x

private theorem cancel {k l : ℝ} (h : l < k) (x : Source) (y : Target) :
    let r := gap k l x y (cancelRow k l x) (cancelCol k l y)
    (corner x y ∧ hit x y = false ∧ r < 0) ∨ (¬ corner x y ∧ r = 0) := by
  have h₄ (m : ℝ) (s) : m * 2 ^ 2 + row (fitRow (-m) 0 (-m)) (y₄ s) = m*residual := by
    simp only [row, height, time, fitRow, residual]
    ring
  cases x <;> cases y <;> simp only [gap, cancelRow, cancelCol, corner, h₄, row₁, row₂, row₃,
    col₁, col₂, col₃, col₄, hit, sectionCoeff, height] <;> simp
  nlinarith only [mul_pos (sub_pos.mpr h) residual_pos]

/-- One choice of first variations works simultaneously for every copy. -/
theorem split_square {k l : ℝ} (h : l < k) :
    ∃ (u : Source → Vec) (v : Target → Vec), ∀ x y, Signed (hit x y) (gap k l x y (u x) (v y)) := by
  obtain ⟨L,hL⟩ := (eventually_all.mpr fun x => eventually_all.mpr fun y => split_signs x y).exists
  let U (ε : ℝ) (x : Source) := cancelRow k l x + ε • rows L x
  let V (ε : ℝ) (y : Target) := cancelCol k l y + ε • cols L y
  suffices ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x y, Signed (hit x y) (gap k l x y (U ε x) (V ε y)) by
    obtain ⟨ε,hε⟩ := this.exists
    exact ⟨U ε, V ε, hε⟩
  refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
  let a := gap k l x y (cancelRow k l x) (cancelCol k l y)
  let b := row (rows L x) y + col (cols L y) x
  have he (ε : ℝ) : gap k l x y (U ε x) (V ε y) = a + ε*b := by
    simp only [gap, U, V, a, b, row, col, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  simp_rw [he]
  rcases cancel h x y with ⟨_,hh,ha⟩ | ⟨hn,ha⟩
  · rw [hh]
    have ht : Tendsto (fun ε : ℝ => a+ε*b) (𝓝[>] 0) (𝓝 a) :=
      ((by fun_prop : Continuous (fun ε : ℝ => a+ε*b)).tendsto' 0 a (by simp)).mono_left nhdsWithin_le_nhds
    exact ht.eventually_lt_const ha
  · have hb : Signed (hit x y) b := hL x y hn
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [show a = 0 from ha, zero_add]
    unfold Signed at hb ⊢
    split at hb <;> simp only [*, ↓reduceIte]
    · exact mul_pos hε hb
    · exact mul_neg_of_pos_of_neg hε hb

/-- The only target whose positive set separates one diagonal of the
square from the other. It will use the two distant routes. -/
def far : Target := y₄ ⟨(true,true,false), by decide⟩

private def lastCol (s : Last) : Vec :=
  fitCol (if s.val.1 then 1 else -4) (if s.val.2.1 then 1 else -4) (if s.val.2.2 then 3 else -1)

private theorem last_sign (s : Last) (hs : y₄ s ≠ far) (x : Source) :
    Signed (hit x (y₄ s)) (col (lastCol s) x) := by
  cases x with
  | x₁ => simp [lastCol, hit, Signed]; split <;> norm_num
  | x₂ => simp [lastCol, hit, Signed]; split <;> norm_num
  | x₃ => simp [lastCol, hit, Signed]; split <;> norm_num
  | x₄ =>
    obtain ⟨⟨a,b,c⟩,_⟩ := s
    cases a <;> cases b <;> cases c <;> norm_num [far, lastCol, hit, Signed] at *

private def flatCol (L N : ℝ) : Target → Vec
  | y₄ s => N • lastCol s
  | y => cols L y

/-- All but one target can be handled by a small perturbation in flat space. -/
theorem flat_square : ∃ (u : Source → Vec) (v : Target → Vec),
    ∀ x y, y ≠ far → Signed (hit x y) (gap 0 0 x y (u x) (v y)) := by
  obtain ⟨L,hL⟩ := (eventually_all.mpr fun x => eventually_all.mpr fun y => split_signs x y).exists
  have h (x : Source) (y : Target) : ∀ᶠ N in atTop, y ≠ far →
      Signed (hit x y) (gap 0 0 x y (rows L x) (flatCol L N y)) := by
    have hzero : sectionCoeff 0 0 x = 0 := by cases x <;> rfl
    simp only [gap, hzero, zero_mul, zero_add]
    cases y with
    | y₁ | y₂ | y₃ => exact .of_forall fun _ _ => hL x _ (by cases x <;> simp [corner])
    | y₄ s =>
      by_cases he : y₄ s = far
      · exact .of_forall fun _ hne => (hne he).elim
      have hc := last_sign s he x
      let d := col (lastCol s) x
      let a := row (rows L x) (y₄ s)
      filter_upwards [eventually_gt_atTop (-a/d)] with N hN _
      have eq : col (flatCol L N (y₄ s)) x = N*d := by
        simp only [d, flatCol, col, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [eq]
      change Signed _ (a+N*d)
      change Signed _ d at hc
      unfold Signed at hc ⊢
      split
      · rename_i hb
        rw [ite_eq_left hb] at hc
        have heq : -a < N*d := (div_lt_iff₀ hc).mp hN
        linarith only [heq]
      · rename_i hb
        rw [ite_eq_right hb] at hc
        have heq : N*d < -a := (div_lt_iff_of_neg hc).mp hN
        linarith only [heq]
  obtain ⟨N,hN⟩ := (eventually_all.mpr fun x => eventually_all.mpr (h x)).exists
  exact ⟨rows L,flatCol L N,hN⟩

end PhysicalMemory.RoundTest
