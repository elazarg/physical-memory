module

public import PhysicalMemory.Geometry.Rays
public import PhysicalMemory.Geometry.Events

/-!
# Isomorphisms of the order on all events

A bijection that preserves and reflects `Before` is a homeomorphism, and it takes light rays to light rays up to
an increasing change of time.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A signal from `p` arrives exactly at `q`. -/
def Null (p q : ℝ × X) : Prop := dist p.2 q.2 = q.1 - p.1

theorem null_iff {p q : ℝ × X} : Null p q ↔ Causal p q ∧ ¬ Before p q := by
  unfold Null Causal Before; rw [not_lt]; exact le_antisymm_iff

theorem causal_iff {p q : ℝ × X} : Causal p q ↔ ∀ r, Before q r → Before p r := by
  refine ⟨fun h r hr => h.trans_before hr, fun h => le_of_forall_pos_lt_add fun ε hε => ?_⟩
  have h1 := h (q.1 + ε, q.2) (by simpa [Before] using hε)
  unfold Before at h1; simp only at h1; linarith

theorem Null.shift {p q : ℝ × X} (h : Null p q) (T : ℝ) : Null (p.1 + T, p.2) (q.1 + T, q.2) := by
  unfold Null at *; simp only; linarith

/-- An isomorphism of the orders on all events. -/
structure OrderMap (X Y : Type*) [MetricSpace X] [MetricSpace Y] extends (ℝ × X) ≃ (ℝ × Y) where
  before : ∀ p q, Before (toFun p) (toFun q) ↔ Before p q

namespace OrderMap

instance : CoeFun (OrderMap X Y) fun _ => ℝ × X → ℝ × Y := ⟨fun Φ => Φ.toFun⟩

variable (Φ : OrderMap X Y)

@[ext] theorem ext {Φ Ψ : OrderMap X Y} (h : ∀ p, Φ p = Ψ p) : Φ = Ψ := by
  obtain ⟨Φ, _⟩ := Φ; obtain ⟨Ψ, _⟩ := Ψ
  obtain rfl : Φ = Ψ := Equiv.ext h
  rfl

/-- The inverse. -/
def symm : OrderMap Y X where
  toEquiv := Φ.toEquiv.symm
  before p q := by
    rw [← Φ.before]
    exact iff_of_eq (congrArg₂ _ (Φ.toEquiv.apply_symm_apply p) (Φ.toEquiv.apply_symm_apply q))

@[simp] theorem symm_apply_apply (p : ℝ × X) : Φ.symm (Φ p) = p := Φ.toEquiv.symm_apply_apply p
@[simp] theorem apply_symm_apply (p : ℝ × Y) : Φ (Φ.symm p) = p := Φ.toEquiv.apply_symm_apply p

theorem injective : Function.Injective Φ := Φ.toEquiv.injective

/-- First `Φ`, then `Ψ`. -/
def trans {Z : Type*} [MetricSpace Z] (Φ : OrderMap X Y) (Ψ : OrderMap Y Z) : OrderMap X Z where
  toEquiv := Φ.toEquiv.trans Ψ.toEquiv
  before p q := (Ψ.before _ _).trans (Φ.before p q)

@[simp] theorem trans_apply {Z : Type*} [MetricSpace Z] (Φ : OrderMap X Y) (Ψ : OrderMap Y Z) (p : ℝ × X) :
    Φ.trans Ψ p = Ψ (Φ p) := rfl

/-- The translation of the time. -/
def shift (X : Type*) [MetricSpace X] (T : ℝ) : OrderMap X X where
  toFun p := (p.1 + T, p.2)
  invFun p := (p.1 - T, p.2)
  left_inv p := by simp
  right_inv p := by simp
  before p q := by unfold Before; simp only [add_sub_add_right_eq_sub]

@[simp] theorem shift_apply (T : ℝ) (p : ℝ × X) : shift X T p = (p.1 + T, p.2) := rfl
@[simp] theorem shift_symm_apply (T : ℝ) (p : ℝ × X) : (shift X T).symm p = (p.1 - T, p.2) := rfl

theorem causal (p q : ℝ × X) : Causal (Φ p) (Φ q) ↔ Causal p q := by
  rw [causal_iff, causal_iff]
  refine ⟨fun h r hr => (Φ.before _ _).1 (h _ ((Φ.before _ _).2 hr)), fun h r hr => ?_⟩
  rw [← Φ.apply_symm_apply r] at hr ⊢
  exact (Φ.before _ _).2 (h _ ((Φ.before _ _).1 hr))

theorem null (p q : ℝ × X) : Null (Φ p) (Φ q) ↔ Null p q := by rw [null_iff, null_iff, Φ.causal, Φ.before]

/-- The events between two others are a small neighborhood. -/
theorem exists_between {p : ℝ × X} {U : Set (ℝ × X)} (hU : U ∈ 𝓝 p) :
    ∃ a b, Before a p ∧ Before p b ∧ ∀ x, Before a x → Before x b → x ∈ U := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨(p.1 - ε, p.2), (p.1 + ε, p.2), by simpa [Before], by simpa [Before], fun x h1 h2 => h ?_⟩
  unfold Before at h1 h2
  simp only at h1 h2
  have h3 := dist_nonneg (x := x.2) (y := p.2)
  rw [dist_comm] at h1
  rw [mem_ball, Prod.dist_eq, Real.dist_eq]
  exact max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)

theorem continuous : Continuous Φ := continuous_iff_continuousAt.2 fun p U hU => by
  obtain ⟨a, b, h1, h2, h3⟩ := exists_between hU
  rw [← Φ.apply_symm_apply a] at h1 h3
  rw [← Φ.apply_symm_apply b] at h2 h3
  change ∀ᶠ x in 𝓝 p, Φ x ∈ U
  filter_upwards [((Φ.before _ _).1 h1).eventually_right, ((Φ.before _ _).1 h2).eventually_left] with x h4 h5
  exact h3 _ ((Φ.before _ _).2 h4) ((Φ.before _ _).2 h5)

/-- An isomorphism takes light rays to light rays. -/
theorem exists_image {σ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hσ : IsRay σ a b) :
    ∃ θ : ℝ → ℝ, ∃ σ' : ℝ → Y, StrictMonoOn θ (Icc a b) ∧ ContinuousOn θ (Icc a b) ∧ IsRay σ' (θ a) (θ b) ∧
      ∀ s ∈ Icc a b, Φ (s, σ s) = (θ s, σ' (θ s)) := by
  let θ (s : ℝ) : ℝ := (Φ (s, σ s)).1
  have h1 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → Null (Φ (s, σ s)) (Φ (t, σ t)) := fun s hs t ht hst =>
    (Φ.null _ _).2 (by unfold Null; simp only; rw [hσ s hs t ht, abs_of_nonneg (sub_nonneg.2 hst)])
  have hmono : StrictMonoOn θ (Icc a b) := fun s hs t ht hst => by
    have h2 := h1 s hs t ht hst.le
    have h3 : (Φ (s, σ s)).1 ≤ (Φ (t, σ t)).1 := by unfold Null at h2; linarith [dist_nonneg.trans_eq h2]
    refine lt_of_le_of_ne h3 fun h4 => hst.ne ?_
    have h5 : (Φ (s, σ s)).2 = (Φ (t, σ t)).2 := dist_eq_zero.1 (h2.trans (sub_eq_zero.2 h4.symm))
    exact congrArg Prod.fst (Φ.injective (Prod.ext h4 h5))
  have hc : ContinuousOn θ (Icc a b) :=
    (continuous_fst.comp Φ.continuous).comp_continuousOn (continuousOn_id.prodMk hσ.continuousOn)
  let σ' (u : ℝ) : Y := (Φ (Function.invFunOn θ (Icc a b) u, σ (Function.invFunOn θ (Icc a b) u))).2
  have h2 : ∀ s ∈ Icc a b, σ' (θ s) = (Φ (s, σ s)).2 := fun s hs => by
    simp only [σ', hmono.injOn.leftInvOn_invFunOn hs]
  refine ⟨θ, σ', hmono, hc, fun u hu v hv => ?_, fun s hs => Prod.ext rfl (h2 s hs).symm⟩
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hab hc hu
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab hc hv
  rw [h2 s hs, h2 t ht]
  rcases le_total s t with h | h
  · rw [h1 s hs t ht h, abs_of_nonneg (sub_nonneg.2 (hmono.monotoneOn hs ht h))]
  · rw [dist_comm, h1 t ht s hs h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono.monotoneOn ht hs h))]

end OrderMap

end PhysicalMemory
