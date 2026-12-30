module

public import PhysicalMemory.RoundTest.Halving

/-!
# A rank obstruction for the 35 events

The proof works for arbitrary vectors and linear functionals. No symmetry,
signature or nondegeneracy hypothesis on an ambient form is needed.
-/

@[expose] public section

namespace PhysicalMemory.RoundTest

open Source Target Module

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The signs needed of a factorization of the event matrix. -/
structure Represents (u : Event → V) (v : Event → Dual ℝ V) : Prop where
  diagonal : ∀ i, v i (u i) = 0
  positive : ∀ i j, before i j → 0 < v j (u i)
  negative : ∀ i j, i ≠ j → ¬ before i j → ¬ before j i → v j (u i) < 0

/-- Three independent constraints vanishing on four independent vectors. -/
theorem orthogonal_rank [FiniteDimensional ℝ V] {x y z w : V} {f g h k : Dual ℝ V}
    (hx : LinearIndependent ℝ ![x, y, z]) (hf : LinearIndependent ℝ ![f, g, h])
    (h₁ : f x = 0) (h₂ : f y = 0) (h₃ : f z = 0) (h₄ : f w = 0)
    (i₁ : g x = 0) (i₂ : g y = 0) (i₃ : g z = 0) (i₄ : g w = 0)
    (j₁ : h x = 0) (j₂ : h y = 0) (j₃ : h z = 0) (j₄ : h w = 0)
    (k₁ : k x = 0) (k₂ : k y = 0) (k₃ : k z = 0) (k₄ : k w < 0) :
    7 ≤ finrank ℝ V := by
  have ker : Submodule.span ℝ (Set.range ![x, y, z]) ≤ LinearMap.ker k := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [k₁, k₂, k₃]
  have hw : LinearIndependent ℝ ![w, x, y, z] :=
    hx.finCons (fun hw => k₄.ne (LinearMap.mem_ker.mp (ker hw)))
  let W := Submodule.span ℝ (Set.range ![w, x, y, z])
  have hs : Submodule.span ℝ (Set.range ![f, g, h]) ≤ W.dualAnnihilator := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    suffices W ≤ LinearMap.ker (![f, g, h] i) from fun _ h => this h
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h₃, h₄, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄]
  rw [← Subspace.finrank_add_finrank_dualAnnihilator_eq W]
  have he : finrank ℝ W = 4 := (finrank_span_eq_card hw).trans (Fintype.card_fin 4)
  rw [he]
  have hle := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hf, Fintype.card_fin] at hle
  omega

/-- Complete the final two cubes by borrowing a point from the opposite side. -/
private def left (s : Triple) : Event :=
  if h : s ≠ (false, false, false) then .inl (x₄ ⟨s, h⟩) else .inr (y₄ ⟨(true, true, true), by decide⟩)

private def right (s : Triple) : Event :=
  if h : s ≠ (false, false, false) then .inr (y₄ ⟨s, h⟩) else .inl (x₄ ⟨(true, true, true), by decide⟩)

namespace Represents

variable {u : Event → V} {v : Event → Dual ℝ V} (H : Represents u v)
include H

theorem cross (a : Source) (b : Target) : Signed (hit a b) (v (.inr b) (u (.inl a))) := by
  unfold Signed
  split
  · exact H.positive _ _ (by assumption : hit a b = true)
  · exact H.negative _ _ (by simp) (by assumption : ¬ hit a b = true) id

private theorem leftSigns (s : Triple) (a : Bool) (b : Bool × Bool) (c : Triple) :
    Signed s.1 (v (.inr (y₁ a)) (u (left s))) ∧ Signed s.2.1 (v (.inr (y₂ b)) (u (left s))) ∧
      Signed s.2.2 (v (.inr (y₃ c)) (u (left s))) := by
  unfold left
  split
  · exact ⟨H.cross (x₄ ⟨s, by assumption⟩) (y₁ a), H.cross (x₄ ⟨s, by assumption⟩) (y₂ b), H.cross (x₄ ⟨s, by assumption⟩) (y₃ c)⟩
  · rename_i he
    rw [not_not.mp he]
    exact ⟨H.negative _ _ (by simp) id id, H.negative _ _ (by simp) id id, H.negative _ _ (by simp) id id⟩

private theorem rightSigns (s : Triple) (a : Bool) (b : Bool × Bool) :
    Signed s.1 (v (right s) (u (.inl x₁))) ∧ Signed s.2.1 (v (right s) (u (.inl (x₂ a)))) ∧
      Signed s.2.2 (v (right s) (u (.inl (x₃ b)))) := by
  unfold right
  split
  · exact ⟨H.cross x₁ (y₄ ⟨s, by assumption⟩), H.cross (x₂ a) (y₄ ⟨s, by assumption⟩), H.cross (x₃ b) (y₄ ⟨s, by assumption⟩)⟩
  · rename_i he
    rw [not_not.mp he]
    exact ⟨H.negative _ _ (by simp) id id, H.negative _ _ (by simp) id id, H.negative _ _ (by simp) id id⟩

private theorem lastPair {w : V} {k : Dual ℝ V} (hw : Blend (fun s => u (left s)) w)
    (hk : Blend (fun s => v (right s)) k) : k w < 0 := by
  have weak (s t : Triple) : v (right t) (u (left s)) ≤ 0 := by
    by_cases he : left s = right t
    · rw [he, H.diagonal]
    apply le_of_lt (H.negative _ _ he _ _)
    all_goals unfold left right; split <;> split <;> simp [before, hit]
  apply hk.neg (Dual.eval ℝ V w) (fun t => hw.nonpos _ fun s => weak s t)
  refine ⟨(true, false, false), hw.neg _ (fun s => weak s _) ⟨(true, false, false), ?_⟩⟩
  exact H.negative _ _ (by simp [left, right]) (by simp [left, right, before, hit]) (by simp [left, right, before])

/-- The 35 events force rank at least seven. -/
theorem rank [FiniteDimensional ℝ V] : 7 ≤ finrank ℝ V := by
  let x := u (.inl x₁)
  let ev := Dual.eval ℝ V
  obtain ⟨f, hf, fx⟩ := halve (fun a => v (.inr (y₁ a))) (ev x) fun a => H.cross x₁ (y₁ a)
  obtain ⟨y, hy, fy⟩ := halve (fun a => u (.inl (x₂ a))) f fun a =>
    hf.signed (ev _) fun b => H.cross (x₂ a) (y₁ b)
  obtain ⟨g, hg, gx, gy⟩ := halve₂ (fun b => v (.inr (y₂ b))) (ev x) (ev y) fun b =>
    ⟨H.cross x₁ (y₂ b), hy.signed _ fun a => H.cross (x₂ a) (y₂ b)⟩
  obtain ⟨z, hz, fz, gz⟩ := halve₂ (fun b => u (.inl (x₃ b))) f g fun b =>
    ⟨hf.signed (ev _) fun a => H.cross (x₃ b) (y₁ a), hg.signed (ev _) fun c => H.cross (x₃ b) (y₂ c)⟩
  obtain ⟨h, hh, h₁, h₂, h₃⟩ := halve₃ (fun c => v (.inr (y₃ c))) (ev x) (ev y) (ev z) fun c =>
    ⟨H.cross x₁ (y₃ c), hy.signed _ fun a => H.cross (x₂ a) (y₃ c), hz.signed _ fun b => H.cross (x₃ b) (y₃ c)⟩
  have L (s : Triple) : Signed s.1 (f (u (left s))) ∧ Signed s.2.1 (g (u (left s))) ∧
      Signed s.2.2 (h (u (left s))) :=
    ⟨hf.signed (ev _) fun a => (H.leftSigns s a default default).1,
      hg.signed (ev _) fun b => (H.leftSigns s default b default).2.1,
      hh.signed (ev _) fun c => (H.leftSigns s default default c).2.2⟩
  have R (s : Triple) : Signed s.1 (v (right s) x) ∧ Signed s.2.1 (v (right s) y) ∧
      Signed s.2.2 (v (right s) z) :=
    ⟨(H.rightSigns s default default).1, hy.signed _ fun a => (H.rightSigns s a default).2.1,
      hz.signed _ fun b => (H.rightSigns s default b).2.2⟩
  obtain ⟨w, hw, fw, gw, hw'⟩ := halve₃ (fun s => u (left s)) f g h L
  obtain ⟨k, hk, kx, ky, kz⟩ := halve₃ (fun s => v (right s)) (ev x) (ev y) (ev z) R
  exact orthogonal_rank (independent fun s => ⟨v (right s), R s⟩) (independent fun s => ⟨ev (u (left s)), L s⟩)
    fx fy fz fw gx gy gz gw h₁ h₂ h₃ hw' kx ky kz (H.lastPair hw hk)

end Represents
end PhysicalMemory.RoundTest
