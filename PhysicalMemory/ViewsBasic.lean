module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# One-sided views of events

Following `notes/GEOMETRY.md`, a view picks out all the signals that
have reached one event. Every view below has a strict time margin.
-/

@[expose] public section

namespace PhysicalMemory.Views

variable {I J X : Type} [MetricSpace X]

/-- The observer can see exactly any prescribed subset of the events. -/
def Shattered (t : I → ℝ) (x : I → X) : Prop :=
  ∀ S : Set I, ∃ (T : ℝ) (y : X), (∀ i ∈ S, t i + dist (x i) y < T) ∧
    (∀ i ∉ S, T < t i + dist (x i) y)

/-- Discarding some events preserves shattering. -/
theorem Shattered.restrict {t : I → ℝ} {x : I → X} (h : Shattered t x)
    {f : J → I} (hf : Function.Injective f) : Shattered (t ∘ f) (x ∘ f) := by
  intro S
  obtain ⟨T, y, hp, hn⟩ := h (f '' S)
  refine ⟨T, y, fun i hi => hp _ ⟨i, hi, rfl⟩, fun i hi => hn _ ?_⟩
  rintro ⟨j, hj, he⟩
  exact hi (hf he ▸ hj)

end PhysicalMemory.Views
