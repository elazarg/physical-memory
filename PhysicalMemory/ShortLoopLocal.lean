module

public import PhysicalMemory.ShortLoopPath

/-!
# Local homotopies in a chart

A sufficiently small ball fits inside the inverse image of a convex
ball in a chart. Paths in it with the same endpoints are homotopic
in the whole space.
-/

namespace PhysicalMemory.ShortLoop

open Metric Set

variable {X : Type} [MetricSpace X]

/-- A single simply connected neighborhood at each point suffices. -/
public theorem local_of_neighborhoods
    (h : ∀ a : X, ∃ r > 0, ∃ U : Set X, ball a r ⊆ U ∧ IsSimplyConnected U) :
    Local X := by
  intro a
  obtain ⟨r, hr, U, hu, hU⟩ := h a
  refine ⟨r, hr, ?_⟩
  intro x y p q hp hq
  have hp' (t) := hu (mem_ball'.mpr (hp t))
  have hq' (t) := hu (mem_ball'.mpr (hq t))
  let x' : U := ⟨x, by simpa using hp' 0⟩
  let y' : U := ⟨y, by simpa using hp' 1⟩
  let p' : Path x' y' :=
    { toFun := fun t => ⟨p t, hp' t⟩
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let q' : Path x' y' :=
    { toFun := fun t => ⟨q t, hq' t⟩
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  have := hU.simplyConnectedSpace
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p' q'
  exact ⟨H.map (.restrict U (.id _))⟩

public theorem local_of_charted (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V X] : Local X := by
  apply local_of_neighborhoods
  intro a
  let e := chartAt V a
  have ha : a ∈ e.source := mem_chart_source _ _
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (e.map_source ha))
  let U := e.symm '' ball (e a) r
  have hm := e.symm.image_mem_nhds (e.map_source ha) (ball_mem_nhds (e a) hr)
  rw [e.left_inv ha] at hm
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨s, hs, U, hs', ?_⟩
  let f : ball (e a) r ≃ₜ U := e.symm.homeomorphOfImageSubsetSource hsub rfl
  have : ContractibleSpace (ball (e a) r) :=
    (convex_ball (e a) r).contractibleSpace ⟨_, mem_ball_self hr⟩
  exact f.toHomotopyEquiv.symm.simplyConnectedSpace

end PhysicalMemory.ShortLoop
