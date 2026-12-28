module

public import PhysicalMemory.NormalDisk

/-!
# Approaching the centre of a normal disk

The horizontal scale is ε. In those units take η = ε⁴ and κ = K ε².
The height is a multiple of √η. We allow horizontal corrections of
orders η and κη, and a relative vertical correction of order κ.
-/

@[expose] public section

namespace PhysicalMemory.Seventeen

open Filter Topology

structure Path where
  x : ℝ
  h : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

namespace Path

noncomputable def along (p : Path) (K ε : ℝ) := p.x + ε^4 * (p.u + K * ε^2 * p.v)
noncomputable def height (p : Path) (K ε : ℝ) := p.h + K * ε^2 * p.w
noncomputable def point (p : Path) (K ε : ℝ) : PlaneCoord :=
  (ε * p.along K ε, ε^3 * p.height K ε)

theorem tends (p : Path) (K : ℝ) : Tendsto (p.point K) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (p.point K) := by unfold point along height; fun_prop
  exact (h.tendsto' 0 0 (by simp [point])).mono_left nhdsWithin_le_nhds

end Path

end PhysicalMemory.Seventeen
