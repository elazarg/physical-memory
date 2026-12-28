module

public import PhysicalMemory.NormalExpansion
public import PhysicalMemory.PositiveSectionEstimate
public import PhysicalMemory.PositiveSectionMetric
public import PhysicalMemory.SeventeenScheduleGeneral

/-!
# A positive section allows the seventeen operations locally

The configuration in `notes/MINIMAL.md` uses two scales of displacement.
Take η = ε⁴ and κ = K ε². In units of ε the leading coordinates are
0, 1, 3/2, 2, 2 and 3 along the diameter. A, x and B are raised by ε².
The first strict inequality gains at order ε⁵, the other three at K ε⁷.
-/

@[expose] public section

namespace PhysicalMemory.Seventeen

open Filter Topology

variable {X : Type} [MetricSpace X] {F : PlaneCoord → X} {K : ℝ}

/-- For a point with leading horizontal coordinate L and relative
height h, include the two corrections in normal coordinates.
The coefficients u and v give the shift (u + κv)η along the diameter. -/
private noncomputable def lift (L h u v : ℝ) : Path :=
  ⟨L, h, u, v - L*h^2/3, L^2*h/6⟩

private noncomputable def A := lift 1 1 (1/8) 0
private noncomputable def B := lift 2 1 (5/8) (5/12)
private noncomputable def C := lift 2 0 (-1/4) (-1/6)
private noncomputable def x := lift (3/2) 1 0 0
private noncomputable def y := lift 0 0 0 0
private noncomputable def z := lift 3 0 0 0

private noncomputable def site (F : PlaneCoord → X) (K ε : ℝ) (p : Path) := F (p.point K ε)

private theorem distance (H : NormalDisk F) (hK : Section F K) (hk : 0 < K)
    (p q : Path) (l a b : ℝ) (h : Path.Coefficients p q l a b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), |dist (site F K ε p) (site F K ε q) -
      (l*ε + a*ε^5 + b*(K*ε^7))| < K*ε^7/100 := by
  obtain ⟨_, hc, hc₀, hex⟩ := H.expand hK
  obtain ⟨_, hf, hf₀, he⟩ := Path.corrected hc hc₀ hex p q h.1
  exact Path.estimate h hk hf hf₀ he

/-- Each of the nine approximations is accurate to K ε⁷/100.
Even an inequality involving eight terms retains a strict gap. -/
private theorem configuration (H : NormalDisk F) (hK : Section F K) (hk : 0 < K) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Conditions (site F K ε A) (site F K ε B) (site F K ε C)
      (site F K ε x) (site F K ε y) (site F K ε z) := by
  have d := distance H hK hk
  filter_upwards [
    d A x (1/2) (-1/8) (-1/4) (by norm_num [Path.Coefficients, A, x, lift]),
    d A y 1 (5/8) (-1/6) (by norm_num [Path.Coefficients, A, y, lift]),
    d A z 2 (1/8) (-1/3) (by norm_num [Path.Coefficients, A, z, lift]),
    d B x (1/2) (5/8) (1/6) (by norm_num [Path.Coefficients, B, x, lift]),
    d B y 2 (7/8) (1/12) (by norm_num [Path.Coefficients, B, y, lift]),
    d B z 1 (-1/8) (-7/12) (by norm_num [Path.Coefficients, B, z, lift]),
    d C x (1/2) (3/4) (-1/4) (by norm_num [Path.Coefficients, C, x, lift]),
    d C y 2 (-1/4) (-1/6) (by norm_num [Path.Coefficients, C, y, lift]),
    d C z 1 (1/4) (1/6) (by norm_num [Path.Coefficients, C, z, lift]),
    self_mem_nhdsWithin] with ε ax ay az bx by' bz cx cy cz he
  have hp : 0 < ε := he
  have h : 0 < K*ε^7 := by positivity
  simp only [abs_lt] at ax ay az bx by' bz cx cy cz
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [pow_pos hp 5, h, ax.2, cx.2, cz.2, bz.2, ay.1, by'.1]
  · linarith only [h, ax.2, bx.2, ay.1, by'.1]
  · linarith only [h, ay.2, cy.2, az.1, cz.1]
  · linarith only [h, ay.2, bz.2, cz.2, az.1, by'.1]

/-- A positive section gives the actual read values at rest, with all
threads and registers in any prescribed ball about the centre. -/
theorem positive_section [Nonempty X] (H : NormalDisk F) (hK : Section F K)
    (hk : 0 < K) (r : ℝ) (hr : 0 < r) :
    ∃ E : Execution program (World.rest X), E.Produces values ∧
      (∀ i, @dist X _ (E.line i) (F 0) < r) ∧ (∀ j, @dist X _ (E.regLine j) (F 0) < r) := by
  have near (p : Path) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist (site F K ε p) (F 0) < r :=
    Path.near H p K r hr
  obtain ⟨ε, h, ha, hb, hc, hx, hy, hz⟩ :=
    ((configuration H hK hk).and ((near A).and ((near B).and ((near C).and
      ((near x).and ((near y).and (near z))))))).exists
  obtain ⟨E, h₁, h₂, h₃⟩ := at_sites h
  refine ⟨E, h₃, ?_, ?_⟩
  · rw [h₁]
    intro i
    fin_cases i
    exacts [ha, hb, hc]
  · rw [h₂]
    intro j
    fin_cases j
    exacts [hx, hy, hz]

end PhysicalMemory.Seventeen
