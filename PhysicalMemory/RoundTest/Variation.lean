module

public import PhysicalMemory.DoubleFactor
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Perturbing both endpoints at cubic scale

Write the squared distance between points of order r as r² times a
smooth function of the endpoints in rescaled coordinates. Its value
at r = 0 is the Euclidean squared distance. Thus a displacement of
order r³ changes the fourth-order coefficient by the flat first
variation, even when the original endpoints are on different rays.
-/

@[expose] public section

noncomputable section

namespace PhysicalMemory.RoundTest

open Filter Topology

abbrev Vec := ℝ × ℝ × ℝ

def dot (x y : Vec) : ℝ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def normSq (x : Vec) : ℝ := dot x x

def shift (x u : Vec) (r : ℝ) := r • (x + r^2 • u)

variable {X : Type} [MetricSpace X]

/-- Only the metric near the origin and its value at the origin are needed. -/
structure Tangent (M : Vec → X) : Prop where
  smooth : ContDiffAt ℝ 4 (fun p : Vec × Vec => dist (M p.1) (M p.2) ^ 2) 0
  radial : ∀ v, Tendsto (fun r : ℝ => dist (M 0) (M (r • v)) ^ 2 / r^2) (𝓝[>] 0) (𝓝 (normSq v))

private theorem factor_dist {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P × ℝ → ℝ}
    (hf : ContDiffAt ℝ 4 f 0) (h0 : ∀ x, f (x, 0) = 0) (h : ∀ x, 0 ≤ f x) :
    ∃ c : P × ℝ → ℝ, ContDiffAt ℝ 2 c 0 ∧ ∀ᶠ x in 𝓝 0, f x = x.2 ^ 2 * c x := by
  apply factor_square (k := 2) f (by norm_num; exact hf)
  have ht : Tendsto (fun x : P => (x, (0 : ℝ))) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (hf.eventually (by simp))] with x hx
  have hm : IsLocalMin (fun t => f (x,t)) 0 := .of_forall fun t => (h0 x).le.trans (h _)
  have hd : DifferentiableAt ℝ (fun t => f (x,t)) 0 :=
    (hx.differentiableAt (by norm_num)).comp (f := fun t => (x,t)) 0 (by fun_prop)
  exact ⟨h0 x, hd.hasDerivAt.congr_deriv hm.deriv_eq_zero⟩

private theorem axis_value {f c : ℝ → ℝ} {a : ℝ} (hc : ContinuousAt c 0)
    (he : ∀ᶠ t in 𝓝 0, f t = t^2 * c t) (h : Tendsto (fun t => f t / t^2) (𝓝[>] 0) (𝓝 a)) :
    c 0 = a := by
  refine tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.mono_left nhdsWithin_le_nhds) h ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
  have hn : t ≠ 0 := ne_of_gt ht'
  rw [ht, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)]

namespace Tangent

variable {M : Vec → X} (H : Tangent M)
include H

/-- The same quadratic limit works with moving base point and a
different, possibly much smaller, scale of separation. -/
theorem moving {p : ℝ → Vec} {s : ℝ → ℝ} (hp : Tendsto p (𝓝[>] 0) (𝓝 0))
    (hs : Tendsto s (𝓝[>] 0) (𝓝 0)) (hn : ∀ᶠ r in 𝓝[>] 0, s r ≠ 0) (v : Vec) :
    Tendsto (fun r => dist (M (p r)) (M (p r + s r • v)) ^ 2 / (s r)^2)
      (𝓝[>] 0) (𝓝 (normSq v)) := by
  let a (x : Vec × ℝ) := (x.1, x.1 + x.2 • v)
  have he : a 0 = 0 := by simp [a]
  have hM := H.smooth
  rw [← he] at hM
  obtain ⟨c, hc, eq⟩ := factor_dist (hM.comp (f := a) (0 : Vec × ℝ) (by unfold a; fun_prop))
    (by simp [a]) (fun _ => sq_nonneg _)
  have ha : Tendsto (fun t : ℝ => ((0 : Vec), t)) (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have h0 : c 0 = normSq v := by
    apply axis_value (c := fun t => c (0, t)) (f := fun t => dist (M 0) (M (t • v)) ^ 2)
      (hc.continuousAt.tendsto.comp ha) _ (H.radial v)
    simpa [a, Function.comp_def] using ha.eventually eq
  rw [← h0]
  have ht := hp.prodMk_nhds hs
  refine (hc.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [ht.eventually eq, hn] with r hr hr'
  change dist (M (p r)) (M (p r + s r • v)) ^ 2 = s r ^ 2 * c (p r, s r) at hr
  rw [hr, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr')]; rfl

theorem leading (x y : Vec) :
    Tendsto (fun r : ℝ => dist (M (r • x)) (M (r • y)) ^ 2 / r^2) (𝓝[>] 0) (𝓝 (normSq (y-x))) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 0) := by simpa using hr.smul_const x
  simpa [smul_sub] using H.moving hx hr ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun _ h => ne_of_gt h) (y-x)

theorem copies (x u v : Vec) :
    Tendsto (fun r : ℝ => dist (M (shift x u r)) (M (shift x v r)) ^ 2 / (r^3)^2)
      (𝓝[>] 0) (𝓝 (normSq (v-u))) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hx : Tendsto (shift x u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using! hr.smul (tendsto_const_nhds (x := x) |>.add ((hr.pow 2).smul_const u))
  have h3 : Tendsto (fun r : ℝ => r^3) (𝓝[>] 0) (𝓝 0) := by simpa using hr.pow 3
  refine (H.moving hx h3 ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun _ h => pow_ne_zero 3 (ne_of_gt h)) (v-u)).congr ?_
  intro r
  rw [show shift x u r + r^3 • (v-u) = shift x v r by unfold shift; module]

private theorem rescale (x y u v : Vec) :
    ∃ c : ℝ × ℝ → ℝ, ContDiffAt ℝ 2 c 0 ∧
      (∀ᶠ p in 𝓝 (0 : ℝ × ℝ), dist (M (p.2 • (x+p.1 • u))) (M (p.2 • (y+p.1 • v)))^2 = p.2^2*c p) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), c (s,0) = normSq (y-x + s • (v-u)) := by
  let a (p : ℝ × ℝ) := (p.2 • (x+p.1 • u), p.2 • (y+p.1 • v))
  have hM := H.smooth
  rw [← show a 0 = 0 by simp [a]] at hM
  obtain ⟨c,hc,eq⟩ := factor_dist (hM.comp (f := a) (0 : ℝ × ℝ)
    (by unfold a; fun_prop)) (by simp [a]) (fun _ => sq_nonneg _)
  refine ⟨c,hc,eq,?_⟩
  have ht : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually eq.eventually_nhds, ht.eventually (hc.eventually (by simp))] with s hs hcs
  have ha : Tendsto (fun t : ℝ => (s,t)) (𝓝 0) (𝓝 (s,0)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  rw [show y-x + s • (v-u) = y+s • v - (x+s • u) by module]
  exact axis_value (c := fun t => c (s,t)) (hcs.continuousAt.tendsto.comp ha) (ha.eventually hs)
    (H.leading _ _)

end Tangent

private theorem difference {c : ℝ × ℝ → ℝ} (hc : ContDiffAt ℝ 2 c 0) {x v : Vec}
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), c (s,0) = normSq (x + s • v)) :
    Tendsto (fun r : ℝ => (c (r^2,r) - c (0,r)) / r^2) (𝓝[>] 0) (𝓝 (2*dot x v)) := by
  let f (p : ℝ × ℝ) := c (p.2^2,p.1) - c (0,p.1)
  have hf : ContDiffAt ℝ 2 f 0 := by
    unfold f
    apply ContDiffAt.sub
    · exact ContDiffAt.comp (g := c) (f := fun p : ℝ × ℝ => (p.2^2,p.1)) _
        (by simpa using! hc) (by fun_prop)
    · exact ContDiffAt.comp (g := c) (f := fun p : ℝ × ℝ => (0,p.1)) _ hc (by fun_prop)
  have hz : ∀ᶠ r : ℝ in 𝓝 0, f (r,0) = 0 ∧ HasDerivAt (fun s => f (r,s)) 0 0 := by
    have ht : Tendsto (fun r : ℝ => ((0 : ℝ), r)) (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (hc.eventually (by simp))] with r hr
    have hd : DifferentiableAt ℝ (fun s => c (s,r)) 0 :=
      (hr.differentiableAt two_ne_zero).comp (f := fun s => (s,r)) _ (by fun_prop)
    have hs : HasDerivAt (fun s : ℝ => s^2) 0 0 := by simpa using! (hasDerivAt_id' (0 : ℝ)).pow 2
    have hd' : HasDerivAt (fun s => c (s,r)) (deriv (fun s => c (s,r)) 0) ((0:ℝ)^2) := by
      rw [zero_pow two_ne_zero]
      exact hd.hasDerivAt
    exact ⟨by simp [f], ((hd'.comp (h := fun s : ℝ => s^2) 0 hs).sub_const (c (0,r))).congr_deriv (mul_zero _)⟩
  obtain ⟨d,hd,eq⟩ := factor_square (k := 0) f (by simpa using! hf) hz
  have h0 : d 0 = 2*dot x v := by
    have ht : Tendsto (fun r : ℝ => ((0 : ℝ), r)) (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds tendsto_id
    apply axis_value (c := fun r => d (0,r)) (f := fun r => f (0,r)) (hd.continuousAt.tendsto.comp ht)
      (ht.eventually eq)
    have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have ha : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) := by simpa using hr.pow 2
    have hb : Tendsto (fun r : ℝ => 2*dot x v + r^2*normSq v) (𝓝[>] 0) (𝓝 (2*dot x v)) := by
      simpa using (ha.mul_const (normSq v)).const_add (2*dot x v)
    refine hb.congr' ?_
    filter_upwards [ha.eventually he, self_mem_nhdsWithin] with r hr' hp
    have hn : r ≠ 0 := ne_of_gt hp
    simp only [f, hr', he.self_of_nhds, zero_smul, add_zero, normSq, dot, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring
  rw [← h0]
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := hr.prodMk_nhds hr
  refine (hd.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [ht.eventually eq, self_mem_nhdsWithin] with r heq hp
  change d (r,r) = f (r,r) / r^2
  rw [heq, mul_div_cancel_left₀ _ (pow_ne_zero 2 (ne_of_gt hp))]

theorem Tangent.variation {M : Vec → X} (H : Tangent M) (x y u v : Vec) :
    Tendsto (fun r : ℝ => (dist (M (shift x u r)) (M (shift y v r))^2 -
      dist (M (r • x)) (M (r • y))^2) / r^4) (𝓝[>] 0) (𝓝 (2*dot (y-x) (v-u))) := by
  obtain ⟨c,hc,eq,he⟩ := H.rescale x y u v
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) := by simpa using hr.pow 2
  refine (difference hc he).congr' ?_
  filter_upwards [(hs.prodMk_nhds hr).eventually eq, (tendsto_const_nhds.prodMk_nhds hr).eventually eq,
    self_mem_nhdsWithin] with r h₁ h₂ hp
  have hn : r ≠ 0 := ne_of_gt hp
  simp only [zero_smul, add_zero] at h₂
  unfold shift
  rw [h₁, h₂]
  field_simp

end PhysicalMemory.RoundTest
