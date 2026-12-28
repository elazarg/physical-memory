module

public import PhysicalMemory.Geometry.Cut
public import PhysicalMemory.Geometry.Probes
public import PhysicalMemory.LoopSeventeenComplete

/-!
# The first distance at which shortest paths can split

Fix a point of a complete Riemannian manifold from which there are two
shortest paths to at least one other point. The distances to such points
have a positive lower bound. The open shrinking map from `Geometry.Cut`
extends every shorter nontrivial segment to the infimum of these distances.
On a positive-dimensional closed manifold every point can be used.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory.LoopSeventeen

open Set Filter Topology Metric Manifold Bundle

variable {X : Type} [MetricSpace X]

/-- Distances from p admitting two distinct shortest paths. -/
def splitDistances (X : Type) [MetricSpace X] (p : X) : Set ℝ :=
  {r | ∃ y, TwoPaths p y ∧ dist p y = r}

/-- Infimum at a fixed base point, used when `splitDistances X p` is nonempty. -/
noncomputable def radius (X : Type) [MetricSpace X] (p : X) : ℝ := sInf (splitDistances X p)

theorem radius_le {x y : X} (h : TwoPaths x y) : radius X x ≤ dist x y := by
  refine csInf_le ⟨0, ?_⟩ ⟨y,h,rfl⟩
  rintro _ ⟨_,_,rfl⟩
  exact dist_nonneg

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

local notation "V" => EuclideanSpace ℝ (Fin d)

/-- If all shortest paths from `x` were unique, the shrinking map would
embed the whole compact manifold as a nonempty open set in its chart. -/
theorem exists_two (hd : 0 < d) (hX : IsClosedRiemannian d X) (x : X) :
    ∃ y, TwoPaths x y := by
  have := hX.compact
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_contra! hno
  obtain ⟨s, -, θ, -, hsrc, hc, -, hopen⟩ := exists_open_shrink (E := V) hX.shortestPaths
    (hX.locallyNonBranching.nonBranching hX.shortestPaths) x (T := ∅)
    (fun w hw => absurd hw (hno w)) isClosed_empty
  rw [compl_empty] at hc hopen
  have k1 : IsCompact (extChartAt 𝓘(ℝ, V) x '' (θ '' univ)) :=
    (isCompact_univ.image_of_continuousOn hc).image_of_continuousOn
      ((continuousOn_extChartAt x).mono (by rintro _ ⟨y, -, rfl⟩; exact hsrc y))
  have k2 : IsOpen (extChartAt 𝓘(ℝ, V) x '' (θ '' univ)) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩; exact hopen y (notMem_empty y))
  have k3 := IsClopen.eq_univ ⟨k1.isClosed, k2⟩ ⟨_, mem_image_of_mem _ (mem_image_of_mem θ (mem_univ x))⟩
  have := NormedSpace.noncompactSpace ℝ V
  exact noncompact_univ V (k3 ▸ k1)

private theorem nonempty {p q : X} (h : TwoPaths p q) : (splitDistances X p).Nonempty :=
  ⟨_,q,h,rfl⟩

theorem radius_pos (hX : IsCompleteRiemannian d X) {p q : X} (ht : TwoPaths p q) :
    0 < radius X p := by
  obtain ⟨δ,hδ,hu⟩ := hX.locallyUniquePaths p
  refine hδ.trans_le (le_csInf (nonempty ht) ?_)
  rintro _ ⟨y,⟨z,z',hne,he,hz,hz'⟩,rfl⟩
  by_contra! h
  exact hne (hu p (mem_ball_self hδ) y (mem_ball'.2 h) z z' hz hz' he)

/-- Move the image of `y` slightly forward on its shortest path. Openness
gives a new endpoint. The two paths agree beyond their common initial
segment by nonbranching. -/
private theorem extend_step (hX : IsCompleteRiemannian d X) {x y : X} {L : ℝ}
    (hu : ∀ w, dist x w < L → ¬ TwoPaths x w) (hxy : dist x y < L)
    (hne : x ≠ y) : ∃ y', dist x y < dist x y' ∧ dist x y' < L ∧ dist x y + dist y y' = dist x y' := by
  have := hX.proper
  have hS := hX.shortestPaths
  have hN := hX.locallyNonBranching.nonBranching hS
  let T := (ball x L)ᶜ
  have hT : ∀ w, TwoPaths x w → w ∈ T := fun w h hw => hu w (mem_ball'.1 hw) h
  have hy : y ∉ T := fun h => h (mem_ball'.2 hxy)
  obtain ⟨s, hs, θ, hθ, hsrc, -, -, hopen⟩ :=
    exists_open_shrink_of_bounded (E := V) hS hN x hT isOpen_ball.isClosed_compl
      (dist_nonneg.trans hxy.le) (fun w hw => (mem_ball'.1 (not_not.mp hw)).le)
  have hd := dist_pos.2 hne
  obtain ⟨σ, σ0, σ1, hσ⟩ := hS x y
  have gx (t : ℝ) (ht : t ∈ Icc 0 (dist x y)) : dist x (σ t) = t := by
    have := hσ 0 ⟨le_rfl, dist_nonneg⟩ t ht
    rwa [σ0, sub_zero, abs_of_nonneg ht.1] at this
  have gy (t : ℝ) (ht : t ∈ Icc 0 (dist x y)) : dist (σ t) y = dist x y - t := by
    have := hσ t ht _ ⟨dist_nonneg, le_rfl⟩
    rwa [σ1, abs_of_nonneg (sub_nonneg.2 ht.2)] at this
  have hsd : s * dist x y ∈ Ioo 0 (dist x y) := ⟨mul_pos hs.1 hd, by nlinarith [hs.2]⟩
  have hz : σ (s * dist x y) = θ y := by
    by_contra hneq
    have m := Ioo_subset_Icc_self hsd
    apply hy (hT y ⟨_, _, hneq, (gx _ m).trans (hθ y).1.symm, ?_, (hθ y).add_eq⟩)
    rw [gx _ m, gy _ m]; ring
  have c1 : ContinuousAt σ (s * dist x y) :=
    (LipschitzOnWith.continuousOn (K := 1) (s := Icc 0 (dist x y)) (.of_dist_le_mul fun a ha b hb => by
      rw [hσ a ha b hb, dist_comm, Real.dist_eq, NNReal.coe_one, one_mul])).continuousAt (Icc_mem_nhds hsd.1 hsd.2)
  have c2 := (isOpen_extChartAt_source (I := 𝓘(ℝ, V)) x).mem_nhds (show σ (s * dist x y) ∈ _ by rw [hz]; exact hsrc y hxy.le)
  have hσc : ContinuousAt (fun t => extChartAt 𝓘(ℝ, V) x (σ t)) (s * dist x y) :=
    ContinuousAt.comp (g := extChartAt 𝓘(ℝ, V) x) ((continuousOn_extChartAt x).continuousAt c2) c1
  have hev := (hσc.eventually_mem (by rw [hz]; exact hopen y hy)).and (c1.eventually_mem c2)
  obtain ⟨t, ⟨⟨_, ⟨y', hy', rfl⟩, ht⟩, hsrc'⟩, ht'⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (s * dist x y)))).and (Ioo_mem_nhdsGT hsd.2)).exists
  have mt : t ∈ Icc 0 (dist x y) := ⟨hsd.1.le.trans ht'.1.le, ht'.2.le⟩
  have hz' := gx t mt
  have hzy := gy t mt
  have ht0 : 0 < t := hsd.1.trans ht'.1
  have hy'' : dist x y' < L := mem_ball'.1 (not_not.mp hy')
  have e0 : θ y' = σ t := (extChartAt 𝓘(ℝ, V) x).injOn (hsrc y' hy''.le) hsrc' ht
  have e1 : t = s * dist x y' := by rw [← hz', ← e0]; exact (hθ y').1
  have e2 := (hθ y').add_eq
  rw [e0, hz'] at e2
  have hlt : dist x y < dist x y' := by
    have := ht'.1; rw [e1] at this; exact lt_of_mul_lt_mul_left this hs.1.le
  have eq := hN x (σ t) y y' (dist_pos.1 (by rw [hz']; exact ht0))
    (by rw [hz', hzy]; ring) (by rw [hz']; exact e2.symm)
  rw [abs_of_neg (by linarith : dist (σ t) y - dist (σ t) y' < 0)] at eq
  exact ⟨y', hlt, hy'', by linarith⟩

/-- If shortest paths from x are unique at distances below L, every
shorter nontrivial segment from x extends to distance L. Compactness of
one closed ball suffices for the longest extension. -/
theorem extend_to (hX : IsCompleteRiemannian d X) {x y : X} {L : ℝ}
    (hu : ∀ w, dist x w < L → ¬ TwoPaths x w) (hxy : dist x y < L)
    (hne : x ≠ y) : ∃ z, dist x z = L ∧ dist x y + dist y z = dist x z := by
  have := hX.proper
  have hK : IsCompact (closedBall x L ∩ {w | dist x y + dist y w = dist x w}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
  obtain ⟨w, ⟨hw, he⟩, hmax⟩ := hK.exists_isMaxOn ⟨y, mem_closedBall'.2 hxy.le, by simp⟩
    (f := fun w => dist x w) (by fun_prop)
  change dist x y + dist y w = dist x w at he
  refine ⟨w, le_antisymm (mem_closedBall'.1 hw) ?_, he⟩
  by_contra! hlt
  have hxw : x ≠ w := dist_pos.1 (by linarith [dist_pos.2 hne, dist_nonneg (x := y) (y := w)])
  obtain ⟨w', hlt', hr, hw'⟩ := extend_step hX hu hlt hxw
  refine hlt'.not_ge (hmax ⟨mem_closedBall'.2 hr.le, ?_⟩)
  change dist x y + dist y w' = dist x w'
  linarith [dist_triangle x y w', dist_triangle y w w']

/-- Every shorter nontrivial segment extends to the first distance at
which two shortest paths can occur. -/
theorem extend (hX : IsCompleteRiemannian d X) {x y : X} (hxy : dist x y < radius X x)
    (hne : x ≠ y) : ∃ z, dist x z = radius X x ∧ dist x y + dist y z = dist x z :=
  extend_to hX (fun _ hw h => (radius_le h).not_gt hw) hxy hne

/-- A nontrivial segment fixes the direction and hence its endpoint at
the specified distance. -/
theorem extend_unique (hX : IsCompleteRiemannian d X) {x y : X}
    (hxy : dist x y < radius X x) (hne : x ≠ y) :
    ∃! z, dist x z = radius X x ∧ dist x y + dist y z = dist x z := by
  obtain ⟨z, hz, he⟩ := extend hX hxy hne
  refine ⟨z, ⟨hz, he⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  have h := hX.locallyNonBranching.nonBranching hX.shortestPaths x y w z hne hw'.symm he.symm
  rw [show dist y w = dist y z by linarith, sub_self, abs_zero] at h
  exact dist_eq_zero.1 h.symm

/-- Find a midpoint of a path through a specified point on its second half. -/
private theorem midpoint_before (hS : ShortestPaths X) {p q z : X}
    (hz : dist p z + dist z q = dist p q) (hh : dist p q / 2 ≤ dist p z) :
    ∃ a, Divides p q (1/2) a ∧ dist p z = dist p a + dist a z := by
  obtain ⟨σ,h0,h1,hσ⟩ := hS p z
  let t := dist p q / 2
  have ht : t ∈ Icc 0 (dist p z) := ⟨by unfold t; positivity, hh⟩
  have hp := hσ 0 ⟨le_rfl, dist_nonneg⟩ t ht
  have hz' := hσ t ht _ ⟨dist_nonneg, le_rfl⟩
  rw [h0, sub_zero, abs_of_nonneg ht.1] at hp
  rw [h1, abs_of_nonneg (sub_nonneg.2 ht.2)] at hz'
  have he : t = dist p q / 2 := rfl
  exact ⟨σ t, ⟨by linarith, by linarith [dist_triangle p (σ t) q, dist_triangle (σ t) z q]⟩,
    by linarith⟩

private theorem midpoints_before (hS : ShortestPaths X) (hN : NonBranching X)
    {p q z z' : X} (hn : z ≠ z') (he : dist p z = dist p z')
    (hz : dist p z + dist z q = dist p q) (hz' : dist p z' + dist z' q = dist p q)
    (hh : dist p q / 2 ≤ dist p z) :
    ∃ a b, Divides p q (1/2) a ∧ Divides p q (1/2) b ∧ a ≠ b := by
  obtain ⟨a,ha,haz⟩ := midpoint_before hS hz hh
  obtain ⟨b,hb,hbz⟩ := midpoint_before hS hz' (hh.trans_eq he)
  refine ⟨a,b,ha,hb,?_⟩
  rintro rfl
  have hpz : 0 < dist p z := by
    by_contra! h
    exact hn ((dist_le_zero.1 h).symm.trans (dist_le_zero.1 (he.ge.trans h)))
  have hpa : p ≠ a := dist_pos.1 (by linarith [ha.1, dist_nonneg (x := z) (y := q)])
  have h := hN p a z z' hpa haz hbz
  rw [show dist a z = dist a z' by linarith, sub_self, abs_zero] at h
  exact hn (dist_eq_zero.1 h.symm)

/-- Distinct shortest paths cannot share a midpoint. -/
theorem two_midpoints (hX : IsCompleteRiemannian d X) {p q : X} (h : TwoPaths p q) :
    ∃ a b, Divides p q (1/2) a ∧ Divides p q (1/2) b ∧ a ≠ b := by
  obtain ⟨z,z',hn,he,hz,hz'⟩ := h
  have hS := hX.shortestPaths
  have hN := hX.locallyNonBranching.nonBranching hS
  rcases le_total (dist p q / 2) (dist p z) with hh | hh
  · exact midpoints_before hS hN hn he hz hz' hh
  obtain ⟨a,b,ha,hb,hab⟩ := midpoints_before hS hN (p := q) (q := p) hn
    (by rw [dist_comm q z, dist_comm q z']; linarith)
    (by rw [dist_comm q z, dist_comm z p, dist_comm q p]; linarith)
    (by rw [dist_comm q z', dist_comm z' p, dist_comm q p]; linarith)
    (by rw [dist_comm q p, dist_comm q z]; linarith)
  have flip (a : X) (ha : Divides q p (1/2) a) : Divides p q (1/2) a := by
    rw [Divides, dist_comm p a, dist_comm a q, dist_comm p q]
    constructor <;> linarith [ha.1, ha.2]
  exact ⟨a,b,flip a ha,flip b hb,hab⟩

/-- If distinct midpoints are opposite, they stay apart in the limit.
To find a nearest point joined to p by two shortest paths, it suffices
to minimize over the closed ball through any one such point. -/
theorem radius_attained (hX : IsCompleteRiemannian d X)
    (hop : ∀ p q a b : X, Divides p q (1/2) a → Divides p q (1/2) b → a ≠ b → dist a b = dist p q)
    {p q : X} (ht : TwoPaths p q) :
    ∃ y a b : X, Divides p y (1/2) a ∧ Divides p y (1/2) b ∧ a ≠ b ∧ dist p y = radius X p := by
  have := hX.proper
  let K := closedBall p (dist p q)
  have hk : IsCompact K := isCompact_closedBall _ _
  let S := {u : X × X × X | Divides p u.1 (1/2) u.2.1 ∧
    Divides p u.1 (1/2) u.2.2 ∧ dist u.2.1 u.2.2 = dist p u.1 ∧ radius X p ≤ dist p u.1}
  have hs : IsClosed S := by
    unfold S Divides
    simp only [ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_eq | apply isClosed_le
    all_goals fun_prop
  have mem {y : X} (h : TwoPaths p y) (hle : dist p y ≤ dist p q) :
      ∃ a b : X, (y,a,b) ∈ (K ×ˢ K ×ˢ K) ∩ S := by
    obtain ⟨a,b,ha,hb,hn⟩ := two_midpoints hX h
    have half {m : X} (hm : Divides p y (1/2) m) : m ∈ K :=
      mem_closedBall'.2 (by linarith [hm.1, dist_nonneg (x := p) (y := y)])
    exact ⟨a,b,⟨mem_closedBall'.2 hle, half ha, half hb⟩,ha,hb,hop _ _ _ _ ha hb hn,radius_le h⟩
  obtain ⟨a₀,b₀,h₀⟩ := mem ht le_rfl
  obtain ⟨⟨y,a,b⟩,⟨_,ha,hb,he,hr⟩,hmin⟩ := ((hk.prod (hk.prod hk)).inter_right hs).exists_isMinOn
    ⟨_,h₀⟩ (f := fun u => dist p u.1) (by fun_prop)
  refine ⟨y,a,b,ha,hb,dist_pos.1 ((radius_pos hX ht).trans_le (hr.trans he.ge)),
    le_antisymm (le_csInf (nonempty ht) ?_) hr⟩
  rintro _ ⟨w,h,rfl⟩
  rcases le_total (dist p w) (dist p q) with hw | hw
  · obtain ⟨a,b,hm⟩ := mem h hw
    exact hmin hm
  · exact (hmin h₀).trans hw

/-- Under the same midpoint condition a sphere of radius `radius X p` has
no isolated points. Otherwise a small open ball just before the isolated
point would consist entirely of paths to it with one common midpoint.
Nonbranching would put this open ball on a line. -/
theorem nearby_sphere (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X)
    (hop : ∀ p q a b : X, Divides p q (1/2) a → Divides p q (1/2) b → a ≠ b → dist a b = dist p q)
    {p w : X} (ht : TwoPaths p w) (q : X) (hpq : dist p q = radius X p) {ε : ℝ} (hε : 0 < ε) :
    ∃ q', dist p q' = radius X p ∧ q' ≠ q ∧ dist q' q < ε := by
  have hr := radius_pos hX ht
  let δ := min (radius X p / 4) (ε / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h₁ : δ ≤ radius X p / 4 := min_le_left _ _
  have h₂ : δ ≤ ε / 4 := min_le_right _ _
  obtain ⟨σ,h0,h1,hσ⟩ := hX.shortestPaths p q
  have ht : dist p q - δ ∈ Icc 0 (dist p q) := ⟨by linarith, by linarith⟩
  let z := σ (dist p q - δ)
  have hz : dist p z = dist p q - δ := by
    have h := hσ 0 ⟨le_rfl, dist_nonneg⟩ _ ht
    rwa [h0, sub_zero, abs_of_nonneg ht.1] at h
  have hz' : dist z q = δ := by
    have h := hσ _ ht _ ⟨dist_nonneg, le_rfl⟩
    rwa [h1, sub_sub_cancel, abs_of_pos hδ] at h
  by_contra! hno
  have mid (y : X) (hy : y ∈ ball z (δ / 3)) :
      ∃ a, Divides p q (1/2) a ∧ dist p y = dist p a + dist a y ∧ dist a y < radius X p / 2 - δ / 2 := by
    rw [mem_ball] at hy
    have hpy : dist p y < radius X p - δ / 2 := by linarith [dist_triangle_right p y z]
    have hpy' : dist p q / 2 ≤ dist p y := by linarith [dist_triangle p y z]
    obtain ⟨q',he,hy'⟩ := extend hX (show dist p y < radius X p by linarith)
      (dist_pos.1 (by linarith))
    have hclose : dist q' q < ε := by
      linarith [dist_triangle4 q' y z q, dist_comm y q', dist_triangle p y z]
    have hq : q' = q := by_contra fun hn => hclose.not_ge (hno q' he hn)
    subst q'
    obtain ⟨a,ha,haz⟩ := midpoint_before hX.shortestPaths hy' hpy'
    exact ⟨a,ha,haz,by linarith [ha.1]⟩
  apply (threePoints_of_chartedSpace (X := X) hd).not_line isOpen_ball
    (show (ball z (δ / 3)).Nonempty from ⟨z, mem_ball_self (by positivity)⟩) (dist p)
  intro y hy w hw
  obtain ⟨a,ha,hay,hya⟩ := mid y hy
  obtain ⟨b,hb,hbw,hwb⟩ := mid w hw
  have hab : a = b := by
    by_contra hn
    have he := hop p q a b ha hb hn
    have hyw : dist y w < δ := by
      rw [mem_ball] at hy hw
      linarith [dist_triangle_right y w z]
    linarith [dist_triangle4 a y w b, dist_comm w b]
  subst b
  have hpa : p ≠ a := dist_pos.1 (by linarith [ha.1])
  rw [hay,hbw,add_sub_add_left_eq_sub]
  exact hX.locallyNonBranching.nonBranching hX.shortestPaths p a y w hpa hay hbw

end PhysicalMemory.LoopSeventeen
