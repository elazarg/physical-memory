module

public import PhysicalMemory.BendWeighted
public import PhysicalMemory.Torus

/-!
# The weighted obstruction on flat quotients and products

Choose a shortest lift of each radius. Projection to the quotient can
only shorten the sides. For Euclidean products, squared distances add,
so the two factors can be compared independently.
-/

@[expose] public section

namespace PhysicalMemory.Bend

/-- Every quotient of a finite-dimensional Euclidean space by a closed
additive subgroup admits simultaneous lifts of three radii. -/
theorem quotient_hinges {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (G : AddSubgroup V) [IsClosed (G : Set V)] :
    ∀ A B C o : V ⧸ G, ∃ a b c : V,
      ‖a‖ = dist A o ∧ ‖b‖ = dist B o ∧ ‖c‖ = dist C o ∧
      dist A B ≤ ‖a-b‖ ∧ dist B C ≤ ‖b-c‖ ∧ dist C A ≤ ‖a-c‖ := by
  intro A B C o
  have lift (x : V ⧸ G) : ∃ v : V, (v : V ⧸ G) = x - o ∧ ‖v‖ = dist x o := by
    have h : IsClosed {v : V | (v : V ⧸ G) = x - o} :=
      isClosed_eq QuotientAddGroup.continuous_mk continuous_const
    obtain ⟨v, hv, hd⟩ := h.exists_infDist_eq_dist (Quot.exists_rep (x - o)) 0
    refine ⟨v, hv, ?_⟩
    rw [dist_eq_norm, QuotientAddGroup.norm_eq_infDist, hd, dist_zero_left]
  have side (x y : V ⧸ G) {v w : V} (hv : (v : V ⧸ G) = x - o) (hw : (w : V ⧸ G) = y - o) :
      dist x y ≤ ‖v - w‖ := by
    have h := QuotientAddGroup.norm_mk_le_norm (S := G) (m := v-w)
    rwa [QuotientAddGroup.mk_sub, hv, hw, sub_sub_sub_cancel_right, ← dist_eq_norm] at h
  obtain ⟨a, ha, ra⟩ := lift A
  obtain ⟨b, hb, rb⟩ := lift B
  obtain ⟨c, hc, rc⟩ := lift C
  exact ⟨a, b, c, ra, rb, rc, side A B ha hb, side B C hb hc,
    (dist_comm C A).trans_le (side A C ha hc)⟩

/-- Every quotient of a finite-dimensional Euclidean space by a closed
additive subgroup satisfies the weighted comparison. -/
theorem weighted_quotient {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (G : AddSubgroup V) [IsClosed (G : Set V)] :
    Weighted (V ⧸ G) :=
  weighted_of_hinges (quotient_hinges G)

/-- The comparison passes to the Euclidean product of any two metric spaces. -/
theorem Weighted.prod {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (hx : Weighted X) (hy : Weighted Y) : Weighted (WithLp 2 (X × Y)) := by
  have split (x y : WithLp 2 (X × Y)) :
      dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
    rw [WithLp.prod_dist_eq_add (by norm_num)]
    norm_num [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity :
      0 ≤ dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2)]
  intro o A B C
  simp only [split]
  linarith only [hx o.fst A.fst B.fst C.fst, hy o.snd A.snd B.snd C.snd]

/-- The intrinsic circle of any circumference. -/
theorem weighted_circle (L : ℝ) : Weighted (AddCircle L) :=
  weighted_quotient (AddSubgroup.zmultiples L)

/-- The flat cylinder with the intrinsic product distance. -/
theorem weighted_cylinder (L : ℝ) : Weighted (WithLp 2 (AddCircle L × ℝ)) :=
  (weighted_circle L).prod (weighted_inner ℝ)

/-- The rectangular flat tori of Corollary 7.6. -/
theorem weighted_torus (a : ℝ) : Weighted (FlatTorus a) :=
  (weighted_circle 1).prod (weighted_circle a)

end PhysicalMemory.Bend
