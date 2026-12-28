module

public import PhysicalMemory.ProfileArcs
public import PhysicalMemory.ProfileCircle
public import PhysicalMemory.ProfileOutside
public import PhysicalMemory.ProfileTree
public import PhysicalMemory.RingProfile

/-!
# Classification by seven read values

With shortest paths and free placement the only obstructions are real
trees and intrinsic circles. No completeness or compactness is required.
-/

@[expose] public section

namespace PhysicalMemory

variable {X : Type} [MetricSpace X]

theorem isRealTree_iff_no_gap (hs : ShortestPaths X) :
    IsRealTree X ↔ ¬ FourPointGap X 0 :=
  ⟨IsRealTree.no_gap, isRealTree_of_no_gap hs⟩

theorem TwoProfiles.classify (H : TwoProfiles X) (hs : ShortestPaths X) :
    IsRealTree X ∨ IsIntrinsicCircle X := by
  by_cases hu : ∀ p q : X, ¬ TwoPaths p q
  · exact .inl (H.tree hs hu)
  push Not at hu
  obtain ⟨p, q, h⟩ := hu
  obtain ⟨L, hL, α, β, ha, hb, h⟩ := H.arcs hs h
  obtain ⟨f, hf⟩ := circle_of_arcs hL ha hb h
  have h₂ : 0 < 2*L := by positivity
  exact .inr ⟨2*L, h₂, ⟨IsometryEquiv.mk (Equiv.ofBijective f
    ⟨hf.injective, H.surjective hs h₂ hf⟩) hf⟩⟩

namespace Ring

variable [Nonempty X]

theorem impossible_circle (hc : IsIntrinsicCircle X) :
    ¬ Possible (World.rest X) program values := by
  obtain ⟨L, hL, ⟨e⟩⟩ := hc
  have : Fact (0 < L) := ⟨hL⟩
  intro hp
  obtain ⟨A, B, C, y, z, h⟩ := possible_iff.mp hp
  apply circle L
  refine possible_iff.mpr ⟨e.symm A, e.symm B, e.symm C, e.symm y, e.symm z, ?_⟩
  simpa only [e.symm.dist_eq] using h

theorem impossible_iff (hs : ShortestPaths X) :
    ¬ Possible (World.rest X) program values ↔ IsRealTree X ∨ IsIntrinsicCircle X := by
  refine ⟨fun hn => (profiles hn).classify hs, ?_⟩
  rintro (ht | hc)
  · exact fun h => ht.no_gap (four_point h)
  · exact impossible_circle hc

theorem possible_iff_gap (hs : ShortestPaths X) :
    Possible (World.rest X) program values ↔ FourPointGap X 0 ∧ ¬ IsIntrinsicCircle X := by
  rw [← not_iff_not, impossible_iff hs, isRealTree_iff_no_gap hs]
  tauto

end Ring

theorem twoProfiles_iff (hs : ShortestPaths X) :
    TwoProfiles X ↔ IsRealTree X ∨ IsIntrinsicCircle X := by
  refine ⟨fun h => h.classify hs, fun h => ?_⟩
  rcases h with ht | hc
  · exact ht.twoProfiles
  · have : Nonempty X := hc.choose_spec.2.map (fun e => e 0)
    exact Ring.profiles (Ring.impossible_circle hc)

theorem Ring.possible_iff_strict (hs : ShortestPaths X) [Nonempty X] :
    Possible (World.rest X) Ring.program Ring.values ↔ StrictProfile X := by
  rw [← not_iff_not, Ring.impossible_iff hs, ← twoProfiles_iff_no_strict, twoProfiles_iff hs]

end PhysicalMemory
