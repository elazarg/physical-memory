module

public import PhysicalMemory.Probes
import PhysicalMemory.PatternProgram

/-!
# Separating probe times

The effective point moves by exactly the change of issue time. Choose
distinct displacements in an interval shorter than every positive gap
under consideration, including those used to isolate pairs of landings.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

theorem probeSpacing (T : Set ℝ) (ht : T.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ T, ∀ y ∈ T, x < y → ε ≤ y - x := by
  let pairs := (T ×ˢ T) ∩ {z : ℝ × ℝ | z.1 < z.2}
  by_cases h : pairs.Nonempty
  · obtain ⟨⟨x,y⟩, hx, hm⟩ := Set.exists_min_image pairs (fun z => z.2-z.1)
      ((ht.prod ht).inter_of_left _) h
    exact ⟨y-x, sub_pos.mpr hx.2, fun u hu v hv hlt => hm (u,v) ⟨⟨hu,hv⟩,hlt⟩⟩
  · exact ⟨1, one_pos, fun x hx y hy hlt => False.elim (h ⟨(x,y),⟨hx,hy⟩,hlt⟩)⟩

/-- No two probes need be simultaneous at issue or at their registers.
Strict comparisons, even with a round trip added, are preserved. -/
theorem perturb {I R : Type} (D : Table I R) (S : Set (Probe I R)) (hs : S.Finite) :
    ∃ t : Probe I R → ℝ, Set.InjOn t S ∧ Set.InjOn (fun p => t p + p.shift D) S ∧
      (∀ p ∈ S, ∀ q ∈ S, p.t < q.t → t p < t q) ∧
      (∀ p ∈ S, ∀ q ∈ S, p.eff D < q.eff D → t p + p.shift D < t q + q.shift D) ∧
      (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, q.eff D + D.send p.i p.x + D.back p.i p.x < r.eff D →
        t q + q.shift D + D.send p.i p.x + D.back p.i p.x < t r + r.shift D) := by
  classical
  let rt := fun pq : Probe I R × Probe I R =>
    pq.2.eff D + D.send pq.1.i pq.1.x + D.back pq.1.i pq.1.x
  let T := Probe.t '' S ∪ (fun p => p.eff D) '' S ∪ rt '' (S ×ˢ S)
  have ht : T.Finite := ((hs.image _).union (hs.image _)).union ((hs.prod hs).image _)
  have issue (p) (hp : p ∈ S) : p.t ∈ T := .inl (.inl ⟨p,hp,rfl⟩)
  have eff (p) (hp : p ∈ S) : p.eff D ∈ T := .inl (.inr ⟨p,hp,rfl⟩)
  obtain ⟨ε, hε, gap⟩ := probeSpacing T ht
  have := hs.to_subtype
  obtain ⟨n, ⟨idx⟩⟩ := Finite.exists_equiv_fin S
  obtain ⟨g, hg, hg'⟩ := exists_strictMono_between (A := Fin n) hε
  let δ := fun p => if hp : p ∈ S then g (idx ⟨p,hp⟩) else 0
  have range (p) (hp : p ∈ S) : 0 < δ p ∧ δ p < ε := by
    rw [show δ p = _ from dite_eq_left hp]
    exact hg' _
  have inj : Set.InjOn δ S := by
    intro p hp q hq he
    simp only [δ, dite_eq_left hp, dite_eq_left hq] at he
    exact congrArg Subtype.val (idx.injective (hg.injective he))
  have strict (f : Probe I R → ℝ) (hf : ∀ p ∈ S, f p ∈ T) :
      ∀ p ∈ S, ∀ q ∈ S, f p < f q → f p + δ p < f q + δ q := by
    intro p hp q hq hlt
    linarith only [gap _ (hf p hp) _ (hf q hq) hlt, (range p hp).2, (range q hq).1]
  have distinct (f : Probe I R → ℝ) (hf : ∀ p ∈ S, f p ∈ T) :
      Set.InjOn (fun p => f p + δ p) S := by
    intro p hp q hq he
    rcases lt_trichotomy (f p) (f q) with h | h | h
    · exact False.elim ((strict f hf p hp q hq h).ne he)
    · change f p + δ p = f q + δ q at he
      rw [h] at he
      exact inj hp hq (add_left_cancel he)
    · exact False.elim ((strict f hf q hq p hp h).ne he.symm)
  refine ⟨fun p => p.t + δ p, distinct _ issue, ?_, strict _ issue, ?_, ?_⟩
  · simpa only [Probe.eff, add_right_comm _ (δ _)] using distinct _ eff
  · simpa only [Probe.eff, add_right_comm _ (δ _)] using strict _ eff
  · intro p hp q hq r hr hlt
    have hm : rt (p,q) ∈ T := .inr ⟨(p,q),⟨hp,hq⟩,rfl⟩
    have h := gap _ hm _ (eff r hr) hlt
    unfold rt Probe.eff at h
    linarith only [h, (range q hq).2, (range r hr).1]

end PhysicalMemory.Fixed
