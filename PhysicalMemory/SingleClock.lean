module

public import PhysicalMemory.SparseTable

/-!
# One delayed connection

The exceptional table of `notes/INVERSE.md` admits a nonlinear change of
time. Use the ratio of write delays while any delayed write is in flight,
and the ratio of read delays elsewhere. A read with a pending local write
uses forwarding. For other reads the entire delayed view interval is free
of writes from that thread to that register.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

/-- Impose slope m on the intervals [a,a+b] starting in S, and slope n
on every gap. When adding an interval, replace the old change over the
part inside the new interval by the prescribed linear change. -/
private theorem clock {b m n : ℝ} (hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    {S : Set ℝ} (hs : S.Finite) :
    ∃ F : ℝ → ℝ, StrictMono F ∧
      (∀ a ∈ S, ∀ u v, a ≤ u → u ≤ v → v ≤ a + b → F v - F u = m * (v-u)) ∧
      (∀ u v, u ≤ v → (∀ a ∈ S, a + b ≤ u ∨ v ≤ a) → F v - F u = n * (v-u)) := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun x => n*x, fun _ _ h => mul_lt_mul_of_pos_left h hn,
      by simp, fun _ _ _ _ => (mul_sub _ _ _).symm⟩
  | @insert a S _ _ ih =>
    obtain ⟨F, hf, inside, outside⟩ := ih
    let c (x : ℝ) := min (a+b) (max a x)
    have mono : Monotone c := fun _ _ h => min_le_min_left _ (max_le_max_left _ h)
    have left (x) (hx : x ≤ a) : c x = a := by
      unfold c
      rw [max_eq_left hx, min_eq_right (by linarith : a ≤ a+b)]
    have right (x) (hx : a+b ≤ x) : c x = a+b :=
      min_eq_left (hx.trans (le_max_right _ _))
    have mid (x) (h₁ : a ≤ x) (h₂ : x ≤ a+b) : c x = x := by
      unfold c
      rw [max_eq_right h₁, min_eq_right h₂]
    have overlap (u v) (h : c u < c v) : u ≤ c u ∧ c v ≤ v := by
      have hl : u ≤ a+b := by
        by_contra! hu
        exact h.not_ge ((min_le_left _ _).trans (right u hu.le).ge)
      have hr : a ≤ v := by
        by_contra! hv
        exact h.not_ge ((left v hv.le).le.trans (le_min (by linarith) (le_max_left _ _)))
      exact ⟨le_min hl (le_max_right _ _), (min_le_right _ _).trans (max_le hr le_rfl)⟩
    refine ⟨fun x => F x - F (c x) + m * c x, ?_, ?_, ?_⟩
    · intro u v h
      dsimp only
      rcases (mono h.le).eq_or_lt with h' | h'
      · rw [h']
        linarith only [hf h]
      · obtain ⟨hl, hr⟩ := overlap _ _ h'
        linarith only [hf.monotone hl, hf.monotone hr, mul_lt_mul_of_pos_left h' hm]
    · intro x hx u v h₁ h₂ h₃
      dsimp only
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · rw [mid u h₁ (h₂.trans h₃), mid v (h₁.trans h₂) h₃]
        ring
      · have sub : F (c v) - F (c u) = m * (c v - c u) := by
          rcases (mono h₂).eq_or_lt with h | h
          · rw [h]; ring
          · obtain ⟨hl, hr⟩ := overlap _ _ h
            exact inside _ hx _ _ (h₁.trans hl) h.le (hr.trans h₃)
        linarith only [sub, inside x hx u v h₁ h₂ h₃]
    · intro u v h hu
      dsimp only
      have eq : c u = c v := by
        rcases hu a (Set.mem_insert _ _) with ha | ha
        · exact (right _ ha).trans (right _ (ha.trans h)).symm
        · exact (left _ (h.trans ha)).trans (left _ ha).symm
      rw [eq]
      linarith only [outside u v h (fun x hx => hu x (Set.mem_insert_of_mem _ hx))]

variable {I R : Type} [Finite I] [Finite R] {D E : Table I R} {i : I} {x : R}

/-- All positive choices of the two delays of a single connection yield
the same full executions. No tagging or distinct read times are required. -/
theorem single_full (hd : D.Single i x) (he : E.Single i x) : Full D E := by
  intro C t v ht hv
  let S := t '' {w | C.write w = true ∧ C.thread w = i ∧ C.reg w = x}
  let m := E.send i x / D.send i x
  let n := E.back i x / D.back i x
  have hm : 0 < m := div_pos he.2.1 hd.2.1
  have hn : 0 < n := div_pos he.2.2 hd.2.2
  have slope : n * D.back i x = E.back i x := div_mul_cancel₀ _ hd.2.2.ne'
  obtain ⟨F, mono, inside, outside⟩ := clock hd.2.1 hm hn (show S.Finite from (Set.toFinite _).image _)
  let u := F ∘ t
  have land (w : C.Op) (hw : C.write w = true) :
      C.mark E u w = F (C.mark D t w) := by
    simp only [Code.mark, hw, ↓reduceIte, u, Function.comp_apply]
    by_cases h : C.thread w = i ∧ C.reg w = x
    · rw [h.1, h.2]
      have h₁ := inside (t w) ⟨w, ⟨hw,h⟩, rfl⟩ _ _ le_rfl (le_add_of_nonneg_right hd.2.1.le) le_rfl
      rw [add_sub_cancel_left] at h₁
      have h₂ : m * D.send i x = E.send i x := div_mul_cancel₀ _ hd.2.1.ne'
      linarith only [h₁, h₂]
    · have h' := not_and_or.mp h
      rw [(hd.1 _ _ h').1, (he.1 _ _ h').1, add_zero, add_zero]
  have compare (w w' : C.Op) (hw : C.write w = true) (hw' : C.write w' = true) :
      C.mark D t w ≤ C.mark D t w' ↔ C.mark E u w ≤ C.mark E u w' := by
    rw [land w hw, land w' hw', mono.le_iff_le]
  refine ⟨u, ⟨fun a b ha hb => mono (ht.ordered _ _ ha hb), ?_⟩, ?_, fun a b ha hb _ => compare a b ha hb⟩
  · intro a b wa wb hr hn h
    rw [land a wa, land b wb] at h
    exact ht.distinct _ _ wa wb hr hn (mono.injective h)
  intro r hr
  have exact_view (eq : C.mark E u r = F (C.mark D t r)) : C.Returns E u r (v r) := by
    refine ReadsValue.congr ?_ ?_ (hv r hr)
    · intro w hw
      rw [land w (C.isWrite.mp hw).1, eq, mono.le_iff_le]
    · exact fun w w' hw hw' _ _ => (compare w w' (C.isWrite.mp hw).1 (C.isWrite.mp hw').1).1
  by_cases special : C.thread r = i ∧ C.reg r = x
  · have viewD : C.mark D t r = t r - D.back i x := by
      simp [Code.mark, hr, special.1, special.2, sub_eq_add_neg]
    have viewE : C.mark E u r = F (t r) - E.back i x := by
      simp [Code.mark, hr, special.1, special.2, u, sub_eq_add_neg]
    -- From a point beyond all previous landings to this read, F has the read slope.
    have gap (l : ℝ) (hl : l ≤ t r)
        (prev : ∀ w, C.program.IsWrite w (C.reg r) → C.program.Before w r → C.mark D t w ≤ l) :
        F (t r) - F l = n * (t r - l) := by
      apply outside _ _ hl
      rintro _ ⟨w, ⟨hw, hi, hx⟩, rfl⟩
      have ht' := hi.trans special.1.symm
      rcases lt_trichotomy w r with h | h | h
      · have h' := prev w (C.isWrite.mpr ⟨hw, hx.trans special.2.symm⟩) ⟨ht', h⟩
        left
        simpa only [Code.mark, hw, ↓reduceIte, hi, hx] using h'
      · exact .inr (congrArg t h.symm).le
      · exact .inr (ht.ordered r w ht'.symm h).le
    rcases hv r hr with ⟨w, hw, hb, pending, last⟩ | ⟨own, _⟩
    · -- A forwarded write is the latest prior local write, and stays pending.
      have earlier (j : C.Op) (hj : C.program.IsWrite j (C.reg r)) (hj' : C.program.Before j r) :
          j ≤ w ∧ C.mark D t j ≤ C.mark D t w := by
        have thread : C.thread j = C.thread w := hj'.1.trans hb.1.symm
        have reg : C.reg j = C.reg w := (C.isWrite.mp hj).2.trans (C.write_iff.mp hw).2.1.symm
        simp only [Code.mark, (C.isWrite.mp hj).1, (C.write_iff.mp hw).1, ↓reduceIte, thread, reg,
          add_le_add_iff_right]
        rcases lt_trichotomy j w with h | h | h
        · exact ⟨h.le, (ht.ordered _ _ thread h).le⟩
        · exact ⟨h.le, (congrArg t h).le⟩
        · have h' : C.mark D t w < C.mark D t j := by
            simp only [Code.mark, (C.isWrite.mp hj).1, (C.write_iff.mp hw).1, ↓reduceIte, thread, reg]
            exact add_lt_add_left (ht.ordered _ _ thread.symm h) _
          exact False.elim (h.not_ge (last j hj hj' ((lt_of_not_ge pending).trans h').not_ge))
      refine .inl ⟨w, hw, hb, ?_, fun j hj hj' _ => (earlier j hj hj').1⟩
      dsimp only at pending ⊢
      rw [viewD] at pending
      rw [viewE, land w (C.write_iff.mp hw).1]
      rcases le_total (t r) (C.mark D t w) with hl | hl
      · linarith only [mono.monotone hl, he.2.2]
      · have h := gap _ hl (fun j hj hj' => (earlier j hj hj').2)
        have hlt : t r - C.mark D t w < D.back i x := by linarith only [pending]
        linarith only [h, slope, mul_lt_mul_of_pos_left hlt hn]
    · -- With no pending write the whole read window has the read slope.
      apply exact_view
      rw [viewE]
      have h := gap (C.mark D t r) (by rw [viewD]; exact sub_le_self _ hd.2.2.le) own
      rw [show t r - C.mark D t r = D.back i x by rw [viewD, sub_sub_cancel], slope] at h
      linarith only [h]
  · apply exact_view
    have h := not_and_or.mp special
    simp [Code.mark, hr, u, (hd.1 _ _ h).2, (he.1 _ _ h).2]

end PhysicalMemory.Fixed
