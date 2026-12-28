module

public import PhysicalMemory.TwoTableOverlap
public import PhysicalMemory.TwoTableBalance

/-!
# From intervals to signed counts

A zero signed count can hide cancellation. Where intervals of different
lengths overlap, uniqueness rules out cancellation and a lone ending
forces a write. These are the two local rules used to group the starts.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two

variable {C : Code Bool Bool} {G : C.Op → C.Op → Prop} {u q : ℝ} {t : C.Op → ℝ}

private theorem count_witness {F : Finset (C.Op × C.Op)} {l : Bool} {s : ℝ}
    (h : count C t F l s ≠ 0) :
    ∃ e, Interval C F e ∧ long C e = l ∧ start C t e = s := by
  by_contra hn
  apply h
  unfold count
  apply Finset.sum_eq_zero
  intro e he
  exact ite_eq_right (fun h => hn ⟨e, ⟨he, h.1⟩, h.2⟩)

theorem count_support (F : Finset (C.Op × C.Op)) (s : ℝ) (hs : s ∉ F.image (start C t)) :
    count C t F false s = 0 ∧ count C t F true s = 0 := by
  constructor <;> by_contra h <;> obtain ⟨e, he, _, hs'⟩ := count_witness h <;>
    exact hs (Finset.mem_image.mpr ⟨e, he.1, hs'⟩)

private theorem span_pos (hu : u ∈ Set.Ioc (3:ℝ) 6) (l : Bool) : 0 < span u l := by
  unfold span
  split <;> linarith [hu.1]

variable (shape : Shape C G) (hu : u ∈ Set.Ioc (3:ℝ) 6)
  (weak : ∀ i j, G i j → t i + weight C u i j ≤ t j)
  (ok : ∃ z : C.Op → ℝ, ∀ i j, G i j → z i + weight C q i j < z j)
  (Z : Cycle C.thread G (weight C u) t)

include shape hu weak ok Z

private theorem count_exact {e g : C.Op × C.Op} (he : Interval C Z.F e) (hg : Interval C Z.F g)
    (hd : long C e ≠ long C g) (ha : start C t g < finish C t e) (hb : start C t e < finish C t g) :
    count C t Z.F (long C e) (start C t e) = sign C e := by
  unfold count
  rw [Finset.sum_eq_single_of_mem e he.1]
  · simp [he.2]
  · intro f hf hne
    apply ite_eq_right
    rintro ⟨h, hl, hs⟩
    exact hne (unique_interval shape hu weak ok Z he ⟨hf,h⟩ hg hl.symm hs.symm hd ha hb).symm

private theorem count_both {s : ℝ} {l m : Bool} (hd : l ≠ m) (hl : count C t Z.F l s ≠ 0)
    (hm : count C t Z.F m s ≠ 0) : count C t Z.F l s = 1 ∨ count C t Z.F l s = -1 := by
  obtain ⟨e, he, rfl, rfl⟩ := count_witness hl
  obtain ⟨g, hg, rfl, hs⟩ := count_witness hm
  have ha : start C t g < finish C t e := by
    rw [interval_finish shape Z he, hs]
    exact lt_add_of_pos_right _ (span_pos hu _)
  have hb : start C t e < finish C t g := by
    rw [interval_finish shape Z hg, hs]
    exact lt_add_of_pos_right _ (span_pos hu _)
  rw [count_exact shape hu weak ok Z he hg hd ha hb]
  unfold sign
  split <;> simp

private theorem count_endpoint {s a : ℝ} {l m : Bool} (hd : l ≠ m)
    (hs : count C t Z.F l s ≠ 0)
    (hz : count C t Z.F m (s + span u l - span u m) = 0)
    (ha : count C t Z.F m a ≠ 0)
    (h₁ : a < s + span u l) (h₂ : s + span u l < a + span u m) :
    count C t Z.F l s = 1 ∧ ∀ b, s < b → b < s + span u l → count C t Z.F l b = 0 := by
  obtain ⟨e, he, rfl, rfl⟩ := count_witness hs
  obtain ⟨g, hg, rfl, rfl⟩ := count_witness ha
  rw [← interval_finish shape Z he] at hz h₁ h₂ ⊢
  rw [← interval_finish shape Z hg] at h₂
  have hepos : start C t e < finish C t e := by
    rw [interval_finish shape Z he]
    exact lt_add_of_pos_right _ (span_pos hu _)
  have lone (f : C.Op × C.Op) (hf : Interval C Z.F f) (hend : finish C t f = finish C t e) : f = e := by
    have endf := interval_finish shape Z hf
    by_cases hl : long C e = long C f
    · have same : start C t e = start C t f := by
        rw [← hl] at endf
        linarith only [interval_finish shape Z he, endf, hend]
      exact (unique_interval shape hu weak ok Z he hf hg hl same hd h₁ (hepos.trans h₂)).symm
    · have eq : long C g = long C f :=
        (by decide : ∀ i j k : Bool, i ≠ j → i ≠ k → j = k) _ _ _ hd hl
      have same : finish C t e - span u (long C f) = start C t f := by
        linarith only [hend, endf]
      have hfpos : start C t f < finish C t e := by linarith [span_pos hu (long C f)]
      rw [eq, same, count_exact shape hu weak ok Z hf he (Ne.symm hl)
        (hepos.trans_eq hend.symm) hfpos] at hz
      unfold sign at hz
      split at hz <;> norm_num at hz
  obtain ⟨plus, block⟩ := endpoint shape hu weak ok Z he hg hd h₁ h₂ lone
  refine ⟨(count_exact shape hu weak ok Z he hg hd h₁ (hepos.trans h₂)).trans plus, ?_⟩
  intro b hb₁ hb₂
  by_contra h
  obtain ⟨f, hf, hl, rfl⟩ := count_witness h
  apply block f hf hl hb₂
  rw [interval_finish shape Z hf, interval_finish shape Z he, hl]
  exact add_lt_add_left hb₁ _

theorem laws : Laws u (count C t Z.F false) (count C t Z.F true) :=
  ⟨balance shape Z, fun _ hp hq =>
    ⟨count_both shape hu weak ok Z (by decide : false ≠ true) hp hq,
      count_both shape hu weak ok Z (by decide : true ≠ false) hq hp⟩,
    fun _ _ => count_endpoint shape hu weak ok Z (by decide : false ≠ true),
    fun _ _ => count_endpoint shape hu weak ok Z (by decide : true ≠ false)⟩

end PhysicalMemory.Fixed.Two
