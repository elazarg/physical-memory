module

public import PhysicalMemory.TwoTableIntervals

/-!
# Overlapping tight intervals with two registers

The overlap and endpoint arguments in `notes/TWOBYTWO.md`. The weak
schedule records the tight intervals. A strict schedule for the same
constraints at the original delays rules out two opposite comparisons.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two

variable {C : Code Bool Bool} {G : C.Op → C.Op → Prop} {u q : ℝ}
  {t z : C.Op → ℝ}

private theorem local_lt (hG : Shape C G)
    (weak : ∀ i j, G i j → t i + weight C u i j ≤ t j)
    {i j : C.Op} (same : C.thread i = C.thread j) (h : t i < t j) : i < j := by
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact hlt
  · exact False.elim (h.ne (congrArg t he))
  · have w := weak j i ((hG.same j i same.symm).2 hgt)
    simp [weight, same] at w
    exact False.elim (h.not_ge w)

private theorem local_le (hG : Shape C G)
    (strict : ∀ i j, G i j → z i + weight C q i j < z j)
    {i j : C.Op} (same : C.thread i = C.thread j) (h : i ≤ j) : z i ≤ z j := by
  rcases h.eq_or_lt with he | hlt
  · exact (congrArg z he).le
  · have w := strict i j ((hG.same i j same).2 hlt)
    simp [weight, same] at w
    exact w.le

private theorem writes_zero (q : ℝ) {i j : C.Op} (hi : C.write i = true)
    (hj : C.write j = true) : weight C q i j = 0 := by
  simp [weight, hi, hj]

private theorem same_bool {a b c : Bool} (h : a ≠ c) (h' : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem equal_reg {a b c d : Bool} (h : a ≠ b) (hl : (a != c) ≠ (b != d)) : c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

section

variable (K : Cycle C.thread G (weight C u) t)
  (hG : Shape C G)
  (weak : ∀ i j, G i j → t i + weight C u i j ≤ t j)
  (strict : ∀ i j, G i j → z i + weight C q i j < z j)
  {e f g : C.Op × C.Op}

private theorem endpoints (he : Interval C K.F e) :
    C.write (writer C e) = true ∧ C.write (reader C e) = false ∧
    C.thread (writer C e) ≠ C.thread (reader C e) ∧
    (G (writer C e) (reader C e) ∨ G (reader C e) (writer C e)) := by
  have h := he.2
  have h₁ := K.cross e he.1
  have h₂ := K.edge e he.1
  cases hi : C.write e.1 <;> cases hj : C.write e.2 <;> simp [hi, hj] at h
  · simp [reader, writer, hi, hj, h₁.symm, h₂]
  · simp [reader, writer, hi, hj, h₁, h₂]

include hG in
private theorem same_reg (he : Interval C K.F e) :
    C.reg (writer C e) = C.reg (reader C e) := by
  have h := (hG.cross _ _ (K.edge _ he.1) (K.cross _ he.1)).1
  cases hi : C.write e.1 <;> simp [writer, reader, hi, h]

include hG weak in
private theorem earlier (he : Interval C K.F e) {k : C.Op} (wk : C.write k = true)
    (ak : C.thread k = C.thread (reader C e)) (rk : C.reg k = C.reg (reader C e))
    (kt : t k < finish C t e) : G k (writer C e) := by
  obtain ⟨hw, hr, ha, hg⟩ := endpoints K he
  exact hG.prior _ _ hw hr ha hg k ak (local_lt hG weak ak kt) wk rk

include hG weak in
private theorem blocked (he : Interval C K.F e) {k : C.Op} (wk : C.write k = true)
    (ak : C.thread k = C.thread (reader C e)) (rk : C.reg k = C.reg (reader C e))
    (ks : start C t e < t k) (kt : t k < finish C t e) : False := by
  have h := weak k _ (earlier K hG weak he wk ak rk kt)
  rw [writes_zero _ wk (endpoints K he).1, add_zero] at h
  exact ks.not_ge h

include hG weak strict in
/-- An overlap on a single register with opposite readers would put
both indicated writes strictly before one another at the original delays. -/
private theorem overlapping (he : Interval C K.F e) (hf : Interval C K.F f)
    (hl : long C e ≠ long C f) (hef : start C t e < finish C t f)
    (hfe : start C t f < finish C t e) :
    C.thread (reader C e) = C.thread (reader C f) ∧ C.reg (reader C e) ≠ C.reg (reader C f) := by
  have same : C.thread (reader C e) = C.thread (reader C f) := by
    by_contra h
    have hreg : C.reg (reader C e) = C.reg (reader C f) := equal_reg h hl
    have ae := same_bool (endpoints K he).2.2.1 (Ne.symm h)
    have af := same_bool (endpoints K hf).2.2.1 h
    have we := (endpoints K he).1
    have wf := (endpoints K hf).1
    have e₁ := strict _ _ (earlier K hG weak hf we ae ((same_reg K hG he).trans hreg) hef)
    have f₁ := strict _ _ (earlier K hG weak he wf af ((same_reg K hG hf).trans hreg.symm) hfe)
    rw [writes_zero _ we wf, add_zero] at e₁
    rw [writes_zero _ wf we, add_zero] at f₁
    exact e₁.asymm f₁
  exact ⟨same, fun h => hl (by unfold long; rw [same,h])⟩

private theorem joined (he : e ∈ K.F) (hf : f ∈ K.F)
    (ha : C.thread e.2 = C.thread f.1) (ht : t e.2 = t f.1) : e.2 ≤ f.1 := by
  obtain ⟨g, hg, a, h, ho⟩ := K.next e he
  obtain rfl := K.uniqueSource g hg f hf (a.symm.trans ha) (h.symm.trans ht)
  exact ho

private theorem duration_eq (i : C.Op) (q : ℝ) :
    duration C q i = span q (C.thread i != C.reg i) := by
  by_cases h : C.thread i = C.reg i <;> simp [duration, span, h]

include hG strict in
private theorem no_opposites (he : Interval C K.F e) (hf : Interval C K.F f)
    (hl : long C e = long C f) (hs : start C t e = start C t f)
    (ht : finish C t e = finish C t f) (ha : C.thread (reader C e) = C.thread (reader C f))
    (hw : C.thread (writer C e) = C.thread (writer C f)) (he₁ : C.write e.1 = true)
    (hf₁ : C.write f.1 = false) : False := by
  have he₂ := (endpoints K he).2.1
  have hf₂ := (endpoints K hf).1
  simp only [reader, writer, start, finish, long, he₁, hf₁, Bool.false_eq_true, ite_false,
    ite_true] at hl hs ht ha hw he₂ hf₂
  have h₁ := local_le hG strict ha (joined K he.1 hf.1 ha ht)
  have h₂ := local_le hG strict hw.symm (joined K hf.1 he.1 hw.symm hs.symm)
  have h₃ := strict _ _ (K.edge _ he.1)
  have h₄ := strict _ _ (K.edge _ hf.1)
  simp only [weight, K.cross _ he.1, K.cross _ hf.1, he₁, he₂, hf₁, hf₂, duration_eq,
    hl, Bool.false_eq_true, ite_false, ite_true] at h₃ h₄
  linarith

end

/-- Where lengths overlap, a start and a length determine the whole interval.
In opposite directions the matching visits would already contradict strict
feasibility for the old delays. -/
theorem unique_interval (shape : Shape C G) (_hu : u ∈ Set.Ioc (3:ℝ) 6)
    (weak : ∀ i j, G i j → t i + weight C u i j ≤ t j)
    (ok : ∃ z : C.Op → ℝ, ∀ i j, G i j → z i + weight C q i j < z j)
    (Z : Cycle C.thread G (weight C u) t) {e f g : C.Op × C.Op} (he : Interval C Z.F e)
    (hf : Interval C Z.F f) (hg : Interval C Z.F g) (hl : long C e = long C f)
    (hs : start C t e = start C t f) (hd : long C e ≠ long C g)
    (h1 : start C t g < finish C t e) (h2 : start C t e < finish C t g) : e = f := by
  obtain ⟨z, strict⟩ := ok
  have ht : finish C t e = finish C t f := by
    rw [interval_finish shape Z he, interval_finish shape Z hf, hl, hs]
  have ha := (overlapping Z shape weak strict he hg hd h2 h1).1
  have hb := (overlapping Z shape weak strict hf hg (hl ▸ hd) (hs ▸ h2) (ht ▸ h1)).1
  have har := ha.trans hb.symm
  have haw : C.thread (writer C e) = C.thread (writer C f) :=
    same_bool (endpoints Z he).2.2.1 (fun h => (endpoints Z hf).2.2.1 (h.trans har))
  cases he₁ : C.write e.1 <;> cases hf₁ : C.write f.1
  · simp [reader, he₁, hf₁, finish] at ht har
    exact Z.uniqueSource _ he.1 _ hf.1 har ht
  · exact (no_opposites Z shape strict hf he hl.symm hs.symm ht.symm har.symm haw.symm hf₁ he₁).elim
  · exact (no_opposites Z shape strict he hf hl hs ht har haw he₁ hf₁).elim
  · simp [writer, he₁, hf₁, start] at hs haw
    exact Z.uniqueSource _ he.1 _ hf.1 haw hs

variable (shape : Shape C G) (hu : u ∈ Set.Ioc (3:ℝ) 6)
  (weak : ∀ i j, G i j → t i + weight C u i j ≤ t j)
  (ok : ∃ z : C.Op → ℝ, ∀ i j, G i j → z i + weight C q i j < z j)
  (Z : Cycle C.thread G (weight C u) t)

include shape in
private theorem adjacent_write {e : C.Op × C.Op} (he : Interval C Z.F e)
    (hlone : ∀ f, Interval C Z.F f → finish C t f = finish C t e → f = e) :
    ∃ k, C.write k = true ∧ C.thread k = C.thread (reader C e) ∧
        t k = finish C t e ∧ (C.write e.1 = false → k ≤ reader C e) := by
  cases he₁ : C.write e.1
  · obtain ⟨f, hf, ha, ht, ho⟩ := Z.prev _ he.1
    have hw : C.write f.2 = true := by
      by_contra hn
      have hf₁ := (shape.cross _ _ (Z.edge _ hf) (Z.cross _ hf)).2.resolve_right hn
      have hfe : f = e := hlone f ⟨hf, by rw [hf₁]; exact Ne.symm hn⟩
        (by simpa [finish,reader,he₁,hf₁] using ht)
      rw [hfe, he₁] at hf₁
      contradiction
    exact ⟨f.2, hw, by simpa [reader,he₁] using ha, by simpa [finish,reader,he₁] using ht,
      fun _ => by simpa [reader,he₁] using ho⟩
  · obtain ⟨f, hf, ha, ht, ho⟩ := Z.next _ he.1
    have hw : C.write f.1 = true := by
      by_contra hn
      have hf₂ := (shape.cross _ _ (Z.edge _ hf) (Z.cross _ hf)).2.resolve_left hn
      have hfe : f = e := hlone f ⟨hf, by rw [hf₂]; exact hn⟩
        (by simpa [finish,reader,he₁,hn] using ht.symm)
      rw [hfe] at hn
      contradiction
    exact ⟨f.1, hw, by simpa [reader,he₁] using ha.symm, by simpa [finish,reader,he₁] using ht.symm,
      by simp⟩

include shape hu weak ok in
/-- At a lone ending the other half of the visit must write. The
crossing interval blocks one register and the ending read blocks the
other until it takes place. -/
theorem endpoint {e g : C.Op × C.Op} (he : Interval C Z.F e) (hg : Interval C Z.F g)
    (hd : long C e ≠ long C g) (h1 : start C t g < finish C t e)
    (h2 : finish C t e < finish C t g)
    (hlone : ∀ f, Interval C Z.F f → finish C t f = finish C t e → f = e) :
    sign C e = 1 ∧ ∀ f, Interval C Z.F f → long C f = long C e →
      start C t f < finish C t e → finish C t e < finish C t f → False := by
  obtain ⟨z, strict⟩ := ok
  have hpos : start C t e < finish C t e := by
    rw [interval_finish shape Z he]
    unfold span
    split <;> linarith [hu.1]
  obtain ⟨k, wk, ak, tk, ord⟩ := adjacent_write shape Z he hlone
  obtain ⟨ag, rg⟩ := overlapping Z shape weak strict he hg hd (hpos.trans h2) h1
  have kg : C.reg k ≠ C.reg (reader C g) := fun h =>
    blocked Z shape weak hg wk (ak.trans ag) h (h1.trans_eq tk.symm) (tk.trans_lt h2)
  have ke := same_bool kg rg
  constructor
  · unfold sign
    apply ite_eq_left
    by_contra hn
    obtain ⟨hw,hr,ha,hg'⟩ := endpoints Z he
    have hkr : k < reader C e := (ord (Bool.eq_false_iff.mpr hn)).lt_of_ne
      (fun h => by rw [h, hr] at wk; contradiction)
    have w := weak _ _ (shape.prior _ _ hw hr ha hg' k ak hkr wk ke)
    rw [writes_zero _ wk hw, add_zero, tk] at w
    exact hpos.not_ge w
  · intro f hf hl hs ht
    obtain ⟨af, rf⟩ := overlapping Z shape weak strict hf hg (hl ▸ hd) (hs.trans h2) (h1.trans ht)
    exact blocked Z shape weak hf wk ((ak.trans ag).trans af.symm) (same_bool kg rf)
      (hs.trans_eq tk.symm) (tk.trans_lt ht)

end PhysicalMemory.Fixed.Two
