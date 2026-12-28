module

public import PhysicalMemory.Probes
public import PhysicalMemory.TableGlue
public import PhysicalMemory.Ratio

/-!
# Fixed tables with three or more columns

For two threads, a column with prescribed roles compares the first clock
to the second with a fixed shift. Two columns give a reference difference.
A third column may require comparing two writes using one of their writers.
Space these probes far enough apart to observe each comparison separately.
The ratio lemma permits this restriction, even when only one orientation
of the write comparison is recorded in each experiment.
-/


namespace PhysicalMemory.Fixed

namespace Columns

variable {I R : Type} {D E : Table I R}

/-- A uniform margin for the finitely many strict comparisons. -/
private theorem margin (F S : Finset ℝ) (d w : ℝ) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧
      (∀ x ∈ F, ∀ y ∈ F, (x+d < y → x+d+4*e < y) ∧ (y < x+d → y+4*e < x+d)) ∧
      (∀ x ∈ S, ∀ y ∈ F, (x+w < y → x+w+4*e < y) ∧ (y < x+w → y+4*e < x+w)) := by
  let gaps (G : Finset ℝ) (v : ℝ) :=
    (G ×ˢ F).image fun p : ℝ × ℝ => |p.1 + v - p.2| / 4
  let P := (insert 1 (gaps F d ∪ gaps S w)).filter fun r => 0 < r
  have h1 : (1:ℝ) ∈ P := by simp [P]
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image P id ⟨_, h1⟩
  obtain ⟨e, he, hem⟩ := exists_between (Finset.mem_filter.mp hm).2
  have small (G : Finset ℝ) (v : ℝ) (hg : gaps G v ⊆ gaps F d ∪ gaps S w) :
      ∀ x ∈ G, ∀ y ∈ F, (x+v < y → x+v+4*e < y) ∧ (y < x+v → y+4*e < x+v) := by
    intro x hx y hy
    have hmem : |x+v-y|/4 ∈ gaps G v :=
      Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩
    have hlt (h : x+v ≠ y) : e < |x+v-y|/4 := by
      have hp := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num : (0:ℝ) < 4)
      exact hem.trans_le (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (hg hmem), hp⟩))
    constructor
    · intro hl
      have hb := hlt hl.ne
      rw [abs_of_neg (sub_neg.mpr hl)] at hb
      linarith
    · intro hl
      have hb := hlt hl.ne'
      rw [abs_of_pos (sub_pos.mpr hl)] at hb
      linarith
  exact ⟨e, he, hem.trans_le (hmin _ h1), small F d Finset.subset_union_left,
    small S w Finset.subset_union_right⟩

/-- Both writes in a pair have effective times translated by the same
sample point. A gap after the later one lets the first writer read its tag. -/
private theorem isolated {K l u t : ℝ} {S : Finset ℝ} {T : Set (Probe I R)}
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → K < |x-y|) (ht : t ∈ S)
    (p q : ℝ → Probe I R) (hne : (p t).i ≠ (q t).i)
    (hp : ∀ s, (p s).eff D = s + l) (hq : ∀ s, (q s).eff D = s + u)
    (hlu : l < u) (hgap : u + D.send (p t).i (p t).x + D.back (p t).i (p t).x < K + l)
    (hT : ∀ r ∈ T, r.x = (p t).x → ∃ s ∈ S, r = p s ∨ r = q s) :
    Isolated D T (p t) (q t) := by
  refine ⟨hne, by rw [hp,hq]; linarith, ?_⟩
  intro r hr hx hne₁ hne₂
  obtain ⟨s, hmem, h⟩ := hT r hr hx
  have hst : s ≠ t := by
    rintro rfl
    exact h.elim hne₁ hne₂
  have hk := hs s hmem t ht hst
  have hb := D.back_nonneg (p t).i (p t).x
  have hw := D.send_nonneg (p t).i (p t).x
  have box : s + l ≤ r.eff D ∧ r.eff D ≤ s + u := by
    rcases h with rfl | rfl
    · rw [hp]; constructor <;> linarith
    · rw [hq]; constructor <;> linarith
  rw [hp,hq]
  rcases lt_or_gt_of_ne hst with hl | hl
  · rw [abs_of_neg (sub_neg.mpr hl)] at hk
    left; linarith
  · rw [abs_of_pos (sub_pos.mpr hl)] at hk
    right; linarith

structure Column (R : Type) where
  x : R
  a : Bool
  b : Bool

variable (i j : I) (c : Column R)

/-- Difference of effective shifts from i and j at one column. -/
private noncomputable def mark (i j : I) (c : Column R) (D : Table I R) : ℝ :=
  (if c.a then D.send i c.x else -D.back i c.x) -
  (if c.b then D.send j c.x else -D.back j c.x)

private noncomputable def left (i : I) (c : Column R) (δ s : ℝ) : Probe I R :=
  ⟨i, c.x, c.a, s + δ⟩

private noncomputable def right (i j : I) (c : Column R) (D : Table I R) (δ s : ℝ) : Probe I R :=
  ⟨j, c.x, c.b, s + mark i j c D + 2*δ⟩

private noncomputable def pairs (i j : I) (c : Column R) (D : Table I R) (δ : ℝ) (S : Finset ℝ) : Set (Probe I R) :=
  left i c δ '' (S : Set ℝ) ∪ right i j c D δ '' (S : Set ℝ)

private theorem pairs_finite (D : Table I R) (δ : ℝ) (S : Finset ℝ) :
    (pairs i j c D δ S).Finite :=
  ((S.finite_toSet).image _).union ((S.finite_toSet).image _)

private theorem pairs_mem {δ s : ℝ} {S : Finset ℝ} (hs : s ∈ S) :
    left i c δ s ∈ pairs i j c D δ S ∧ right i j c D δ s ∈ pairs i j c D δ S :=
  ⟨Or.inl ⟨s, hs, rfl⟩, Or.inr ⟨s, hs, rfl⟩⟩

private def high (x : R) : Column R := ⟨x, true, false⟩
private def low (y : R) : Column R := ⟨y, false, true⟩
private def anchor (i : I) (x : R) (s : ℝ) : Probe I R := ⟨i,x,true,s⟩

private noncomputable def family (D : Table I R) (i j : I) (x y : R) (c : Column R)
    (e δ : ℝ) (F S : Finset ℝ) : Set (Probe I R) :=
  anchor i x '' ((F : Set ℝ) ∪ S) ∪
  (pairs i j (high x) D e F ∪ pairs i j (high x) D (-e) F) ∪
  (pairs i j (low y) D e F ∪ pairs i j (low y) D (-e) F) ∪ pairs i j c D δ S

private def special (c : Column R) (r : R) : Prop :=
  r = c.x ∧ c.a = true ∧ c.b = true

variable {i j c} {x y : R} {e δ : ℝ} {F S : Finset ℝ}

private theorem family_finite : (family D i j x y c e δ F S).Finite :=
  (((((F.finite_toSet).union (S.finite_toSet)).image _).union
    ((pairs_finite _ _ _ _ _ _).union (pairs_finite _ _ _ _ _ _))).union
    ((pairs_finite _ _ _ _ _ _).union (pairs_finite _ _ _ _ _ _))).union
      (pairs_finite _ _ _ _ _ _)

private theorem family_roles (hij : i ≠ j) (hxy : x ≠ y) (hzx : c.x ≠ x) (hzy : c.x ≠ y)
    (hc : c.a = true ∨ c.b = true) :
    ∃ reader, Roles (family D i j x y c e δ F S) (special c) reader := by
  classical
  have roles (p : Probe I R) (hp : p ∈ family D i j x y c e δ F S) :
      (p.x = x ∧ ((p.i = i ∧ p.wr = true) ∨ (p.i = j ∧ p.wr = false))) ∨
      (p.x = y ∧ ((p.i = i ∧ p.wr = false) ∨ (p.i = j ∧ p.wr = true))) ∨
      (p.x = c.x ∧ ((p.i = i ∧ p.wr = c.a) ∨ (p.i = j ∧ p.wr = c.b))) := by
    simp only [family, pairs, Set.mem_union, Set.mem_image] at hp
    rcases hp with (((⟨_,_,rfl⟩ | ((⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) | (⟨_,_,rfl⟩ | ⟨_,_,rfl⟩))) |
      ((⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) | (⟨_,_,rfl⟩ | ⟨_,_,rfl⟩))) | (⟨_,_,rfl⟩ | ⟨_,_,rfl⟩)) <;>
      simp [left, right, anchor, high, low]
  refine ⟨fun r => if r = x then j else if r = y then i else if c.a then j else i, ?_, ?_, ?_⟩
  · intro p hp q hq hx hi
    have := roles p hp
    have := roles q hq
    grind
  · intro p hp hs hw
    have := roles p hp
    unfold special at hs
    grind
  · intro p hp hs
    have := roles p hp
    unfold special at hs
    grind

private theorem family_third (hzx : c.x ≠ x) (hzy : c.x ≠ y)
    (p : Probe I R) (hp : p ∈ family D i j x y c e δ F S) (hx : p.x = c.x) :
    ∃ s ∈ S, p = left i c δ s ∨ p = right i j c D δ s := by
  have idx {r : Column R} {d : ℝ} (hr : p ∈ pairs i j r D d F) : p.x = r.x := by
    rcases hr with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
  rcases hp with ((⟨_,_,rfl⟩ | (h | h)) | (h | h)) | (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩)
  · exact False.elim (hzx hx.symm)
  · exact False.elim (hzx (hx.symm.trans (idx h)))
  · exact False.elim (hzx (hx.symm.trans (idx h)))
  · exact False.elim (hzy (hx.symm.trans (idx h)))
  · exact False.elim (hzy (hx.symm.trans (idx h)))
  · exact ⟨s, hs, Or.inl rfl⟩
  · exact ⟨s, hs, Or.inr rfl⟩

variable {T : Set (Probe I R)} {P : R → Prop} {t : Probe I R → ℝ}

private theorem carry (h : Preserves D E T P t) (hij : i ≠ j)
    (hc : c.a = true ∨ c.b = true)
    (hδ : -1 < δ ∧ δ < 1)
    (ha : ∀ s ∈ S, anchor i x s ∈ T)
    (hp : pairs i j c D δ S ⊆ T)
    (hspecial : P c.x → ∃ K : ℝ,
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → K < |u-v|) ∧
      D.send i c.x + D.back i c.x + 1 < K ∧ D.send j c.x + D.back j c.x + 1 < K ∧
      ∀ r ∈ T, r.x = c.x → ∃ s ∈ S, r = left i c δ s ∨ r = right i j c D δ s)
    (s : ℝ) (hs : s ∈ S) :
    (0 < δ → t (anchor i x s) + mark i j c E < t (right i j c D δ s)) ∧
    (δ < 0 → t (right i j c D δ s) < t (anchor i x s) + mark i j c E) := by
  let p := left i c δ
  let q := right i j c D δ
  have hpair := pairs_mem i j c (D := D) (δ := δ) hs
  have hl : p s ∈ T := hp hpair.1
  have hr : q s ∈ T := hp hpair.2
  let v := if c.a then D.send i c.x else -D.back i c.x
  have hl' (u) : (p u).eff D = u + (v + δ) := by
    dsimp [p, left, Probe.eff, Probe.shift, v]
    ring
  have hr' (u) : (q u).eff D = u + (v + 2*δ) := by
    dsimp [q, right, mark, Probe.eff, Probe.shift, v]
    ring
  have eq : mark i j c E = (p s).shift E - (q s).shift E := rfl
  change (0 < δ → t (anchor i x s) + mark i j c E < t (q s)) ∧
    (δ < 0 → t (q s) < t (anchor i x s) + mark i j c E)
  rw [eq]
  constructor
  · intro hpos
    have hbase := h.issue _ (ha s hs) _ hl rfl (show s < s + δ by linarith)
    have hb : t (p s) + (p s).shift E ≤ t (q s) + (q s).shift E := by
      by_cases hsp : P c.x
      · obtain ⟨K, hk, hK, _, hh⟩ := hspecial hsp
        apply le_of_lt (h.pair _ hl _ hr rfl hsp ?_)
        exact isolated hk hs p q hij hl' hr' (by linarith)
          (show v + 2*δ + D.send i c.x + D.back i c.x < K + (v + δ) by linarith) hh
      · exact h.ordinary _ hl _ hr rfl hsp hc (by rw [hl', hr']; linarith)
    linarith
  · intro hneg
    have hbase := h.issue _ hl _ (ha s hs) rfl (show s + δ < s by linarith)
    have hb : t (q s) + (q s).shift E ≤ t (p s) + (p s).shift E := by
      by_cases hsp : P c.x
      · obtain ⟨K, hk, _, hK, hh⟩ := hspecial hsp
        apply le_of_lt (h.pair _ hr _ hl rfl hsp ?_)
        exact isolated hk hs q p hij.symm hr' hl' (by linarith)
          (show v + δ + D.send j c.x + D.back j c.x < K + (v + 2*δ) by linarith)
          (by
            intro r hmem hx
            obtain ⟨u, hu, hor⟩ := hh _ hmem hx
            exact ⟨u, hu, hor.symm⟩)
      · exact h.ordinary _ hr _ hl rfl hsp hc.symm (by rw [hr', hl']; linarith)
    linarith

/-- Compare either side of a mark against the low mark in column y. -/
private theorem cross {s u : ℝ}
    (h : Preserves D E T P t) (he : 0 < e)
    (hp : right i j c D e s ∈ T) (hq : right i j (low y) D (-e) u ∈ T)
    (ha : 0 < e → t (anchor i x s) + mark i j c E < t (right i j c D e s))
    (hb : -e < 0 → t (right i j (low y) D (-e) u) < t (anchor i x u) + mark i j (low y) E)
    (hlt : s + (mark i j c D - mark i j (low y) D) + 4*e < u) :
    t (anchor i x s) + (mark i j c E - mark i j (low y) E) < t (anchor i x u) := by
  have hmid := h.issue _ hp _ hq rfl (by dsimp [right]; linarith)
  linarith only [hmid, ha he, hb (neg_neg_of_pos he)]

private theorem reverse_cross {s u : ℝ}
    (h : Preserves D E T P t) (he : 0 < e)
    (hp : right i j c D (-e) s ∈ T) (hq : right i j (low y) D e u ∈ T)
    (ha : -e < 0 → t (right i j c D (-e) s) < t (anchor i x s) + mark i j c E)
    (hb : 0 < e → t (anchor i x u) + mark i j (low y) E < t (right i j (low y) D e u))
    (hlt : u + 4*e < s + (mark i j c D - mark i j (low y) D)) :
    t (anchor i x u) < t (anchor i x s) + (mark i j c E - mark i j (low y) E) := by
  have hmid := h.issue _ hq _ hp rfl (by dsimp [right]; linarith)
  linarith only [hmid, ha (neg_neg_of_pos he), hb he]

private theorem compare
    (h : Transfers D E) (hij : i ≠ j) (hxy : x ≠ y) (hzx : c.x ≠ x) (hzy : c.x ≠ y)
    (hc : c.a = true ∨ c.b = true) (hd : mark i j (high x) D ≠ mark i j (low y) D) :
    ∃ a : ℝ, 0 < a ∧
      mark i j (high x) E - mark i j (low y) E = a * (mark i j (high x) D - mark i j (low y) D) ∧
      mark i j c E - mark i j (low y) E = a * (mark i j c D - mark i j (low y) D) := by
  let K := D.send i c.x + D.back i c.x + D.send j c.x + D.back j c.x + 2
  have ki : D.send i c.x + D.back i c.x + 1 < K := by
    unfold K
    linarith [D.send_nonneg j c.x, D.back_nonneg j c.x]
  have kj : D.send j c.x + D.back j c.x + 1 < K := by
    unfold K
    linarith [D.send_nonneg i c.x, D.back_nonneg i c.x]
  have hK : 0 < K := by linarith [D.send_nonneg i c.x, D.back_nonneg i c.x]
  apply ratio (sub_ne_zero.mpr hd) hK
  intro F S hs b
  obtain ⟨e, he, he', hF, hS⟩ := margin F S
    (mark i j (high x) D - mark i j (low y) D) (mark i j c D - mark i j (low y) D)
  let δ := if b then e else -e
  let T := family D i j x y c e δ F S
  obtain ⟨reader, hroles⟩ := family_roles (D := D) (e := e) (δ := δ) (F := F) (S := S)
    hij hxy hzx hzy hc
  obtain ⟨t, ht⟩ := h T family_finite (special c) reader hroles
  have anchor_mem : ∀ s ∈ F, anchor i x s ∈ T := fun s hmem =>
    Or.inl (Or.inl (Or.inl ⟨s, Or.inl hmem, rfl⟩))
  have anchor_extra : ∀ s ∈ S, anchor i x s ∈ T := fun s hmem =>
    Or.inl (Or.inl (Or.inl ⟨s, Or.inr hmem, rfl⟩))
  have hp : pairs i j (high x) D e F ⊆ T :=
    fun _ hp => Or.inl (Or.inl (Or.inr (Or.inl hp)))
  have hn : pairs i j (high x) D (-e) F ⊆ T :=
    fun _ hp => Or.inl (Or.inl (Or.inr (Or.inr hp)))
  have lp : pairs i j (low y) D e F ⊆ T :=
    fun _ hp => Or.inl (Or.inr (Or.inl hp))
  have ln : pairs i j (low y) D (-e) F ⊆ T :=
    fun _ hp => Or.inl (Or.inr (Or.inr hp))
  have vp : pairs i j c D δ S ⊆ T := fun _ hp => Or.inr hp
  have pe : -1 < e ∧ e < 1 := by constructor <;> linarith
  have ne : -1 < -e ∧ -e < 1 := by constructor <;> linarith
  have hv : -1 < δ ∧ δ < 1 := by unfold δ; split <;> assumption
  have hi₁ := carry ht hij (Or.inl rfl) pe anchor_mem hp (fun h => (hzx h.1.symm).elim)
  have hi₂ := carry ht hij (Or.inl rfl) ne anchor_mem hn (fun h => (hzx h.1.symm).elim)
  have lo₁ := carry ht hij (Or.inr rfl) pe anchor_mem lp (fun h => (hzy h.1.symm).elim)
  have lo₂ := carry ht hij (Or.inr rfl) ne anchor_mem ln (fun h => (hzy h.1.symm).elim)
  have extra := carry ht hij hc hv anchor_extra vp
    (fun _ => ⟨K, hs, ki, kj, family_third hzx hzy⟩)
  refine ⟨fun s => t (anchor i x s), ?_, ?_, ?_⟩
  · intro s hs u hu hlt
    exact ht.issue _ (anchor_mem s hs) _ (anchor_mem u hu) rfl hlt
  · intro s h₁ u h₂
    constructor
    · intro hlt
      exact cross ht he (hp (pairs_mem _ _ _ h₁).2) (ln (pairs_mem _ _ _ h₂).2)
        (hi₁ s h₁).1 (lo₂ u h₂).2 ((hF s h₁ u h₂).1 hlt)
    · intro hlt
      exact reverse_cross ht he (hn (pairs_mem _ _ _ h₁).2) (lp (pairs_mem _ _ _ h₂).2)
        (hi₂ s h₁).2 (lo₁ u h₂).1 ((hF s h₁ u h₂).2 hlt)
  · intro s h₁ u h₂
    constructor
    · rintro rfl hlt
      exact cross ht he (vp (pairs_mem _ _ _ h₁).2) (ln (pairs_mem _ _ _ h₂).2)
        (extra s h₁).1 (lo₂ u h₂).2 ((hS s h₁ u h₂).1 hlt)
    · rintro rfl hlt
      exact reverse_cross ht he (vp (pairs_mem _ _ _ h₁).2) (lp (pairs_mem _ _ _ h₂).2)
        (extra s h₁).2 (lo₁ u h₂).1 ((hS s h₁ u h₂).2 hlt)

end Columns

open Columns in
/-- With two threads, the marks can be recovered in all columns if two
columns have positive total round trips. Other columns may have zero width. -/
public theorem Transfers.col_pair {I R : Type} {D E : Table I R} (h : Transfers D E)
    (thirdR : ∀ x y : R, ∃ z, z ≠ x ∧ z ≠ y) (i j : I) (hij : i ≠ j)
    (wide : ∃ x y, x ≠ y ∧ 0 < D.send i x + D.back i x + D.send j x + D.back j x ∧
      0 < D.send i y + D.back i y + D.send j y + D.back j y) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x,
      -E.back i x - E.send j x = a * (-D.back i x - D.send j x) + b ∧
      E.send i x - E.send j x = a * (D.send i x - D.send j x) + b ∧
      E.send i x + E.back j x = a * (D.send i x + D.back j x) + b := by
  refine calibrate_of_two (fun x => -D.back i x - D.send j x) (fun x => D.send i x - D.send j x)
    (fun x => D.send i x + D.back j x) (fun x => -E.back i x - E.send j x)
    (fun x => E.send i x - E.send j x) (fun x => E.send i x + E.back j x) thirdR ?_ ?_ ?_
  · intro x
    linarith [D.send_nonneg i x, D.back_nonneg i x, D.send_nonneg j x, D.back_nonneg j x]
  · obtain ⟨x, y, hxy, hx, hy⟩ := wide
    exact ⟨x, y, hxy, by linarith, by linarith⟩
  intro x y z hxy hzx hzy hne v v' hv
  have hc : ∃ c : Column R, c.x = z ∧ (c.a = true ∨ c.b = true) ∧
      mark i j c D = v ∧ mark i j c E = v' := by
    rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨low z, rfl, Or.inr rfl, rfl, rfl⟩
    · exact ⟨⟨z,true,true⟩, rfl, Or.inl rfl, rfl, rfl⟩
    · exact ⟨high z, rfl, Or.inl rfl, by simp [mark, high], by simp [mark, high]⟩
  obtain ⟨c, rfl, hw, rfl, rfl⟩ := hc
  have hdiff : mark i j (high x) D ≠ mark i j (low y) D := by
    simpa [mark, high, low] using hne
  obtain ⟨a, ha, h₁, h₂⟩ := Columns.compare h hij hxy hzx hzy hw hdiff
  refine ⟨a, mark i j (low y) E - a * mark i j (low y) D, ha, ?_⟩
  simp only [mark, high, low, ite_true, Bool.false_eq_true, ite_false, sub_neg_eq_add] at h₁ h₂ ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Any two threads can calibrate their write and read delays when three
columns are available. Only the source needs positive round trips. -/
public theorem Transfers.columns {I R : Type} [Nontrivial I] [Nontrivial R] {D E : Table I R}
    (h : Transfers D E) (hd : D.Positive)
    (third : ∀ i j : R, ∃ k, k ≠ i ∧ k ≠ j) : ColPairs D E := by
  intro i j hij
  obtain ⟨x, y, hxy⟩ := exists_pair_ne R
  exact h.col_pair third i j hij
    ⟨x, y, hxy, by linarith [hd i x, hd j x], by linarith [hd i y, hd j y]⟩

end PhysicalMemory.Fixed
