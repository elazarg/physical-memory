module

public import PhysicalMemory.Probes
public import PhysicalMemory.Ratio
public import PhysicalMemory.TableGlue
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Finite

/-!
# Comparing rows at two registers

Give each register a writer and a reader. The writers mark points on
their register clocks. A thread comparing two such points can express a
strict bound on the difference of its shifts. We use the filter of finite
samples to collect all the required probes before transferring the program.
-/

@[expose] public section

noncomputable section

namespace PhysicalMemory.Fixed

open Filter

variable {I R : Type} {D E : Table I R}

namespace Rows

private def shift (D : Table I R) (W : I → R → Bool) (i : I) (x : R) : ℝ :=
  if W i x then D.send i x else -D.back i x

/-- An operation whose effective time is t. -/
private def mark (D : Table I R) (W : I → R → Bool) (i : I) (x : R) (t : ℝ) : Probe I R :=
  ⟨i, x, W i x, t - shift D W i x⟩

private def valid (W : I → R → Bool) (S : Finset (Probe I R)) : Set (Probe I R) :=
  {p | p ∈ S ∧ p.wr = W p.i p.x}

private theorem sample (D : Table I R) (W : I → R → Bool) (i : I) (x : R) (t : ℝ) :
    ∀ᶠ S : Finset (Probe I R) in atTop, mark D W i x t ∈ valid W S := by
  filter_upwards [eventually_ge_atTop ({mark D W i x t} : Finset (Probe I R))] with S h
  exact ⟨h (by simp), rfl⟩

private theorem roles (W : I → R → Bool) (reader : R → I)
    (hr : ∀ z, W (reader z) z = false) (S : Finset (Probe I R)) :
    Roles (valid W S) (fun _ => False) reader where
  fixed p hp q hq hx hi := by rw [hp.2, hq.2, hx, hi]
  observer p hp _ h he := by rw [hp.2, he, hr] at h; contradiction
  writes _ _ h := h.elim

private def clock (D E : Table I R) (W : I → R → Bool) (f : Probe I R → ℝ)
    (i : I) (x : R) (t : ℝ) : ℝ :=
  f (mark D W i x t) + shift E W i x

private theorem effective (D : Table I R) (W : I → R → Bool) (i : I) (x : R) (t : ℝ) :
    (mark D W i x t).eff D = t := sub_add_cancel _ _

private theorem mono (D E : Table I R) (W : I → R → Bool) {j : I} {y : R}
    (hy : W j y = true) (s t : ℝ) :
    ∀ᶠ S : Finset (Probe I R) in atTop, ∀ f, Preserves D E (valid W S) (fun _ => False) f →
      s < t → clock D E W f j y s < clock D E W f j y t := by
  filter_upwards [sample D W j y s, sample D W j y t] with S hs ht f hf h
  exact hf.land _ hs _ ht rfl id hy hy (by rw [effective, effective]; exact h)

/-- Follow a marker at y through two operations on thread l to a marker
at x. Even if both operations are reads, both comparisons are with writes.
The strict order within the thread gives a strict conclusion. -/
private theorem leg (D E : Table I R) (W : I → R → Bool) {i j : I} {x y : R}
    (hx : W i x = true) (hy : W j y = true) (l : I) (s t : ℝ)
    (hst : s + (shift D W l x - shift D W l y) < t) :
    ∀ᶠ S : Finset (Probe I R) in atTop, ∀ f, Preserves D E (valid W S) (fun _ => False) f →
      clock D E W f j y s + (shift E W l x - shift E W l y) < clock D E W f i x t := by
  obtain ⟨a, ha, ha'⟩ := exists_between (show s - shift D W l y < t - shift D W l x by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_between ha'
  let u := a + shift D W l y
  let v := b + shift D W l x
  filter_upwards [sample D W j y s, sample D W l y u, sample D W l x v, sample D W i x t]
    with S hs hu hv ht f hf
  have h₁ : clock D E W f j y s ≤ clock D E W f l y u :=
    hf.ordinary _ hs _ hu rfl id (.inl hy) (by rw [effective, effective]; unfold u; linarith)
  have h₂ := hf.issue _ hu _ hv rfl (by
    change u - shift D W l y < v - shift D W l x
    unfold u v
    linarith)
  have h₃ : clock D E W f l x v ≤ clock D E W f i x t :=
    hf.ordinary _ hv _ ht rfl id (.inr hx) (by rw [effective, effective]; unfold v; linarith)
  unfold clock at h₁ h₃ ⊢
  linarith

private def travel (D : Table I R) (W : I → R → Bool) (x y : R) (l : I) : ℝ :=
  shift D W l x - shift D W l y

/-- Compose two legs, using a write at x between the two effective times. -/
private theorem compare (D E : Table I R) (W : I → R → Bool) {i j : I} {x y : R}
    (hx : W i x = true) (hy : W j y = true) (l m : I) (s t : ℝ) :
    ∀ᶠ S : Finset (Probe I R) in atTop, ∀ f, Preserves D E (valid W S) (fun _ => False) f →
      s + travel D W x y l < t + travel D W x y m →
      clock D E W f j y s + travel E W x y l < clock D E W f j y t + travel E W x y m := by
  by_cases h : s + travel D W x y l < t + travel D W x y m
  · obtain ⟨u, hu, hu'⟩ := exists_between h
    unfold travel at hu hu' ⊢
    filter_upwards [leg D E W hx hy l s u hu, leg D E W hy hx m u t (by linarith)] with S hs ht f hf _
    linarith [hs f hf, ht f hf]
  · exact Eventually.of_forall fun _ _ _ h' => (h h').elim

private theorem both (D E : Table I R) (W : I → R → Bool) {i j : I} {x y : R}
    (hx : W i x = true) (hy : W j y = true) (l : I) (s t : ℝ) :
    ∀ᶠ S : Finset (Probe I R) in atTop, ∀ f, Preserves D E (valid W S) (fun _ => False) f →
      let g := clock D E W f j y
      let d := travel D W x y l - travel D W x y j
      let d' := travel E W x y l - travel E W x y j
      (s+d < t → g s+d' < g t) ∧ (t < s+d → g t < g s+d') := by
  filter_upwards [compare D E W hx hy l j s t, compare D E W hx hy j l t s] with S hs ht f hf
  dsimp only
  constructor
  · intro h
    linarith [hs f hf (by linarith)]
  · intro h
    linarith [ht f hf (by linarith)]

private theorem triple (h : Transfers D E) (W : I → R → Bool) (reader : R → I)
    (hr : ∀ z, W (reader z) z = false) {i j : I} {x y : R}
    (hx : W i x = true) (hy : W j y = true) (k : I)
    (hne : travel D W x y i ≠ travel D W x y j) :
    ∃ a b : ℝ, 0 < a ∧ travel E W x y i = a * travel D W x y i + b ∧
      travel E W x y j = a * travel D W x y j + b ∧
      travel E W x y k = a * travel D W x y k + b := by
  suffices hh : ∃ a : ℝ, 0 < a ∧
      travel E W x y i - travel E W x y j = a * (travel D W x y i - travel D W x y j) ∧
      travel E W x y k - travel E W x y j = a * (travel D W x y k - travel D W x y j) by
    obtain ⟨a, ha, h₁, h₂⟩ := hh
    exact ⟨a, travel E W x y j - a * travel D W x y j, ha, by linarith, by linarith, by linarith⟩
  apply ratio (sub_ne_zero.mpr hne) (zero_lt_one' ℝ)
  intro F T _ _
  classical
  have queries : ∀ᶠ S : Finset (Probe I R) in atTop, ∀ s ∈ F ∪ T, ∀ t ∈ F, ∀ f,
      Preserves D E (valid W S) (fun _ => False) f →
      let g := clock D E W f j y
      (s < t → g s < g t) ∧ (∀ l ∈ ({i, k} : Finset I),
        let d := travel D W x y l - travel D W x y j
        let d' := travel E W x y l - travel E W x y j
        (s+d < t → g s+d' < g t) ∧ (t < s+d → g t < g s+d')) := by
    refine (eventually_all_finset _).2 fun s _ => (eventually_all_finset _).2 fun t _ => ?_
    filter_upwards [mono D E W hy s t, both D E W hx hy i s t, both D E W hx hy k s t]
      with S hm hi hk f hf
    refine ⟨hm f hf, fun l hl => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    exacts [hi f hf, hk f hf]
  obtain ⟨S, hS⟩ := queries.exists
  have hfin : (valid W S).Finite := S.finite_toSet.subset fun _ hp => hp.1
  obtain ⟨f, hf⟩ := h _ hfin _ _ (roles W reader hr S)
  refine ⟨clock D E W f j y, ?_, ?_, ?_⟩
  · intro s hs t ht
    exact (hS s (Finset.mem_union_left _ hs) t ht f hf).1
  · intro s hs t ht
    exact (hS s (Finset.mem_union_left _ hs) t ht f hf).2 i (by simp)
  · intro s hs t ht
    have hw := (hS s (Finset.mem_union_right _ hs) t ht f hf).2 k (by simp)
    exact ⟨fun _ => hw.1, fun _ => hw.2⟩

end Rows

open Rows

/-- For a pair of registers, two rows with positive total round trips
suffice. Use i to write x and read y, j to read x and write y, and choose
both roles of k to select its mark. The remaining rows may have zero width. -/
theorem Transfers.row_pair (h : Transfers D E)
    (thirdI : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j) (x y : R) (hxy : x ≠ y)
    (wide : ∃ i j, i ≠ j ∧ 0 < D.send i x + D.back i x + D.send i y + D.back i y ∧
      0 < D.send j x + D.back j x + D.send j y + D.back j y) :
    ∃ a b : ℝ, 0 < a ∧ ∀ i,
      -E.back i x - E.send i y = a * (-D.back i x - D.send i y) + b ∧
      E.send i x - E.send i y = a * (D.send i x - D.send i y) + b ∧
      E.send i x + E.back i y = a * (D.send i x + D.back i y) + b := by
  classical
  refine calibrate_of_two (fun i => -D.back i x - D.send i y) (fun i => D.send i x - D.send i y)
    (fun i => D.send i x + D.back i y) (fun i => -E.back i x - E.send i y)
    (fun i => E.send i x - E.send i y) (fun i => E.send i x + E.back i y) thirdI ?_ ?_ ?_
  · intro i
    linarith [D.send_nonneg i x, D.back_nonneg i x, D.send_nonneg i y, D.back_nonneg i y]
  · obtain ⟨i, j, hij, hi, hj⟩ := wide
    exact ⟨i, j, hij, by linarith, by linarith⟩
  intro i j k hij hki hkj hne v v' hv
  let value (T : Table I R) (p q : Bool) :=
    (if p then T.send k x else -T.back k x) - (if q then T.send k y else -T.back k y)
  have choice : ∃ p q, value D p q = v ∧ value E p q = v' := by
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨false, true, rfl, rfl⟩
    · exact ⟨true, true, rfl, rfl⟩
    · exact ⟨true, false, by simp [value], by simp [value]⟩
  obtain ⟨p, q, hp, hp'⟩ := choice
  let W (l : I) (z : R) : Bool :=
    if z = x then (if l = i then true else if l = j then false else p)
    else (if l = i then false else if l = j then true else q)
  let reader (z : R) := if z = x then j else i
  have hr (z) : W (reader z) z = false := by
    by_cases hz : z = x <;> simp [W, reader, hz, hij.symm]
  have hx : W i x = true := by simp [W]
  have hy : W j y = true := by simp [W, hxy.symm, hij.symm]
  have hi (T : Table I R) : travel T W x y i = T.send i x + T.back i y := by
    simp [travel, shift, W, hxy.symm]
  have hj (T : Table I R) : travel T W x y j = -T.back j x - T.send j y := by
    simp [travel, shift, W, hxy.symm, hij.symm]
  have hk (T : Table I R) : travel T W x y k = value T p q := by
    simp [travel, shift, W, hxy.symm, hki, hkj, value]
  have ha := triple h W reader hr hx hy k (by rwa [hi, hj])
  rwa [hi, hj, hk, hi, hj, hk, hp, hp'] at ha

/-- Positive round trips allow calibration for every pair of registers. -/
theorem Transfers.rows [Nontrivial I] [Nontrivial R] (h : Transfers D E)
    (hd : D.Positive) (third : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j) : RowPairs D E := by
  intro x y hxy
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  exact h.row_pair third x y hxy
    ⟨i, j, hij, by linarith [hd i x, hd i y], by linarith [hd j x, hd j y]⟩

end PhysicalMemory.Fixed
