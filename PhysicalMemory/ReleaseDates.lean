module

public import PhysicalMemory.Visibility
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One release or arbitrarily many

A single sender knows the input at zero. A channel is a launch to a
freely placed relay. The relay broadcasts immediately. Everyone is at rest
and receipt at the deadline counts. With private coins, we specify the
exact input partitions also for every pool of at most |K| readers. We use
K-tuples, allowing repetitions, so |K| must be positive. See POOLING.md.
-/

@[expose] public section

namespace PhysicalMemory.Knowledge.Release

open Set

variable {X K I H C : Type} [MetricSpace X]

/-- One channel reaches a reader but no member of an excluded pool. -/
def Witness (p b : X) (t : ℝ) (c : K → X) (u : K → ℝ) (s : ℝ) (m : X) : Prop :=
  s + dist p m + dist m b ≤ t ∧ ∀ j, u j < s + dist p m + dist m (c j)

/-- Every causally possible exclusion can be made at zero. -/
def AtZero (K : Type) (p : X) : Prop :=
  ∀ (b : X) (t : ℝ) (c : K → X) (u : K → ℝ), dist p b ≤ t →
    (∀ j, u j < t + dist b (c j)) → ∃ m, Witness p b t c u 0 m

/-- One point nearly attains the triangle upper bound for all centres
at once. Only an approximation within the closed ball is required. -/
def Extend (K X : Type) [MetricSpace X] : Prop :=
  ∀ (b : X) (c : K → X) (r ε : ℝ), 0 ≤ r → 0 < ε →
    ∃ z, dist b z ≤ r ∧ ∀ j, r + dist b (c j) - ε < dist z (c j)

def View (p : X) (b : I → X) (t : I → ℝ) (s : C → ℝ) (m : C → X) (i : I) : Set C :=
  {a | s a + dist p (m a) + dist (m a) (b i) ≤ t i}

/-- A pool sees the union of the designated channels. -/
def Seen (V : I → Set C) (g : K → I) : Set C := {a | ∃ j, a ∈ V (g j)}

/-- A pool must learn exactly the intersection of the desired relations. -/
def Pool (E : I → Setoid H) (g : K → I) : Setoid H where
  r x y := ∀ j, (E (g j)).r x y
  iseqv := ⟨fun x j => (E (g j)).refl x,
    fun h j => (E (g j)).symm (h j), fun h k j => (E (g j)).trans (h j) (k j)⟩

/-- The same code serves all pools, including individuals. -/
def Exact (K : Type) (V : I → Set C) (E : I → Setoid H) : Prop :=
  WithCoins (Seen V : (K → I) → Set C) (Pool E)

/-- At most n dates, with duplications and unused dates allowed. -/
def Within (K : Type) (p : X) (b : I → X) (t : I → ℝ) (E : I → Setoid H) (n : ℕ) : Prop :=
  ∃ (C : Type), Finite C ∧ ∃ (s : Fin n → ℝ) (d : C → Fin n) (m : C → X),
    (∀ j, 0 ≤ s j) ∧ Exact K (View p b t (s ∘ d) m) E

/-- A uniform bound over all finite tasks. Dates and sites may depend on the task. -/
def Bounded (K : Type) (p : X) : Prop :=
  ∃ n, ∀ (I H : Type) [Finite I] [Finite H] [Nonempty H]
    (b : I → X) (t : I → ℝ) (E : I → Setoid H),
    CausalViews p b t E → Within K p b t E n

/-- No site needs to know the input partitions at the time it is chosen. -/
theorem uniform [Finite K] [Finite I] {p : X} (hz : AtZero K p) (b : I → X) (t : I → ℝ) :
    ∃ m : Option (I × (K → I)) → X, ∀ (H : Type) [Finite H] (E : I → Setoid H),
      CausalViews p b t E → Exact K (View p b t (fun _ => 0) m) E := by
  classical
  have sep (i : I) (g : K → I) : ∃ z, dist p (b i) ≤ t i →
      (∀ j, t (g j) < t i + dist (b i) (b (g j))) →
        Witness p (b i) (t i) (b ∘ g) (t ∘ g) 0 z := by
    by_cases hx : dist p (b i) ≤ t i ∧ ∀ j, t (g j) < t i + dist (b i) (b (g j))
    · obtain ⟨z, h⟩ := hz (b i) (t i) (b ∘ g) (t ∘ g) hx.1 hx.2
      exact ⟨z, fun _ _ => h⟩
    · exact ⟨p, fun h h' => (hx ⟨h,h'⟩).elim⟩
  choose f hf using sep
  let m : Option (I × (K → I)) → X := fun a => a.elim p fun z => f z.1 z.2
  let V := View p b t (fun _ => 0) m
  refine ⟨m, fun H _ E hc => (withCoins_iff ..).mpr ⟨?_, ?_⟩⟩
  · intro g hg x y j
    apply hc.1
    by_contra! hr
    have ha : none ∈ Seen V g := ⟨j, by simpa [V, View, m] using hr⟩
    exact (Set.notMem_empty _ (hg ▸ ha))
  · intro g l hsub x y he j
    rcases lt_or_ge (t (g j)) (dist p (b (g j))) with hr | hr
    · exact hc.1 _ hr _ _
    by_contra hn
    have hmiss (a : K) : t (l a) < t (g j) + dist (b (g j)) (b (l a)) :=
      lt_of_not_ge fun hle => hn (hc.2 _ _ hle x y (he a))
    have h := hf (g j) l hr hmiss
    have hit : some (g j,l) ∈ Seen V g := ⟨j,h.1⟩
    obtain ⟨a, ha⟩ := hsub hit
    exact (h.2 a).not_ge ha

section Metric

variable [Finite K] [Nonempty K]

private theorem gap (f : K → ℝ) (hf : ∀ j, 0 < f j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ ≤ f j := by
  let _ := Fintype.ofFinite K
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨f i, hf i, fun j => hi j (Finset.mem_univ _)⟩

/-- No shortest paths are required. Increase all the distances in steps
of bounded length. Make the error at each step smaller than the remaining
tolerance at every centre. -/
theorem atZero_of_extend (hx : Extend K X) (p : X) : AtZero K p := by
  intro b t c u hr hu
  obtain ⟨a, ha, hg⟩ := gap (fun j => t + dist b (c j) - u j) (fun j => sub_pos.mpr (hu j))
  let e := a / 8
  have he : 0 < e := by unfold e; linarith
  obtain ⟨k⟩ := ‹Nonempty K›
  by_contra hnone
  have step (n : ℕ) : ∃ z, dist p z + dist z b ≤ t ∧
      (∀ j, dist z b + dist b (c j) < dist z (c j) + 2*e) ∧ n*e + dist b (c k) ≤ dist z (c k) := by
    induction n with
    | zero =>
      refine ⟨b, by simpa using hr, fun j => ?_, by simp⟩
      rw [dist_self]
      linarith
    | succ n ih =>
      obtain ⟨z,hz,hd,hn⟩ := ih
      have slack : dist p z + dist z b + 4*e ≤ t := by
        by_contra! h
        apply hnone
        refine ⟨z, by simpa using hz, fun j => ?_⟩
        have hh := hd j
        have hj := hg j
        unfold e at *
        linarith
      obtain ⟨d,hpos,hmin⟩ := gap
        (fun j => dist z (c j) + 2*e - (dist z b + dist b (c j)))
        (fun j => sub_pos.mpr (hd j))
      obtain ⟨w,hw,hc⟩ := hx z c (2*e) (min d e) (by linarith) (lt_min hpos he)
      have hwb : dist w b ≤ dist z b + 2*e := by
        linarith [dist_triangle w z b, dist_comm w z]
      refine ⟨w, by linarith [dist_triangle p z w], fun j => ?_, ?_⟩
      · linarith [hc j, hmin j, min_le_left d e]
      · rw [Nat.cast_succ, add_mul, one_mul]
        linarith [hc k, min_le_right d e]
  obtain ⟨n,hn⟩ := exists_nat_gt (t/e)
  obtain ⟨z,hz,_,hge⟩ := step n
  linarith [(div_lt_iff₀ he).mp hn, (show 0 ≤ dist p z from dist_nonneg), dist_triangle z b (c k)]

theorem extend_iff : Extend K X ↔ ∀ p : X, AtZero K p := by
  refine ⟨fun h => atZero_of_extend h, fun h b c r ε hr he => ?_⟩
  obtain ⟨z,hz,hj⟩ := h b b (2*r) c (fun j => 2*r + dist b (c j) - ε)
    (by rw [dist_self]; linarith) (by intro j; linarith)
  rw [dist_comm z b] at hz
  exact ⟨z, by linarith, fun j => by linarith [hj j]⟩

end Metric

/-! ## Amplification by delaying the excluded deadlines together -/

section Dates

variable (p b : X) (t : ℝ) (c : K → X) (u : K → ℝ)

private def Dates (q : ℝ) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ m, Witness p b t c (fun j => u j + q) s m}

private theorem lower (q : ℝ) : BddBelow (Dates p b t c u q) :=
  ⟨0,fun _ h => h.1⟩

/-- Moving all the excluded deadlines by q'-q moves the infimum
by at least that amount. It need not itself be a feasible date. -/
private theorem shift (hn : ¬ ∃ m, Witness p b t c u 0 m) {q q' : ℝ}
    (h0 : 0 ≤ q) (h : q ≤ q') {s : ℝ} (hs : s ∈ Dates p b t c u q') :
    sInf (Dates p b t c u q) + (q' - q) ≤ s := by
  obtain ⟨hs0, m, hm, hh⟩ := hs
  have hle : q' - q < s := by
    by_contra! hle
    exact hn ⟨m, by linarith, fun j => by linarith [hh j]⟩
  have he : s - (q' - q) ∈ Dates p b t c u q :=
    ⟨by linarith, m, by linarith, fun j => by linarith [hh j]⟩
  linarith [csInf_le (lower p b t c u q) he]

/-- The new intended reader is at a chosen landing. If it can be served
while the shifted pool is missed, that launch would serve the old reader. -/
private theorem windows [Finite K] [Nonempty K]
    (ht : dist p b ≤ t) (hu : ∀ j, u j < t + dist b (c j))
    (hn : ¬ ∃ m, Witness p b t c u 0 m) (n : ℕ) :
    ∃ (s a q : Fin n → ℝ) (m : Fin n → X),
      (∀ i, 0 ≤ s i) ∧
      (∀ i j, u j + q i < s i + dist p (m i) + dist (m i) (c j)) ∧
      (∀ i j, i < j → s i < a j) ∧
      ∀ (i : Fin n) (v : ℝ) (w : X), 0 ≤ v →
        Witness p (m i) (s i + dist p (m i)) c (fun j => u j + q i) v w →
        a i ≤ v ∧ v ≤ s i := by
  obtain ⟨r,hr,hg⟩ := gap (fun j => t + dist b (c j) - u j) (fun j => sub_pos.mpr (hu j))
  let d := r / (n+1 : ℝ)
  have hd : 0 < d := div_pos hr (by positivity)
  have hdr : (n+1 : ℝ) * d = r := mul_div_cancel₀ r (by positivity)
  let q (i : Fin n) := (i.val : ℝ) * d
  have hq (i : Fin n) : 0 ≤ q i := mul_nonneg (Nat.cast_nonneg _) hd.le
  have hqr (i : Fin n) : q i < r := by
    have hi : (i.val : ℝ) < (n:ℝ)+1 := by
      have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
      linarith
    exact (mul_lt_mul_of_pos_right hi hd).trans_eq hdr
  let a (i : Fin n) := sInf (Dates p b t c u (q i))
  have near (i : Fin n) : ∃ (s : ℝ) (z : X), 0 ≤ s ∧
      Witness p b t c (fun j => u j + q i) s z ∧ s < a i + d := by
    have hne : (Dates p b t c u (q i)).Nonempty :=
      ⟨t - dist p b, sub_nonneg.mpr ht, b, by rw [dist_self]; linarith,
        fun j => by linarith [hg j, hqr i]⟩
    obtain ⟨s,⟨hs,z,hz⟩,hsa⟩ := exists_lt_of_csInf_lt hne
      (show a i < a i + d by linarith)
    exact ⟨s,z,hs,hz,hsa⟩
  choose s m hm using near
  refine ⟨s, a, q, m, fun i => (hm i).1, fun i => (hm i).2.1.2, ?_, ?_⟩
  · intro i j hlt
    have hqij : q i + d ≤ q j := by
      have hi : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      simpa [q, add_mul] using mul_le_mul_of_nonneg_right hi hd.le
    have hle : a i + (q j - q i) ≤ a j := by
      apply le_csInf
      · exact ⟨s j, (hm j).1, m j, (hm j).2.1⟩
      · exact fun _ hs => shift p b t c u hn (hq i) (by linarith) hs
    linarith [(hm i).2.2]
  · rintro i v w hv ⟨hw,hmiss⟩
    have hmem : v ∈ Dates p b t c u (q i) := by
      refine ⟨hv, w, ?_, hmiss⟩
      linarith [(hm i).2.1.1, dist_triangle w (m i) b]
    exact ⟨csInf_le (lower ..) hmem, by linarith [dist_triangle p w (m i)]⟩

end Dates

section Amplification

/-- A concrete deterministic encoding with one bit per channel. -/
def Bits (V : I → Set C) (E : I → Setoid H) : Prop :=
  ∃ f : H → C → Bool, ∀ i h k, (E i).r h k ↔ Agree (V i) (f h) (f k)

/-- Every such encoding works for any pools, with no coins. -/
theorem Bits.exact [Finite H] {V : I → Set C} {E : I → Setoid H} (h : Bits V E)
    (K : Type) : Exact K V E := by
  obtain ⟨f,hf⟩ := h
  refine ⟨H,Bool,inferInstance,inferInstance,id,f,Function.surjective_id,?_⟩
  intro g x y
  constructor
  · intro he
    refine ⟨y,rfl,?_⟩
    rintro a ⟨j,hj⟩
    exact (hf (g j) x y).mp (he j) a hj
  · rintro ⟨z,hz,hz'⟩ j
    change z = y at hz
    subst z
    exact (hf (g j) x y).mpr fun a ha => hz' a ⟨j,ha⟩

private theorem causal_of_bits {p : X} {b : I → X} {t : I → ℝ} {s : C → ℝ} {m : C → X}
    {E : I → Setoid H} (hs : ∀ a, 0 ≤ s a) (h : Bits (View p b t s m) E) :
    CausalViews p b t E := by
  obtain ⟨f,hf⟩ := h
  constructor
  · intro i hi x y
    apply (hf i x y).mpr
    intro a ha
    change s a + dist p (m a) + dist (m a) (b i) ≤ t i at ha
    linarith [hs a, dist_triangle p (m a) (b i)]
  · intro i j hij x y he
    apply (hf i x y).mpr
    intro a ha
    apply (hf j x y).mp he a
    change s a + dist p (m a) + dist (m a) (b i) ≤ t i at ha
    change s a + dist p (m a) + dist (m a) (b j) ≤ t j
    linarith [dist_triangle (m a) (b i) (b j)]

/-- A missing channel is necessary for a single distinction even if
the sender can choose any distribution of private randomness. -/
private theorem exclude [Nonempty K] {V : I → Set C} {E : I → Setoid H} (h : Exact K V E)
    (i : I) (g : K → I) (x y : H) (hi : ¬ (E i).r x y) (hg : ∀ j, (E (g j)).r x y) :
    ∃ z ∈ V i, ∀ j, z ∉ V (g j) := by
  classical
  have hs : ¬ Seen V (fun _ : K => i) ⊆ Seen V g := by
    intro hh
    have he := (necessary _ _ h).2 _ _ hh x y hg
    exact hi (he (Classical.arbitrary K))
  obtain ⟨z,⟨_,hz⟩,hn⟩ := Set.not_subset.mp hs
  exact ⟨z,hz,fun j hj => hn ⟨j,hj⟩⟩

/-- N+1 inputs, N intended readers and N copies of the pool. A deterministic
bit at each of N dates suffices. Even with private coins and arbitrary words
every solution contains a strictly increasing list of N channel dates. -/
def Costs (K : Type) (p : X) (n : ℕ) : Prop :=
  ∃ (b : Fin n × Option K → X) (t : Fin n × Option K → ℝ)
    (E : Fin n × Option K → Setoid (Option (Fin n))),
    CausalViews p b t E ∧
    (∃ (s : Fin n → ℝ) (m : Fin n → X), (∀ i, 0 ≤ s i) ∧ Bits (View p b t s m) E) ∧
    ∀ (C : Type) [Finite C] (v : C → ℝ) (w : C → X), (∀ a, 0 ≤ v a) →
      Exact K (View p b t v w) E → ∃ d : Fin n → C, StrictMono (v ∘ d)

theorem costs [Finite K] [Nonempty K] {p : X} (h : ¬ AtZero K p) (n : ℕ) : Costs K p n := by
  classical
  unfold AtZero at h
  obtain ⟨b,h⟩ := not_forall.mp h
  obtain ⟨t,h⟩ := not_forall.mp h
  obtain ⟨c,h⟩ := not_forall.mp h
  obtain ⟨u,h⟩ := not_forall.mp h
  obtain ⟨ht,h⟩ := not_imp.mp h
  obtain ⟨hu,hn⟩ := not_imp.mp h
  obtain ⟨s,a,q,m,hs,hm,hlt,hwin⟩ := windows p b t c u ht hu hn n
  let B : Fin n × Option K → X := fun i => i.2.elim (m i.1) c
  let T : Fin n × Option K → ℝ := fun i =>
    i.2.elim (s i.1 + dist p (m i.1)) fun j => u j + q i.1
  let V := View p B T s m
  let f (x : Option (Fin n)) (i : Fin n) : Bool := decide (x = some i)
  let E (r : Fin n × Option K) : Setoid (Option (Fin n)) :=
    { r := fun x y => Agree (V r) (f x) (f y)
      iseqv := ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm,
        fun h k i hi => (h i hi).trans (k i hi)⟩ }
  have hf : Bits V E := ⟨f, fun _ _ _ => Iff.rfl⟩
  refine ⟨B,T,E,causal_of_bits hs hf,⟨s,m,hs,hf⟩,?_⟩
  intro C _ v w hv he
  have needed (i : Fin n) : ∃ z : C, a i ≤ v z ∧ v z ≤ s i := by
    have hi : ¬ (E (i,none)).r none (some i) := by
      intro hh
      have hit : i ∈ V (i,none) := by simp [V,View,B,T]
      have bad : f none i = f (some i) i := hh i hit
      simp [f] at bad
    have hg (j : K) : (E (i,some j)).r none (some i) := by
      intro l hl
      have hli : i ≠ l := by
        rintro rfl
        exact (hm i j).not_ge hl
      simp [f,hli]
    obtain ⟨z,hz,hz'⟩ := exclude he (i,none) (fun j => (i,some j)) none (some i) hi hg
    exact ⟨z,hwin i (v z) (w z) (hv z) ⟨hz,fun j => lt_of_not_ge (hz' j)⟩⟩
  choose d hd using needed
  exact ⟨d,fun i j hij => ((hd i).2.trans_lt (hlt i j hij)).trans_le (hd j).1⟩

theorem bounded_iff [Finite K] [Nonempty K] (p : X) : Bounded K p ↔ AtZero K p := by
  constructor
  · rintro ⟨n,hn⟩
    by_contra hz
    obtain ⟨b,t,E,hc,_,hneed⟩ := costs hz (n+1)
    obtain ⟨C,hC,s,d,m,hs,h⟩ := hn _ _ b t E hc
    obtain ⟨e,he⟩ := hneed C (s ∘ d) m (fun a => hs (d a)) h
    have hi : Function.Injective (d ∘ e) := fun _ _ hde => he.injective (congrArg s hde)
    have bad := Fintype.card_le_of_injective _ hi
    simp at bad
  · intro h
    refine ⟨1,fun I H _ _ _ b t E hc => ?_⟩
    obtain ⟨m, hm⟩ := uniform h b t
    exact ⟨_,inferInstance,fun _ => 0,fun _ => 0,m,fun _ => le_rfl,hm H E hc⟩

theorem bounded_iff_uniform [Finite K] [Nonempty K] (p : X) :
    Bounded K p ↔ ∀ (I : Type) [Finite I] (b : I → X) (t : I → ℝ),
      ∃ m : Option (I × (K → I)) → X, ∀ (H : Type) [Finite H] (E : I → Setoid H),
        CausalViews p b t E → Exact K (View p b t (fun _ => 0) m) E := by
  refine ⟨fun h _ _ => uniform ((bounded_iff p).mp h), fun h => ?_⟩
  refine ⟨1,fun I H _ _ _ b t E hc => ?_⟩
  obtain ⟨m, hm⟩ := h I b t
  exact ⟨_,inferInstance,fun _ => 0,fun _ => 0,m,fun _ => le_rfl,hm H E hc⟩

end Amplification

end PhysicalMemory.Knowledge.Release
