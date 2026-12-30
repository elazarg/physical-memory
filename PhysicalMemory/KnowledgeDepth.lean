module

public import PhysicalMemory.Knowledge
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Card

/-!
# Two records on a restricted set of plays

When two observers have records `a` and `b`, the possible pairs need not
fill a product. We characterize when one ordered pair of knowledge
operators still gives common knowledge. We also count how many iterations
of "everyone knows" can be needed when each record has a finite alphabet.
-/

@[expose] public section

namespace PhysicalMemory.Knowledge

open Relation

variable {H A B : Type} (a : H → A) (b : H → B)

/-- The observers `false` and `true` see the first and second records respectively. -/
def twoViews : Bool → H → H → Prop
  | false => fun x y => a x = a y
  | true => fun x y => b x = b y

/-- Within a connected component every first record can be paired with
every second record. Each history is an edge in the bipartite graph. -/
def Rectangular : Prop :=
  ∀ x y, Path (twoViews a b) Set.univ x y → ∃ z, a x = a z ∧ b z = b y

theorem nested_iff_rectangular :
    (∀ (φ : Formula Bool H) x,
      Holds id (twoViews a b) (.knows false (.knows true φ)) x ↔
      Holds id (twoViews a b) (.common Set.univ φ) x) ↔ Rectangular a b := by
  constructor
  · intro h x y hp
    by_contra hn
    have ok : Holds id (twoViews a b)
        (.knows false (.knows true (.fact fun z => z ≠ y))) x := by
      intro z hz w hw he
      exact hn ⟨z, hz, (show b z = b w from hw).trans (congrArg b he)⟩
    exact (h _ x).mp ok y hp rfl
  · intro rect φ x
    constructor
    · intro h y hy
      obtain ⟨z, hx, hz⟩ := rect x y hy
      exact h z hx y hz
    · intro h z hz y hy
      exact h y (.tail (.single ⟨false, trivial, hz⟩) ⟨true, trivial, hy⟩)

/-- A two-step path can be reversed in order precisely when the components
are complete bipartite. This does not require a full product of records. -/
theorem rectangular_iff_commute :
    Rectangular a b ↔
      Comp (twoViews a b false) (twoViews a b true) =
      Comp (twoViews a b true) (twoViews a b false) := by
  constructor
  · intro rect
    funext x y
    apply propext
    constructor
    · rintro ⟨z, (hx : a x = a z), (hy : b z = b y)⟩
      obtain ⟨w, hu, hv⟩ := rect y x
        (.tail (.single ⟨true, trivial, hy.symm⟩) ⟨false, trivial, hx.symm⟩)
      exact ⟨w, hv.symm, hu.symm⟩
    · rintro ⟨z, hx, hy⟩
      exact rect x y (.tail (.single ⟨true, trivial, hx⟩) ⟨false, trivial, hy⟩)
  · intro commute x y p
    induction p with
    | refl => exact ⟨x, rfl, rfl⟩
    | @tail u v _ step ih =>
      obtain ⟨z, hz, hu⟩ := ih
      obtain ⟨i, _, h⟩ := step
      cases i with
      | true => exact ⟨z, hz, hu.trans h⟩
      | false =>
        have swap : Comp (twoViews a b false) (twoViews a b true) z v := by
          rw [commute]
          exact ⟨u, hu, h⟩
        obtain ⟨w, ha, hb⟩ := swap
        exact ⟨w, hz.trans ha, hb⟩

/-- `everyone d φ` applies "both know" `d` times, starting with `φ`. -/
def everyone : ℕ → Formula Bool H → Formula Bool H
  | 0, φ => φ
  | n + 1, φ => .conj (.knows false (everyone n φ)) (.knows true (everyone n φ))

private theorem everyone_succ (d : ℕ) (φ : Formula Bool H) (x : H) :
    Holds id (twoViews a b) (everyone (d + 1) φ) x ↔
      ∀ y, a x = a y ∨ b x = b y → Holds id (twoViews a b) (everyone d φ) y := by
  simp only [everyone, Holds, twoViews]
  exact ⟨fun h y hy => hy.elim (h.1 y) (h.2 y),
    fun h => ⟨fun y hy => h y (.inl hy), fun y hy => h y (.inr hy)⟩⟩

private theorem earlier_levels (φ : Formula Bool H) (x : H) {i j : ℕ} (hij : i ≤ j)
    (hj : Holds id (twoViews a b) (everyone j φ) x) :
    Holds id (twoViews a b) (everyone i φ) x := by
  induction hij with
  | refl => exact hj
  | step _ ih => exact ih ((everyone_succ a b _ _ _).mp hj _ (.inl rfl))

/-! ## A bound from the two alphabets -/

private def labels (x : H) : Set (A ⊕ B) := {Sum.inl (a x), Sum.inr (b x)}

private theorem shared_label {x y : H} {t : A ⊕ B}
    (hx : t ∈ labels a b x) (hy : t ∈ labels a b y) : a x = a y ∨ b x = b y := by
  cases t <;> simp [labels] at hx hy
  · exact .inl (hx.symm.trans hy)
  · exact .inr (hx.symm.trans hy)

/-- Count the distinct record values along a shortest path to a counterexample.
At the first step discard a value lost by that step. It cannot occur
further down the path, since we could then take a shortcut. -/
private theorem count_labels [Fintype A] [Fintype B] (T : ℕ → H → Prop)
    (step : ∀ i x, T (i+1) x ↔ ∀ y, a x = a y ∨ b x = b y → T i y)
    (k : ℕ) (x : H) (S : Set (A ⊕ B)) (bad : ¬ T k x)
    (before : ∀ i < k, ∀ y, a x = a y → b x = b y → T i y)
    (hx : labels a b x ⊆ S)
    (hs : ∀ i < k, ∀ y, ¬ T i y → labels a b y ⊆ S) : k + 2 ≤ S.ncard := by
  induction k generalizing x S with
  | zero => simpa [labels] using Set.ncard_le_ncard hx
  | succ k ih =>
    rw [step] at bad
    push Not at bad
    obtain ⟨z, near, hz⟩ := bad
    have lost : ∃ t ∈ labels a b x, t ∉ labels a b z := by
      by_cases ha : a x = a z
      · have hb : b x ≠ b z := fun h => hz (before k (by omega) z ha h)
        exact ⟨Sum.inr (b x), by simp [labels], by simp [labels, hb]⟩
      · exact ⟨Sum.inl (a x), by simp [labels], by simp [labels, ha]⟩
    obtain ⟨t, ht, ht'⟩ := lost
    have smaller : (S \ {t}).ncard < S.ncard :=
      Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun sub => (sub (hx ht)).2 rfl⟩
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt _ smaller
    apply ih z _ hz
    · intro i hi y ha hb
      exact (step i x).mp (before (i+1) (by omega) x rfl rfl) y
        (near.imp (fun e => e.trans ha) (fun e => e.trans hb))
    · intro u hu
      exact ⟨hs k (by omega) z hz hu, fun e => ht' ((show u = t from e) ▸ hu)⟩
    · intro i hi y hy u hu
      refine ⟨hs i (by omega) y hy hu, ?_⟩
      rintro (rfl : u = t)
      exact hy ((step i x).mp (before (i+1) (by omega) x rfl rfl) y
        (shared_label a b ht hu))

/-- At each even distance on the way to a counterexample both records
must be new. This matters when the alphabets have unequal sizes. -/
private theorem even_layers (T : ℕ → H → Prop)
    (step : ∀ i x, T (i+1) x ↔ ∀ y, a x = a y ∨ b x = b y → T i y)
    (k : ℕ) (x : H) (bad : ¬ T k x) (before : ∀ i < k, T i x) :
    ∃ z : Fin (k/2 + 1) → H, Function.Injective (a ∘ z) ∧ Function.Injective (b ∘ z) ∧
      ∀ i, ¬ T (2*i.val) (z i) := by
  have layer (i : ℕ) (hi : i ≤ k) : ∃ z, ¬ T i z ∧ ∀ j < i, T j z := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨x, bad, before⟩
    | of_succ i _ ih =>
      obtain ⟨z, hz, hp⟩ := ih
      rw [step] at hz
      push Not at hz
      obtain ⟨y, hy, h⟩ := hz
      exact ⟨y, h, fun j hj => (step j z).mp (hp (j+1) (by omega)) y hy⟩
  have even (i : Fin (k/2 + 1)) := layer (2*i.val) (by omega)
  choose z hz hp using even
  have apart (i j : Fin (k/2 + 1)) (hij : i < j) :
      ¬ (a (z j) = a (z i) ∨ b (z j) = b (z i)) :=
    fun h => hz i ((step (2*i.val) (z j)).mp (hp j _ (by omega)) _ h)
  have ia : Function.Injective (a ∘ z) := by
    intro i j eq
    exact (lt_trichotomy i j).resolve_left (fun h => apart i j h (.inl eq.symm))
      |>.resolve_right (fun h => apart j i h (.inl eq))
  have ib : Function.Injective (b ∘ z) := by
    intro i j eq
    exact (lt_trichotomy i j).resolve_left (fun h => apart i j h (.inr eq.symm))
      |>.resolve_right (fun h => apart j i h (.inr eq))
  exact ⟨z, ia, ib, hz⟩

/-- At positive depth, histories with both records identical cause no
additional delay, even when the original fact distinguishes them. -/
theorem everyone_iff_common [Fintype A] [Fintype B] (d : ℕ) (hd : 0 < d)
    (bound : Fintype.card A + Fintype.card B ≤ d + 2 ∨
      2 * Fintype.card A ≤ d + 1 ∨ 2 * Fintype.card B ≤ d + 1)
    (φ : Formula Bool H) (x : H) :
    Holds id (twoViews a b) (everyone d φ) x ↔
      Holds id (twoViews a b) (.common Set.univ φ) x := by
  classical
  let T (i : ℕ) (y : H) := Holds id (twoViews a b) (everyone i φ) y
  have step : ∀ i y, T (i+1) y ↔ ∀ z, a y = a z ∨ b y = b z → T i z :=
    fun i y => everyone_succ a b i φ y
  constructor
  · intro ok y p
    by_contra bad
    have fail : ∃ i, ¬ T i x := by
      clear ok
      induction p using ReflTransGen.head_induction_on with
      | refl => exact ⟨0, bad⟩
      | @head u v edge _ ih =>
        obtain ⟨i, hi⟩ := ih
        obtain ⟨r, _, hr⟩ := edge
        refine ⟨i+1, fun h => hi ((step i u).mp h v ?_)⟩
        cases r
        · exact .inl hr
        · exact .inr hr
    let k := Nat.find fail
    have hk : ¬ T k x := Nat.find_spec fail
    have hk' : d < k := by
      by_contra! h
      exact hk (earlier_levels a b φ x h ok)
    have earlier (i : ℕ) (hi : i < k) : T i x := not_not.mp (Nat.find_min fail hi)
    have together : ∀ i < k, ∀ z, a x = a z → b x = b z → T i z := by
      intro i hi z ha hb
      cases i with
      | zero => exact (step 0 x).mp (earlier 1 (by omega)) z (.inl ha)
      | succ i =>
        apply (step i z).mpr
        intro w hw
        exact (step i x).mp (earlier _ hi) w (hw.imp ha.trans hb.trans)
    have h := count_labels a b T step k x Set.univ hk together
      (Set.subset_univ _) (fun _ _ _ _ => Set.subset_univ _)
    simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum] at h
    obtain ⟨_, ia, ib, -⟩ := even_layers a b T step k x hk earlier
    have ha := Fintype.card_le_of_injective _ ia
    have hb := Fintype.card_le_of_injective _ ib
    rw [Fintype.card_fin] at ha hb
    omega
  · clear hd bound
    induction d generalizing x with
    | zero => exact fun h => h x .refl
    | succ d ih =>
      intro h
      apply (step d x).mpr
      intro y hy
      apply ih y
      intro z p
      apply h z
      rcases hy with ha | hb
      · exact p.head ⟨false, trivial, ha⟩
      · exact p.head ⟨true, trivial, hb⟩

/-! ## A prescribed order of nesting -/

/-- One alternating sequence of individual knowledge operators. -/
def alternating : ℕ → Bool → Formula Bool H → Formula Bool H
  | 0, _, φ => φ
  | d+1, i, φ => .knows i (alternating d (!i) φ)

/-- After the first step we can test all words of the remaining length.
Repeated steps by the same reader can be combined, and we can stay put. -/
theorem alternating_succ (d : ℕ) (i : Bool) (φ : Formula Bool H) (x : H) :
    Holds id (twoViews a b) (alternating (d+1) i φ) x ↔
      ∀ y, twoViews a b i x y → Holds id (twoViews a b) (everyone d φ) y := by
  induction d generalizing i x with
  | zero => simp [alternating, everyone, Holds]
  | succ d ih =>
    rw [alternating, Holds]
    simp only [ih, everyone_succ]
    cases i <;> simp only [Bool.not_true, Bool.not_false, twoViews]
    · constructor
      · rintro h y hy z (hz | hz)
        · exact h z (hy.trans hz) z rfl
        · exact h y hy z hz
      · exact fun h y hy z hz => h y hy z (.inr hz)
    · constructor
      · rintro h y hy z (hz | hz)
        · exact h y hy z hz
        · exact h z (hy.trans hz) z rfl
      · exact fun h y hy z hz => h y hy z (.inl hz)

theorem alternating_iff_common [Fintype A] [Fintype B] (d : ℕ)
    (bound : 2 * Fintype.card A ≤ d + 2 ∨ 2 * Fintype.card B ≤ d + 1)
    (φ : Formula Bool H) (x : H) :
    Holds id (twoViews a b) (alternating (d+1) false φ) x ↔
      Holds id (twoViews a b) (.common Set.univ φ) x := by
  rw [alternating_succ]
  have full := everyone_iff_common a b (d+1) (by omega) (by omega) φ x
  constructor
  · intro hi
    have ok := hi x rfl
    rcases bound with ha | hb
    · apply full.mp
      by_contra bad
      let T (i : ℕ) (y : H) := Holds id (twoViews a b) (everyone i φ) y
      obtain ⟨z, ia, _, hz⟩ := even_layers a b T (fun i y => everyone_succ a b i φ y)
        (d+1) x bad (fun _ h => earlier_levels a b φ x (Nat.le_of_lt_succ h) ok)
      have size := Fintype.card_le_of_injective _ ia
      rw [Fintype.card_fin] at size
      have missing : a x ∉ Set.range (a ∘ z) := by
        rintro ⟨i, eq⟩
        exact hz i (earlier_levels a b φ (z i) (by omega) (hi (z i) eq.symm))
      have smaller := Fintype.card_lt_of_injective_of_notMem _ ia missing
      rw [Fintype.card_fin] at smaller
      omega
    · have pos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨b x⟩
      exact (everyone_iff_common a b d (by omega) (.inr (.inr hb)) φ x).mp ok
  · exact fun h y hy => (everyone_succ a b _ φ x).mp (full.mpr h) y (.inl hy)

/-! ## The alternating path -/

/-- Read the two columns of `(0,0), (1,0), (1,1), (2,1), …`. -/
def firstRecord {n : ℕ} (i : Fin (n + 1)) : Fin ((n + 1) / 2 + 1) :=
  ⟨(i.val + 1) / 2, by omega⟩

def secondRecord {n : ℕ} (i : Fin (n + 1)) : Fin (n / 2 + 1) :=
  ⟨i.val / 2, by omega⟩

theorem records_injective (n : ℕ) :
    Function.Injective (fun i : Fin (n + 1) => (firstRecord i, secondRecord i)) := by
  intro i j h
  have ha := congrArg (fun x => x.1.val) h
  have hb := congrArg (fun x => x.2.val) h
  simp only [firstRecord, secondRecord] at ha hb
  omega

/-- Each additional level of "everyone knows" removes just the next
history, counting back from the last history. -/
theorem alternating_depth (n d : ℕ) (i : Fin (n + 1)) :
    Holds id (twoViews firstRecord secondRecord)
      (everyone d (.fact fun j : Fin (n + 1) => j.val < n)) i ↔ i.val + d < n := by
  induction d generalizing i with
  | zero => exact Iff.rfl
  | succ d ih =>
    simp only [everyone_succ, ih, firstRecord, secondRecord, Fin.mk.injEq]
    constructor
    · intro h
      have hi := h i (.inl rfl)
      let j : Fin (n+1) := ⟨i.val + 1, by omega⟩
      have hj := h j (by dsimp [j]; omega)
      dsimp [j] at hj
      omega
    · intro h j hj
      omega

/-- Uniform across all pairs of records taking at most `m` and `n` values. -/
def SufficientDepth (m n d : ℕ) : Prop :=
  ∀ {X U V : Type} [Fintype U] [Fintype V], Fintype.card U ≤ m → Fintype.card V ≤ n →
    ∀ (u : X → U) (v : X → V) (φ : Formula Bool X) (x : X),
      Holds id (twoViews u v) (everyone d φ) x ↔
      Holds id (twoViews u v) (.common Set.univ φ) x

/-- The larger alphabet only helps up to one more value than the smaller.
The case of two singleton alphabets depends on whether a pair of records
can describe more than one history. -/
theorem least_depth {m n : ℕ} (hm : 1 < m) (hn : 0 < n) (hle : n ≤ m) :
    IsLeast {d | SufficientDepth m n d} (if n = m then 2*n - 2 else 2*n - 1) := by
  let k := if n = m then 2*n - 2 else 2*n - 1
  have hk : 0 < k := by unfold k; split <;> omega
  have upper : SufficientDepth m n k := by
    intro X U V _ _ hu hv u v φ x
    apply everyone_iff_common u v k hk _ φ x
    unfold k
    split <;> omega
  refine ⟨upper, ?_⟩
  intro d hd
  change SufficientDepth m n d at hd
  change k ≤ d
  by_contra! hdk
  have ha : Fintype.card (Fin ((k+1)/2 + 1)) ≤ m := by
    rw [Fintype.card_fin]; unfold k; split <;> omega
  have hb : Fintype.card (Fin (k/2 + 1)) ≤ n := by
    rw [Fintype.card_fin]; unfold k; split <;> omega
  let φ : Formula Bool (Fin (k+1)) := .fact fun j => j.val < k
  have start := (alternating_depth k d 0).mpr (by simpa using hdk)
  have common := (hd ha hb firstRecord secondRecord φ 0).mp start
  have stop := (upper ha hb firstRecord secondRecord φ 0).mpr common
  have contra := (alternating_depth k k 0).mp stop
  simp at contra

/-- As in `SufficientDepth`, using a single alternating word starting
with the reader who sees the first record. -/
def SufficientOrder (m n d : ℕ) : Prop :=
  ∀ {X U V : Type} [Fintype U] [Fintype V], Fintype.card U ≤ m → Fintype.card V ≤ n →
    ∀ (u : X → U) (v : X → V) (φ : Formula Bool X) (x : X),
      Holds id (twoViews u v) (alternating d false φ) x ↔
      Holds id (twoViews u v) (.common Set.univ φ) x

/-- A fixed first reader can cost one extra step. The alternating path
starts with a unique first record, so the first step must stay put. -/
theorem least_order {m n : ℕ} (hm : 1 < m) (hn : 0 < n) :
    IsLeast {d | SufficientOrder m n d} (min (2*m - 1) (2*n)) := by
  let k := min (2*m - 1) (2*n) - 1
  have hk : 0 < k := by unfold k; omega
  rw [show min (2*m - 1) (2*n) = k+1 by unfold k; omega]
  have upper : SufficientOrder m n (k+1) := by
    intro X U V _ _ hu hv u v φ x
    exact alternating_iff_common u v k (by unfold k; omega) φ x
  refine ⟨upper, ?_⟩
  intro d hd
  change SufficientOrder m n d at hd
  by_contra! hdk
  have ha : Fintype.card (Fin ((k+1)/2 + 1)) ≤ m := by
    rw [Fintype.card_fin]; unfold k; omega
  have hb : Fintype.card (Fin (k/2 + 1)) ≤ n := by
    rw [Fintype.card_fin]; unfold k; omega
  let φ : Formula Bool (Fin (k+1)) := .fact fun j => j.val < k
  have start : Holds id (twoViews firstRecord secondRecord) (alternating d false φ) 0 := by
    cases d with
    | zero => exact hk
    | succ d =>
      apply (alternating_succ _ _ _ _ _ _).mpr
      intro i hi
      have eq := congrArg Fin.val (show firstRecord (0 : Fin (k+1)) = firstRecord i from hi)
      simp only [firstRecord, Fin.val_zero] at eq
      exact (alternating_depth k d i).mpr (by omega)
  have hc := (hd ha hb firstRecord secondRecord φ 0).mp start
  have stop := (upper ha hb firstRecord secondRecord φ 0).mpr hc
  have last := (alternating_succ _ _ _ _ _ _).mp stop 0 rfl
  have contra := (alternating_depth k k 0).mp last
  simp at contra

end PhysicalMemory.Knowledge
