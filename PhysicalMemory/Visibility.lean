module

public import PhysicalMemory.Knowledge
public import PhysicalMemory.World
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic.Linarith

/-!
# Recovering the causal order from releases

For a single release, all sites are at rest, travel time is distance,
and every signal arrives. The last theorem allows several release times
in arbitrary worlds, including horizons. Register positions are free.
Replies at the deadline count. See `notes/VISIBILITY.md`.
-/

@[expose] public section

namespace PhysicalMemory.Knowledge

open Set Metric

variable {X I H : Type} [MetricSpace X]

/-- Possible register sites whose replies reach b by t. -/
def Sites (p b : X) (t : ℝ) : Set X := {m | dist p m + dist m b ≤ t}

theorem empty_sites (p b : X) (t : ℝ) : Sites p b t = ∅ ↔ t < dist p b := by
  constructor
  · intro he
    by_contra! hs
    have hp : p ∈ Sites p b t := by simpa [Sites] using hs
    rw [he] at hp
    exact hp
  · intro ht
    exact Set.eq_empty_of_forall_notMem fun m hm => ht.not_ge ((dist_triangle p m b).trans hm)

theorem sites_mono {p b c : X} {t u : ℝ} (h : t + dist b c ≤ u) :
    Sites p b t ⊆ Sites p c u := by
  intro m hm
  change dist p m + dist m b ≤ t at hm
  change dist p m + dist m c ≤ u
  linarith [dist_triangle m b c]

/-- The converse of the usual sufficient condition for containment of closed balls. -/
def BallOrder (X : Type) [MetricSpace X] : Prop :=
  ∀ (b c : X) (r u : ℝ), 0 ≤ r → closedBall b r ⊆ closedBall c u → r + dist b c ≤ u

/-- On reachable checkpoints, no extra implications between receipts. -/
def SiteOrder (X : Type) [MetricSpace X] : Prop :=
  ∀ (p b c : X) (t u : ℝ), dist p b ≤ t → Sites p b t ⊆ Sites p c u → t + dist b c ≤ u

private theorem balls_of_sites (h : SiteOrder X) : BallOrder X := by
  intro b c r u hr hsub
  have he : Sites b b (2*r) ⊆ Sites b c (r+u) := by
    intro m hm
    change dist b m + dist m b ≤ 2*r at hm
    rw [dist_comm m b] at hm
    have hmb : m ∈ closedBall b r := mem_closedBall.mpr (by rw [dist_comm]; linarith)
    have hmc := mem_closedBall.mp (hsub hmb)
    change dist b m + dist m c ≤ r + u
    linarith
  linarith [h b b c (2*r) (r+u) (by rw [dist_self]; linarith) he]

/-- Even without a geodesic, repeated small steps away from c suffice. -/
private theorem sites_of_balls (hb : BallOrder X) : SiteOrder X := by
  intro p b c t u ht hsub
  by_contra! hu
  let e := (t + dist b c - u) / 8
  have he : 0 < e := by unfold e; linarith
  have step (n : ℕ) : ∃ m ∈ Sites p b t,
      dist m b + dist b c < dist m c + 4*e ∧ n*e ≤ dist m c := by
    induction n with
    | zero =>
      exact ⟨b, by simpa [Sites] using ht, by rw [dist_self]; linarith, by simp [dist_nonneg]⟩
    | succ n ih =>
      obtain ⟨m, hm, hd, hn⟩ := ih
      have hm' : dist p m + dist m c ≤ u := hsub hm
      have slack : dist p m + dist m b + 4*e ≤ t := by unfold e at *; linarith
      let w := max (dist m c + e) (dist m b + dist b c - 2*e)
      have hnsub : ¬ closedBall m (2*e) ⊆ closedBall c w := by
        intro hs
        have hw : w < 2*e + dist m c := max_lt (by linarith) (by linarith)
        exact hw.not_ge (hb m c _ _ (by linarith) hs)
      obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp hnsub
      have hzm := mem_closedBall.mp hz
      have hzc : w < dist z c := lt_of_not_ge fun hl => hz' (mem_closedBall.mpr hl)
      obtain ⟨hl, hr⟩ := max_lt_iff.mp hzc
      refine ⟨z, ?_, ?_, ?_⟩
      · change dist p z + dist z b ≤ t
        linarith [dist_triangle p m z, dist_triangle z m b, dist_comm z m]
      · linarith [dist_triangle z m b]
      · rw [Nat.cast_succ, add_mul, one_mul]
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (u / e)
  obtain ⟨m, hm, _, hge⟩ := step n
  have hm' : dist p m + dist m c ≤ u := hsub hm
  linarith [(div_lt_iff₀ he).mp hn, dist_nonneg (x := p) (y := m)]

theorem siteOrder_iff : SiteOrder X ↔ BallOrder X := ⟨balls_of_sites, sites_of_balls⟩

/-- Channels at a finite list of sites. Each channel may carry a finite word. -/
def Channels {C : Type} (p : X) (b : I → X) (t : I → ℝ) (m : C → X) (i : I) : Set C :=
  {c | m c ∈ Sites p (b i) (t i)}

/-- One release from p, no prior information, individual and common knowledge. -/
def CausalViews (p : X) (b : I → X) (t : I → ℝ) (E : I → Setoid H) : Prop :=
  (∀ i, t i < dist p (b i) → ∀ h k, (E i).r h k) ∧
  (∀ i j, t i + dist (b i) (b j) ≤ t j → ∀ h k, (E j).r h k → (E i).r h k)

/-- Causal consistency is necessary for every choice of register sites. -/
private theorem causal_of_channels {C : Type} (p : X) (b : I → X) (t : I → ℝ)
    (m : C → X) (E : I → Setoid H) (hm : WithCoins (Channels p b t m) E) :
    CausalViews p b t E := by
  have hv := necessary _ _ hm
  constructor
  · intro i hi
    apply hv.1 i
    exact Set.eq_empty_of_forall_notMem fun c hc =>
      ((empty_sites ..).mpr hi ▸ (show m c ∈ Sites p (b i) (t i) from hc) :
        m c ∈ (∅ : Set X))
  · exact fun i j hij => hv.2 i j fun _ hc => sites_mono hij hc

/-- Reserve one site at the sender and a possible witness for each ordered
pair of distinct readers. The witnesses do not use the input set or the targets. -/
private theorem separating_sites {C : Type} [Finite C] [Finite I] (hb : BallOrder X)
    (p : X) (b : I → X) (t : I → ℝ) (g : C → I × I)
    (cover : ∀ i j, i ≠ j → ∃ c, g c = (i, j)) :
    ∃ m : Option C → X, ∀ (A : Type) [Finite A] (E : I → Setoid A),
      WithCoins (Channels p b t m) E ↔ CausalViews p b t E := by
  have sep (i j : I) : ∃ z, dist p (b i) ≤ t i → t j < t i + dist (b i) (b j) →
      z ∈ Sites p (b i) (t i) ∧ z ∉ Sites p (b j) (t j) := by
    by_cases h : Sites p (b i) (t i) ⊆ Sites p (b j) (t j)
    · exact ⟨p, fun hi hj => (hj.not_ge (siteOrder_iff.mpr hb _ _ _ _ _ hi h)).elim⟩
    obtain ⟨z, hz, hn⟩ := Set.not_subset.mp h
    exact ⟨z, fun _ _ => ⟨hz, hn⟩⟩
  choose f hf using sep
  let m : Option C → X := fun c => c.elim p fun a => f (g a).1 (g a).2
  refine ⟨m, fun A _ E => ⟨causal_of_channels p b t m E, ?_⟩⟩
  intro he
  apply (withCoins_iff _ _).mpr
  constructor
  · intro i hem
    apply he.1 i
    by_contra! hi
    have hc : none ∈ Channels p b t m i := by simpa [Channels, m, Sites] using hi
    rw [hem] at hc
    exact hc
  · intro i j hj h k heq
    rcases lt_or_ge (t i) (dist p (b i)) with hi | hi
    · exact he.1 i hi h k
    rcases lt_or_ge (t j) (t i + dist (b i) (b j)) with hu | hu
    · obtain ⟨hs, hn⟩ := hf i j hi hu
      obtain ⟨c, hc⟩ := cover i j (by rintro rfl; exact hn hs)
      have hm : m (some c) = f i j := by simp [m, hc]
      have reach : m (some c) ∈ Sites p (b i) (t i) := hm.symm ▸ hs
      have also : m (some c) ∈ Sites p (b j) (t j) := @hj (some c) reach
      exact (hn (hm ▸ also)).elim
    exact he.2 i j hu h k heq

/-- Up to one channel for the source and one per ordered pair of observers
suffice. This counts sites, not bits. Coin choices have full support. -/
theorem causal_iff [Finite H] [Finite I] (hb : BallOrder X)
    (p : X) (b : I → X) (t : I → ℝ) (E : I → Setoid H) :
    (∃ m : Option (I × I) → X, WithCoins (Channels p b t m) E) ↔
      CausalViews p b t E := by
  obtain ⟨m, hm⟩ := separating_sites hb p b t id fun i j _ => ⟨(i, j), rfl⟩
  exact ⟨fun ⟨m', h⟩ => causal_of_channels p b t m' E h, fun h => ⟨m, (hm H E).mpr h⟩⟩

/-- With the ball condition one fixed list of sites suffices for all finite
input sets and all specifications at these checkpoints. Repeated sites are allowed. -/
theorem uniform_sites [Finite I] (hb : BallOrder X) (p : X) (b : I → X) (t : I → ℝ) :
    ∃ C : Type, Finite C ∧ Nat.card C = Nat.card I * (Nat.card I - 1) + 1 ∧
      ∃ m : C → X, ∀ (A : Type) [Finite A] (E : I → Setoid A),
        WithCoins (Channels p b t m) E ↔ CausalViews p b t E := by
  classical
  let _ := Fintype.ofFinite I
  let P := Σ i : I, {j : I // j ≠ i}
  refine ⟨Option P, inferInstance, ?_, separating_sites hb p b t
    (fun c : P => (c.1, c.2.1)) (fun i j h => ⟨⟨i, j, h.symm⟩, rfl⟩)⟩
  have size (i : I) : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq]
  simp [P, Nat.card_eq_fintype_card, size]

/-- The sites can depend on the requested partitions. All readers are
external, without prior data. Arbitrarily many finite channels are allowed. -/
def OneRelease (X : Type) [MetricSpace X] : Prop :=
  ∀ (I H : Type) [Finite I] [Finite H] [Nonempty H] (p : X) (b : I → X)
    (t : I → ℝ) (E : I → Setoid H), CausalViews p b t E →
    ∃ C : Type, Finite C ∧ ∃ m : C → X, WithCoins (Channels p b t m) E

/-- Two readers and one bit detect every extra site inclusion. -/
theorem oneRelease_iff : OneRelease X ↔ BallOrder X := by
  constructor
  · intro h
    apply siteOrder_iff.mp
    intro p b c t u ht hsub
    by_contra! hu
    let pos : Bool → X := fun i => if i then c else b
    let time : Bool → ℝ := fun i => if i then u else t
    let E : Bool → Setoid Bool := fun i => Setoid.ker fun x => if i then false else x
    have admissible : CausalViews p pos time E := by
      constructor
      · rintro (_ | _) hi x y
        · exact (ht.not_gt hi).elim
        · rfl
      · rintro (_ | _) (_ | _) hij x y he
        · exact he
        · exact (hu.not_ge hij).elim
        · rfl
        · exact he
    obtain ⟨C, _, m, hm⟩ := h Bool Bool p pos time E admissible
    have seen : Channels p pos time m false ⊆ Channels p pos time m true :=
      fun _ ha => hsub ha
    have bad : false = true := (necessary _ _ hm).2 false true seen false true rfl
    contradiction
  · intro hb I H _ _ _ p b t E he
    obtain ⟨m, hm⟩ := (causal_iff hb p b t E).mpr he
    exact ⟨_, inferInstance, m, hm⟩

/-! ## A choice of release times, including in worlds with horizons -/

namespace Timed

variable {M : World} (p : M.Line) (s : M.clock p) (b : I → M.Line)
    (t : ∀ i, M.clock (b i)) (E : I → Setoid H)

def Visible {C : Type} (m : C → M.Line) (u : C → M.clock p) (i : I) : Set C :=
  {c | ∃ l : M.clock (m c), M.arr p (m c) (u c) = l ∧ M.arr (m c) (b i) l ≤ t i}

/-- A single informed source may choose any fixed finite list of launches
on its own line, at or after s. Parallel channels are allowed. -/
def Realizes : Prop :=
  ∃ C : Type, Finite C ∧ ∃ (m : C → M.Line) (u : C → M.clock p),
    (∀ c, s ≤ u c) ∧ Deterministic (Visible p b t m u) E

def Causal : Prop :=
  (∀ i, t i < M.arr p (b i) s → ∀ h k, (E i).r h k) ∧
  (∀ i j, M.arr (b i) (b j) (t i) ≤ t j → ∀ h k, (E j).r h k → (E i).r h k)

private theorem launch (i : I) :
    ∃ u : M.clock p, s ≤ u ∧ (M.arr p (b i) s ≤ t i → M.arr p (b i) u = t i) := by
  by_cases h : M.arr p (b i) s ≤ t i
  · have hn := ne_top_of_le_ne_top WithTop.coe_ne_top h
    obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.mp hn
    obtain ⟨u, hu⟩ := (M.arr_isArrival p (b i)).isUpperSet_ran
      (WithTop.coe_le_coe.mp (hl ▸ h)) ⟨s, hl.symm⟩
    refine ⟨u, le_of_not_gt fun hlt => ?_, fun _ => hu⟩
    exact (M.arr_lt hlt (by simp [hu])).not_ge (hu.symm ▸ h)
  · exact ⟨s, le_rfl, fun hi => (h hi).elim⟩

theorem realizes_iff [Finite I] [Finite H] : Realizes p s b t E ↔ Causal p s b t E := by
  constructor
  · rintro ⟨C, _, m, u, hu, W, _, f, hf⟩
    constructor
    · intro i hi h k
      apply (hf i h k).mpr
      rintro c ⟨l, hl, hc⟩
      exact (hi.not_ge ((M.arr_mono (hu c)).trans ((M.relay _ _ _ _ _ hl).trans hc))).elim
    · intro i j hij h k hj
      apply (hf i h k).mpr
      rintro c ⟨l, hl, hc⟩
      exact (hf j h k).mp hj c ⟨l, hl, (M.arr_le_of_arr_le hc _).trans hij⟩
  · intro hc
    choose u hu ht using launch p s b t
    let f (h : H) (i : I) := {k | (E i).r h k}
    refine ⟨I, inferInstance, b, u, hu, Set H, inferInstance, f, fun i h k => ⟨?_, ?_⟩⟩
    · rintro hk j ⟨l, hl, hj⟩
      have hjk : (E j).r h k := by
        rcases lt_or_ge (t j : WithTop (M.clock (b j))) (M.arr p (b j) s) with h₀ | h₀
        · exact hc.1 j h₀ h k
        have he : l = t j := WithTop.coe_injective (hl.symm.trans (ht j h₀))
        exact hc.2 j i (he ▸ hj) h k hk
      ext z
      have he := (E j).iseqv
      exact ⟨he.trans (he.symm hjk), he.trans hjk⟩
    · intro ha
      rcases lt_or_ge (t i : WithTop (M.clock (b i))) (M.arr p (b i) s) with hi | hi
      · exact hc.1 i hi h k
      have he := ha i ⟨t i, ht i hi, (M.arr_self _ _).le⟩
      have hk : k ∈ f k i := (E i).iseqv.refl _
      exact (show k ∈ f h i from he.symm ▸ hk)

end Timed
end PhysicalMemory.Knowledge
