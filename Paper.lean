module

public import PhysicalMemory

/-!
# Audit of the paper statements

The entry point for comparing Lean with the manuscript "Spacetime as a Memory Model". Statements appear in
print order under their manuscript labels. The proofs are in the library. Definitions are in
`PhysicalMemory/World.lean`, `Program.lean` and `Pattern.lean`; read them first. Histories and the laws are in
`History.lean`.

Formulation:

* Threads, chains and their order. A finite set of finite sequences is given by one finite linearly
  ordered type with a map to threads or chains. Only the order within one thread or chain is used. There are
  finitely many threads, registers and chains, and some of them may be unused.
* An outcome assigns a number to every operation. Only the numbers at reads matter.
* "Never" is `⊤`. The lines of a world form a type in the lowest universe.

Every statement below must depend on no axioms besides `propext`, `Classical.choice` and `Quot.sound`.
`Audit.lean` checks this against its own list of the statements. `papers/LEAN.md` lists what is not covered yet.
-/

@[expose] public section

namespace Paper

open PhysicalMemory Bundle Metric
open scoped Manifold

/-- `eq:crownprog`, the program of the introduction with three threads and fifteen operations. All its reads can
return `1` if threads and registers move in a plane, and not if they move on a straight line. See also `crown_order`.
-/
theorem crown_program : Nat.card crownProgram.Op = 15 ∧
    Possible (World.moving (EuclideanSpace ℝ (Fin 2))) crownProgram (fun _ => 1) ∧
    ¬ Possible (World.moving ℝ) crownProgram (fun _ => 1) :=
  ⟨Crown.card_op, Crown.possible_plane, Crown.not_possible_line⟩

/-- `cor:manifold`, Theorem 1.2. `IsClosedRiemannian d X` says that `X` is a connected closed Riemannian manifold of
dimension `d`. The dimensions need not be equal, and may be zero, where the manifold is a point. The geometric part is
Theorem 1.1 of the geometry paper, `thm_main` in `PaperGeometry.lean`. -/
theorem cor_manifold {d e : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [ChartedSpace (EuclideanSpace ℝ (Fin e)) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 e) y)] (hX : IsClosedRiemannian d X)
    (hY : IsClosedRiemannian e Y) :
    (∀ (P : Program) (v : P.Op → ℕ), Possible (World.moving X) P v ↔ Possible (World.moving Y) P v) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ f : X ≃ Y, ∀ x y, dist (f x) (f y) = c * dist x y :=
  possible_iff_iff_similar hX.shortestPaths hY.shortestPaths (hX.similar_of_ordersSubset hY)

/-- `cor:incomparable`, Theorem 1.3. The dimension of the paper is `d + 1`. `UnitSphere V` is the set of the unit
vectors of `V`, with the angle between two vectors as their distance. The geometric part is Theorem 1.2 of the geometry
paper, `thm_inclusion` in `PaperGeometry.lean`. -/
theorem cor_incomparable {d : ℕ} (hd : 1 ≤ d) {X Y : Type} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (d + 1)) y)] (hX : IsClosedRiemannian (d + 1) X)
    (hY : IsClosedRiemannian (d + 1) Y)
    (h : ∀ (P : Program) (v : P.Op → ℕ), Possible (World.moving X) P v → Possible (World.moving Y) P v) :
    (∃ c : ℝ, 0 < c ∧ ∃ f : X ≃ Y, ∀ x y, dist (f x) (f y) = c * dist x y) ∨
      ∃ c : ℝ, 0 < c ∧ ∃ f : X ≃ UnitSphere (EuclideanSpace ℝ (Fin (d + 2))), ∀ x y, dist (f x) (f y) = c * dist x y :=
  similar_or_unitSphere hd hX hY ((possible_imp_iff_ordersSubset hX.shortestPaths hY.shortestPaths).1 h)

/-- The remark after `cor:incomparable`, for the sphere of dimension `d + 2`. For some other metric `g` on it all
outcomes over the round sphere are possible, and more. `metricSpaceOf g` is the distance of `g`. The geometric part is
Theorem 1.3 of the geometry paper, `thm_sphere_analytic` in `PaperGeometry.lean`. -/
theorem round_sphere {d : ℕ} :
    ∃ g : SmoothMetric (d + 2) (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1),
      haveI := connectedSpace_sphere (d := d + 2) (by omega)
      letI : MetricSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) := metricSpaceOf g
      (∀ (P : Program) (v : P.Op → ℕ), Possible (World.moving (UnitSphere (EuclideanSpace ℝ (Fin (d + 3))))) P v →
        Possible (World.moving (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1)) P v) ∧
      ∃ (P : Program) (v : P.Op → ℕ), Possible (World.moving (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1)) P v ∧
        ¬ Possible (World.moving (UnitSphere (EuclideanSpace ℝ (Fin (d + 3))))) P v :=
  exists_more_outcomes

/-- `thm:main`, Theorem 1.4. -/
theorem thm_main (M M' : World) :
    (∀ (P : Program) (v : P.Op → ℕ), Possible M P v → Possible M' P v) ↔
      ∀ Q : Pattern, Occurs Q M → Occurs Q M' :=
  possible_imp_iff_occurs_imp

/-- Section 2: the rule for reads gives every read of an execution exactly one value. -/
theorem read_value (M : World) (P : Program) (E : Execution P M) (r : P.Reg) (i : P.Op) :
    ∃! v, E.Returns r i v :=
  E.existsUnique_returns r i

/-- Section 2, on the worlds `W(X)`. `World.curves X` consists of all curves in `X` slower than signals, which need not
rest before some time and after some time. This does not change which outcomes are possible, and if `X` is compact, all
signals arrive. In general they do not: a body on a line with uniform acceleration is not reached by the signals that a
body at rest sends from a certain moment on. -/
theorem without_rest :
    (∀ (X : Type) [MetricSpace X] [Nonempty X] (P : Program) (v : P.Op → ℕ),
      Possible (World.curves X) P v ↔ Possible (World.moving X) P v) ∧
    (∀ (X : Type) [MetricSpace X] [Nonempty X] [CompactSpace X] (c c' : Curve X) (s : (Set.univ : Set ℝ)),
      (World.curves X).arr c c' s ≠ ⊤) ∧
    ∃ c c' : Curve ℝ, (∀ t, c.pos t = 0) ∧ (∀ t, c'.pos t = √(1 + t ^ 2)) ∧
      ∀ s : (Set.univ : Set ℝ), (World.curves ℝ).arr c c' s = ⊤ ↔ 0 ≤ (s : ℝ) :=
  ⟨fun _ _ _ => possible_curves_iff, fun _ _ _ _ => Curve.arrive_ne_top,
    ⟨fun _ => 0, fun s t h => by rw [dist_self]; exact abs_pos.2 (sub_ne_zero.2 h.symm)⟩, accelerated, fun _ => rfl,
    fun _ => rfl, arrive_accelerated _ fun _ => rfl⟩

/-- `prop:sb`, Proposition 2.2. `M.OnePlace` says that `arr q p ∘ arr p q` is the identity for all `p` and `q`. -/
theorem prop_sb (M : World) :
    (∀ (P : Program) (v : P.Op → ℕ), SeqConsistent P v → Possible M P v) ∧
      (¬ M.OnePlace → Possible M storeBuffering fun _ => 0) ∧
      (M.OnePlace → ∀ (P : Program) (v : P.Op → ℕ), Possible M P v → SeqConsistent P v) :=
  ⟨fun _ _ h => h.possible M, possible_storeBuffering, fun h _ _ => h.seqConsistent⟩

/-- `thm:program`, Theorem 3.2: the program tests the pattern. -/
theorem thm_program (Q : Pattern) (M : World) :
    Possible M Q.program Q.intended ↔ Occurs Q M :=
  Pattern.possible_iff_occurs

/-- `thm:program`: two operations for a pair that reaches and three for a pair that misses, only the
value `1` is written, every register is written exactly once and read at most twice. -/
theorem thm_program_size (Q : Pattern) :
    Nat.card Q.program.Op = 2 * Nat.card {x : Q.Event × Q.Event // Q.Reaches x.1 x.2} +
        3 * Nat.card {x : Q.Event × Q.Event // Q.Misses x.1 x.2} ∧
      (∀ w r a, Q.program.act w = .write r a → a = 1) ∧
      (∀ r, ∃! w, Q.program.IsWrite w r) ∧
      ∀ r, {i | Q.program.act i = .read r}.ncard ≤ 2 :=
  ⟨Pattern.card_op, fun _ _ _ => Pattern.value_eq_one, Pattern.written_once,
    Pattern.read_at_most_twice⟩

/-- Section 3, the analysis of `eq:crownprog`, in every world. If all reads return `1`, then a signal from a moment `A
k` between the first two writes of the thread `k` reaches `B k` and `B (k + 1)`, and not `B (k - 1)`, where `B k` is
between the first read and the last write. The operation `Crown.op k n` is number `n` of the thread `k`, counted from
`0`. -/
theorem crown_events (M : World) (E : Execution crownProgram M) (hE : E.Produces fun _ => 1)
    (A B : ∀ k, M.clock (E.line k)) (hA : ∀ k, E.time (Crown.op k 0) < A k ∧ A k < E.time (Crown.op k 1))
    (hB : ∀ k, E.time (Crown.op k 2) < B k ∧ B k < E.time (Crown.op k 3)) (k : Fin 3) :
    A k < B k ∧ M.arr (E.line (k - 1)) (E.line k) (A (k - 1)) < B k ∧
      B k < M.arr (E.line (k + 1)) (E.line k) (A (k + 1)) :=
  Crown.events hE hA hB k

/-- `lem:strict`, Lemma 3.3. -/
theorem lem_strict (M : World) (P : Program) (v : P.Op → ℕ) (h : Possible M P v) :
    ∃ E : Execution P M, E.Strict ∧ E.Produces v :=
  exists_strict h

/-- `lem:trace`, Lemma 3.4. -/
theorem lem_trace (M : World) (P : Program) (v : P.Op → ℕ) (h : Possible M P v) :
    ∃ Q : Pattern, Occurs Q M ∧ ∀ M' : World, Occurs Q M' → Possible M' P v :=
  exists_pattern h

/-- `cor:bits`, Corollary 4.1. -/
theorem cor_bits (M M' : World) (h : ∃ (P : Program) (v : P.Op → ℕ), Possible M P v ∧ ¬ Possible M' P v) :
    ∃ (P : Program) (v : P.Op → ℕ), Possible M P v ∧ ¬ Possible M' P v ∧
      (∀ w r a, P.act w = .write r a → a = 1) ∧
      (∀ r, ∃! w, P.IsWrite w r) ∧ ∀ r, {i | P.act i = .read r}.ncard ≤ 2 :=
  let ⟨_, _, h1, h2⟩ := h; exists_bit_program h1 h2

/-- `prop:oneread`, Proposition 4.2. The written values may be arbitrary. -/
theorem prop_oneread (M M' : World) (hM : Possible M storeBuffering fun _ => 0)
    (hM' : Possible M' storeBuffering fun _ => 0) (P : Program) (v : P.Op → ℕ)
    (hwrite : ∀ w w' r, P.IsWrite w r → P.IsWrite w' r → w = w')
    (hread : ∀ i i' r, P.act i = .read r → P.act i' = .read r → i = i') :
    Possible M P v ↔ Possible M' P v :=
  ⟨possible_of_once hwrite hread (possible_storeBuffering_iff.1 hM'),
    possible_of_once hwrite hread (possible_storeBuffering_iff.1 hM)⟩

/-- The example after `prop:oneread`. The program `twoReads` has five operations, and one register is read twice. The
outcome `1, 0, 1` is possible with two bodies at rest at distance one, and not with two lines without signals between
them, although both worlds allow store buffering. -/
theorem two_reads : Nat.card twoReads.Op = 5 ∧
    Possible (World.rest ({0, 1} : Set ℝ)) storeBuffering (fun _ => 0) ∧
    Possible (World.isolated Bool) storeBuffering (fun _ => 0) ∧
    Possible (World.rest ({0, 1} : Set ℝ)) twoReads twoReadsOutcome ∧
    ¬ Possible (World.isolated Bool) twoReads twoReadsOutcome :=
  ⟨TwoReads.card_op, possible_storeBuffering TwoReads.not_onePlace_rest,
    possible_storeBuffering TwoReads.not_onePlace_isolated, TwoReads.possible_rest, TwoReads.not_possible_isolated⟩

/-- `prop:atwriter`, Proposition 4.3, first part: Theorem 1.4 for registers at their writers. -/
theorem prop_atwriter (M M' : World) :
    (∀ (P : Program) (v : P.Op → ℕ), P.SingleWriter → PossibleAtWriter M P v → PossibleAtWriter M' P v) ↔
      ∀ Q : Pattern, Occurs Q M → Occurs Q M' :=
  possibleAtWriter_imp_iff_occurs_imp

/-- `prop:atwriter`, second part: a program tests the pattern with two operations for every pair, and every
register is written once and read once. -/
theorem prop_atwriter_program (Q : Pattern) :
    ∃ (P : Program) (v : P.Op → ℕ), P.SingleWriter ∧
      (∀ M : World, PossibleAtWriter M P v ↔ Occurs Q M) ∧
      Nat.card P.Op = 2 * (Nat.card {x : Q.Event × Q.Event // Q.Reaches x.1 x.2} +
        Nat.card {x : Q.Event × Q.Event // Q.Misses x.1 x.2}) ∧
      (∀ w r a, P.act w = .write r a → a = 1) ∧
      (∀ r, ∃! w, P.IsWrite w r) ∧ ∀ r, ∃! i, P.act i = .read r :=
  ⟨Q.programAtWriter, Q.intendedAtWriter, Pattern.singleWriter, fun _ => Pattern.possibleAtWriter_iff_occurs,
    Pattern.card_op_atWriter, fun _ _ _ => Pattern.value_eq_one_atWriter, Pattern.written_once_atWriter,
    Pattern.read_once_atWriter⟩

/-- `prop:nobound`, Proposition 4.4. -/
theorem prop_nobound (n : ℕ) : ∃ M M' : World,
    (∃ (P : Program) (v : P.Op → ℕ), Possible M P v ∧ ¬ Possible M' P v) ∧
      ∀ (P : Program) (v : P.Op → ℕ), Nat.card P.Op ≤ n → (Possible M P v ↔ Possible M' P v) :=
  exists_large_test n

/-- Section 5: every outcome possible in `M` is possible in `M'` if and only if every history that occurs in `M`
occurs in `M'`. -/
theorem hist_subset (M M' : World) :
    (∀ (P : Program) (v : P.Op → ℕ), Possible M P v → Possible M' P v) ↔ M.Hist ⊆ M'.Hist :=
  possible_imp_iff_hist_subset

/-- `thm:laws`, Theorem 5.1, which contains Lemma 5.2. -/
theorem thm_laws (𝓗 : Set History) : (∃ M : World, M.Hist = 𝓗) ↔
    𝓗.Nonempty ∧ LawOrder 𝓗 ∧ LawRestriction 𝓗 ∧ LawJointEmbedding 𝓗 ∧ LawDuplication 𝓗 ∧
      LawInterpolation 𝓗 ∧ LawUnboundedness 𝓗 :=
  exists_hist_eq_iff

/-- `lem:nofirst`, Lemma 5.3. The other chain is the chain of `c`, and `x` is the new event. -/
theorem lem_nofirst (𝓗 : Set History) (h2 : LawRestriction 𝓗) (h4 : LawDuplication 𝓗) (h5 : LawInterpolation 𝓗)
    (H : History) (hH : H ∈ 𝓗) (e c : H.Event) (hec : H.chain c ≠ H.chain e) :
    ∃ L ∈ 𝓗, ∃ (g : H.Emb L) (x : L.Event), g.Extends x ∧ L.chain x = L.chain (g c) ∧ ¬ L.lt (g e) x :=
  exists_not_reached h2 h4 h5 hH e c hec

/-- `cor:union`, Corollary 5.4. -/
theorem cor_union (𝓗 : Set History) : (∃ S : Set World, S.Nonempty ∧ ⋃ M ∈ S, M.Hist = 𝓗) ↔
    𝓗.Nonempty ∧ LawOrder 𝓗 ∧ LawRestriction 𝓗 ∧ LawDuplication 𝓗 ∧ LawInterpolation 𝓗 ∧
      LawUnboundedness 𝓗 :=
  exists_iUnion_hist_iff

/-- `prop:greatest`, Proposition 5.5. -/
theorem prop_greatest :
    ∃ M : World, (∀ H : History, H ∈ M.Hist ↔ ∀ e f g, H.lt e f → H.lt f g → H.lt e g) ∧
      ∀ (M' : World) (P : Program) (v : P.Op → ℕ), Possible M' P v → Possible M P v :=
  let ⟨M, h, h'⟩ := exists_greatest; ⟨M, fun H => by rw [h]; exact Iff.rfl, h'⟩

/-- `prop:independent`, Proposition 5.6. The laws are numbered from `0`, and no set depends on the names of
chains and events. -/
theorem prop_independent (i : Fin 6) : ∃ 𝓗 : Set History, 𝓗.Nonempty ∧ Invariant 𝓗 ∧
    ∀ j, ![LawOrder 𝓗, LawRestriction 𝓗, LawJointEmbedding 𝓗, LawDuplication 𝓗, LawInterpolation 𝓗,
      LawUnboundedness 𝓗] j ↔ j ≠ i :=
  exists_obeys_iff_ne i

/-- The set in the proof of `prop:independent` that violates law V. A finite partial order is built from single
elements by sequential and parallel composition if and only if it does not contain the order N, and the histories of
this kind obey all laws except law V. -/
theorem series_parallel :
    (∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], Composed r Set.univ ↔
      ¬ ∃ a b c d, r a c ∧ r b c ∧ r b d ∧ ¬ r a b ∧ ¬ r b a ∧ ¬ r a d ∧ ¬ r d a ∧ ¬ r c d ∧ ¬ r d c) ∧
    let 𝓗 : Set History := {H | (∀ e f g, H.lt e f → H.lt f g → H.lt e g) ∧ Composed H.lt Set.univ}
    𝓗.Nonempty ∧ LawOrder 𝓗 ∧ LawRestriction 𝓗 ∧ LawJointEmbedding 𝓗 ∧ LawDuplication 𝓗 ∧ LawUnboundedness 𝓗 ∧
      ¬ LawInterpolation 𝓗 := by
  refine ⟨fun E _ r _ => (composed_iff_nFreeOn irrefl (fun _ _ _ => _root_.trans) Set.finite_univ).trans ?_,
    composed_laws⟩
  exact ⟨fun h ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    h a trivial b trivial c trivial d trivial h1 h2 h3 h4 h5 h6 h7 h8 h9,
    fun h a _ b _ c _ d _ h1 h2 h3 h4 h5 h6 h7 h8 h9 => h ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- `thm:tso`, Theorem 6.1, and the first part of `thm:models`, Theorem 1.1. The machine is defined in
`Machine.lean`. In place of a manifold we allow any metric space in which some shortest path `γ` of positive
length begins at the point where the registers rest. -/
theorem thm_tso (P : Program) (v : P.Op → ℕ) :
    (PossibleTSO P v ↔ ∃ (M : World) (x : M.Line), ∃ E : Execution P M, (∀ r, E.regLine r = x) ∧ E.Produces v) ∧
      ∀ (X : Type) [MetricSpace X] [Nonempty X] (L : ℝ) (γ : ℝ → X), 0 < L →
        (∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, dist (γ s) (γ t) = |t - s|) →
        (PossibleTSO P v ↔ ∃ E : Execution P (World.moving X),
          (∀ r, E.regLine r = Body.atRest (γ 0)) ∧ E.Produces v) :=
  possibleTSO_iff P v

/-- `thm:ra`, Theorem 6.2, and the second part of `thm:models`, Theorem 1.1. The second statement is for the
world of `prop_greatest`. -/
theorem thm_ra (P : Program) (hP : P.SingleWriter) (v : P.Op → ℕ) :
    (RAConsistent P v ↔ ∃ M : World, PossibleAtWriter M P v) ∧
      ∀ M : World, (∀ H : History, H ∈ M.Hist ↔ ∀ e f g, H.lt e f → H.lt f g → H.lt e g) →
        (RAConsistent P v ↔ PossibleAtWriter M P v) :=
  ⟨(raConsistent_iff hP).1, fun M hM => (raConsistent_iff hP).2 M (Set.ext hM)⟩

/-- Section 6, message passing. The operations `2` and `3` are the reads. On a straight line, with everything at rest,
the first can return `1` and the second `0`. Under TSO and under release-acquire the second returns `1` if the first
does. -/
theorem message_passing :
    (∃ E : Execution messagePassing (World.moving ℝ), (∀ k, ∃ x, E.line k = Body.atRest x) ∧
      (∀ r, ∃ x, E.regLine r = Body.atRest x) ∧ E.Produces (![1, 1, 1, 0] : Fin 4 → ℕ)) ∧
    ∀ v : Fin 4 → ℕ, PossibleTSO messagePassing v ∨ RAConsistent messagePassing v → v 2 = 1 → v 3 = 1 :=
  ⟨MessagePassing.possible_line, fun _ h h2 => h.elim (MessagePassing.eq_one_of_possibleTSO · h2)
    (MessagePassing.eq_one_of_raConsistent · h2)⟩

/-- `prop:lb`, Proposition 6.3. The operations `0` and `2` are the reads. -/
theorem prop_lb (M : World) (v : Fin 4 → ℕ) (hx : v 0 = 1) (hy : v 2 = 1) :
    ¬ Possible M loadBuffering v :=
  loadBuffering_impossible M v hx hy

/-- `prop:free`, Proposition 7.1. `World.moving X` is `W(X)`, and `OccursOver X r` says that the strict order `r` is
in `F(X)`, for any metric space in which any two points are joined by a shortest path. -/
theorem prop_free {X : Type} [MetricSpace X] [Nonempty X] (hX : ShortestPaths X) (Q : Pattern) :
    Occurs Q (World.moving X) ↔ ∃ r : Q.Event → Q.Event → Prop, IsStrictOrder Q.Event r ∧ OccursOver X r ∧
      (∀ e f, Q.chain e = Q.chain f → e < f → r e f) ∧ (∀ e f, Q.Reaches e f → r e f) ∧
        ∀ e f, Q.Misses e f → ¬ r e f :=
  occurs_moving_iff hX Q

/-- The example after `prop:free`. The reads of the program of the introduction can all return `1` if and only if the
order `crown` occurs over `X`, which has six elements with `a i < b j` for `i ≠ j`. It occurs over a circle and over a
plane, and not over a straight line. The circle has the length of the shortest arc as distance. -/
theorem crown_order :
    (∀ (X : Type) [MetricSpace X] [Nonempty X], ShortestPaths X →
      (Possible (World.moving X) crownProgram (fun _ => 1) ↔ OccursOver X crown)) ∧
    OccursOver (UnitSphere (EuclideanSpace ℝ (Fin 2))) crown ∧ OccursOver (EuclideanSpace ℝ (Fin 2)) crown ∧
    ¬ OccursOver ℝ crown ∧ Possible (World.moving (UnitSphere (EuclideanSpace ℝ (Fin 2)))) crownProgram (fun _ => 1) :=
  ⟨fun _ _ _ hX => Crown.possible_iff hX, Crown.occursOver_circle, Crown.occursOver_plane, Crown.not_occursOver_line,
    Crown.possible_circle⟩

/-- `cor:orders`, Corollary 7.2. -/
theorem cor_orders {X Y : Type} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] (hX : ShortestPaths X)
    (hY : ShortestPaths Y) :
    (∀ (P : Program) (v : P.Op → ℕ), Possible (World.moving X) P v → Possible (World.moving Y) P v) ↔
      ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r :=
  possible_imp_iff_ordersSubset hX hY

/-- `prop:free` and `cor:orders` apply to complete Riemannian manifolds, by the theorem of Hopf and Rinow. The manifold
is connected, since distances are finite. -/
theorem complete_manifold {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] [IsRiemannianManifold (𝓡 d) X] [CompleteSpace X] :
    ProperSpace X ∧ ShortestPaths X :=
  ⟨properSpace_of_complete (EuclideanSpace ℝ (Fin d)), shortestPaths_of_complete (EuclideanSpace ℝ (Fin d))⟩

/-- `cor:atwriter`, Corollary 7.3. In the last line every register is on the line of its writer. -/
theorem cor_atwriter {d e : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [ChartedSpace (EuclideanSpace ℝ (Fin e)) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 e) y)] (hX : IsClosedRiemannian d X)
    (hY : IsClosedRiemannian e Y)
    (hXY : ¬ ∃ c : ℝ, 0 < c ∧ ∃ f : X ≃ Y, ∀ x y, dist (f x) (f y) = c * dist x y) :
    ∃ (P : Program) (v : P.Op → ℕ), P.SingleWriter ∧ (∀ w r a, P.act w = .write r a → a = 1) ∧
      (∀ r, ∃! w, P.IsWrite w r) ∧ (∀ r, ∃! i, P.act i = .read r) ∧
      ¬ (PossibleAtWriter (World.moving X) P v ↔ PossibleAtWriter (World.moving Y) P v) :=
  exists_atWriter_of_not_similar hX.shortestPaths hY.shortestPaths (hX.similar_of_ordersSubset hY) hXY

/-- `cor:atwriter`, the last sentence. The dimension of the paper is `d + 1`. -/
theorem cor_atwriter_inclusion {d : ℕ} (hd : 1 ≤ d) {X Y : Type} [MetricSpace X] [MetricSpace Y] [Nonempty X]
    [Nonempty Y] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (d + 1)) y)] (hX : IsClosedRiemannian (d + 1) X)
    (hY : IsClosedRiemannian (d + 1) Y)
    (hXY : ¬ ∃ c : ℝ, 0 < c ∧ ∃ f : X ≃ Y, ∀ x y, dist (f x) (f y) = c * dist x y)
    (hS : ¬ ∃ c : ℝ, 0 < c ∧ ∃ f : X ≃ UnitSphere (EuclideanSpace ℝ (Fin (d + 2))),
      ∀ x y, dist (f x) (f y) = c * dist x y) :
    ∃ (P : Program) (v : P.Op → ℕ), P.SingleWriter ∧ (∀ w r a, P.act w = .write r a → a = 1) ∧
      (∀ r, ∃! w, P.IsWrite w r) ∧ (∀ r, ∃! i, P.act i = .read r) ∧
      PossibleAtWriter (World.moving X) P v ∧ ¬ PossibleAtWriter (World.moving Y) P v :=
  exists_atWriter_of_not_ordersSubset hX.shortestPaths hY.shortestPaths
    fun h => (similar_or_unitSphere hd hX hY h).elim hXY hS

/-- `prop:sphere`, Proposition 7.4. The program `spherePlane` has 38 operations. The outcome is possible on the sphere
of every radius with everything at rest, and it is not possible in the plane. -/
theorem prop_sphere : Nat.card spherePlane.Op = 38 ∧
    (∀ R, ∃ E : Execution spherePlane (World.moving (RoundSphere R)), (∀ k, ∃ x, E.line k = Body.atRest x) ∧
      (∀ r, ∃ x, E.regLine r = Body.atRest x) ∧ E.Produces spherePlaneOutcome) ∧
    ¬ Possible (World.moving (EuclideanSpace ℝ (Fin 2))) spherePlane spherePlaneOutcome :=
  ⟨card_spherePlane, SpherePlane.possible_sphere, SpherePlane.not_possible_plane⟩

/-- The order in the proof of `prop:sphere`, in every dimension. -/
theorem subsets_euclidean {d : ℕ} (hd : 0 < d) : ¬ OccursOver (EuclideanSpace ℝ (Fin d))
    fun S T : {S : Finset (Fin (d + 2)) // S.Nonempty ∧ S ≠ Finset.univ} => S.1 ⊂ T.1 :=
  not_occursOver_euclidean hd

/-- `cor:nobound`, Corollary 7.5. `FlatTorus a` is the product of circles of the lengths `1` and `a` with its flat
metric. Both tori are closed Riemannian manifolds of dimension two with this distance. -/
theorem cor_nobound (n : ℕ) : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (FlatTorus a))
      (_ : RiemannianBundle (fun x : FlatTorus a => TangentSpace (𝓡 2) x)), IsClosedRiemannian 2 (FlatTorus a)) ∧
    (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (FlatTorus b))
      (_ : RiemannianBundle (fun x : FlatTorus b => TangentSpace (𝓡 2) x)), IsClosedRiemannian 2 (FlatTorus b)) ∧
    (¬ ∃ c : ℝ, 0 < c ∧ ∃ f : FlatTorus a ≃ FlatTorus b, ∀ x y, dist (f x) (f y) = c * dist x y) ∧
    ∀ (P : Program) (v : P.Op → ℕ), Nat.card P.Op ≤ n →
      (Possible (World.moving (FlatTorus a)) P v ↔ Possible (World.moving (FlatTorus b)) P v) :=
  exists_closed_tori n

end Paper
