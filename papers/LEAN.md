# Lean formalization

`Paper.lean` lists the statements that are proved, under their manuscript labels. `Audit.lean` fails the build
if one of them uses an axiom besides `propext`, `Classical.choice` and `Quot.sound`. A successful build shows
that the proofs fit the Lean statements. Whether these say what the manuscript says is for a reader to judge,
starting with the definitions in `World.lean`, `Program.lean` and `Pattern.lean`.

```sh
lake exe cache get   # prebuilt Mathlib; skip this if Mathlib is already built
lake build
```

The toolchain is Lean 4.37.1 with Mathlib v4.37.1, and Mathlib is the only direct dependency.

## Design

- **Clocks** are open intervals of real numbers, as in the paper. After `World.lean` the proofs use only the order:
  signals keep their order, never have all arrived, and conditions with `<` survive small changes of the times.
- **Threads and chains** are given together by one finite linearly ordered type with a map to threads or chains.
  This avoids arithmetic with positions in lists.
- **A read** is specified by a relation, `Execution.Returns`, that follows the wording of the paper.
- **The pattern of an outcome** (Lemma 3.6) takes as events the operations and a finite set of moments on the lines of
  the registers, and records how they compare. This replaces the choice of $z_i$, $r^-$ and $r^+$ in the paper.
- **The geometry paper** enters the memory paper only through its main theorems. Until they are proved, results
  that need them get an explicit hypothesis and no axiom.

## Coverage of the memory paper

| Label | Printed | Status |
|---|---|---|
| `thm:main` | Theorem 1.1 | proved, also for inclusion |
| `thm:program` | Theorem 3.2 | proved, with the size of the program |
| `lem:strict`, `lem:trace` | Lemmas 3.5, 3.6 | proved |
| `cor:bits` | Corollary 4.1 | proved |
| `prop:lb` | Proposition 6.3 | proved |
| `prop:sb` | Proposition 2.2 | next |
| `prop:oneread`, `prop:atwriter`, `prop:nobound` | Propositions 4.2–4.4 | next |
| `thm:laws` with its lemmas, `cor:union`, `prop:greatest` | Section 5 | open. Cantor's theorem is `Order.iso_of_countable_dense` in Mathlib |
| `prop:independent` | Proposition 5.6 | open, six separate examples |
| `thm:ra` | Theorem 6.2 | open, short once the greatest world exists |
| `thm:tso` | Theorems 6.1, 1.2 | open. (1)⇔(2) needs no geometry |
| `prop:free`, `cor:orders` | Section 7 | open. State them for metric spaces in which any two points are joined by a shortest path |
| `prop:sphere` | Proposition 7.4 | open. The proof for discs in [COMPACT](../notes/COMPACT.md#dimension-with-35-operations) is linear algebra and avoids the citation |
| `cor:manifold`, `cor:atwriter`, `cor:incomparable` | Corollaries 1.3, 7.3, 7.5 | open, with the theorems of the geometry paper as hypotheses |
| `cor:nobound` | Corollary 7.6 | open, needs that infinitely many flat tori have different shapes |

## Existing Lean code

Searched on 27 December 2026 through web search and GitHub code search. The licences are those that GitHub reports. Only
file listings and some files were read. Nothing below has been built or copied here.

**Memory models.** Nothing found covers our statements. The x86-TSO file of
[google/anneal](https://github.com/google/anneal) (Apache-2.0) has an axiomatic model and buffer machines for two fixed
litmus tests. The release–acquire semantics in [decidability-ra](https://github.com/kobusgiovanna/decidability-ra) (Apache-2.0)
is part of an undecidability proof. [silmaril-lean](https://github.com/hiloopai/silmaril-lean) (MIT) has a general buffer
machine for x86. It is worth comparing with ours when Theorem 6.1 is stated. Our definitions are shorter than an adaptation.

**Geometry.** The pinned Mathlib has Riemannian distance and the Levi-Civita connection. A search of its sources found no
sectional curvature or Weyl tensor, no invariance of domain, and nothing on Lorentzian geometry or causality.

| Needed for the geometry paper | Candidate | Licence, Lean version |
|---|---|---|
| Invariance of domain | [scottish-book-ulam](https://github.com/mateuszrajzermath-dot/scottish-book-ulam-164-165-lean), a few small files, a local version for the ball | Apache-2.0, 4.37.0-rc2 |
| | [formal-papers](https://github.com/google-deepmind/formal-papers), `PaperLib/Topology/BorsukUlam`, injective continuous maps of a Euclidean space are open | Apache-2.0, 4.37.0 |
| Shortest geodesics (Hopf–Rinow) | [differential-geometry](https://github.com/qinz1yang/differential-geometry) | Apache-2.0, 4.36.0 |
| Pseudo-Riemannian metrics | [pseudo-riemannian](https://github.com/or4nge19/pseudo-riemannian) | Apache-2.0, 4.36.0 |
| Orders of balls | [formal-papers](https://github.com/google-deepmind/formal-papers), `PaperLib/Order/Dimension/Containment`, definitions | Apache-2.0, 4.37.0 |

No Lean proof was found of the theorems of Hawking, King, McCarthy and Malament. `formal-papers` and the other large
collections are over 1 GB, so copy the few files that are needed with their notices, and do not add these projects as dependencies.
