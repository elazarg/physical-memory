# Two core papers, one common question

What information survives when an observer can repeat **any finite experiment**
but cannot carry a clock or identify events across runs?

The [twenty-five companion manuscripts](FOLLOWUPS.md) study what changes with a
clock, fixed laboratories, regularity bounds, a spatial circle, exact
knowledge requirements or a limit on release dates. Two questions
about privacy lead to sharp bounds for finite covers of a sphere
and a classification of message costs in normed spaces. Two drafts on private simultaneous
messages ask which groups of senders need to share quantum states and
how large those states must be. Three more treat small decoding errors,
including an exceptional threshold at four laboratories and the asymptotically
optimal success rate of coherent majority voting. A single exchange
of messages leads to an algebraic criterion for exact bipartite
quantum gates and measurements. A companion on precision gives the
order of the shared size for almost every two-qubit gate as the allowed
error goes to zero. A limit of four labels for a qubit measurement
leads back to private parity and an exact cost on simple graphs. When many labs
choose the basis for one measurement, a tree of sources gives an
exact region for both classical words and quantum shares. Under
privacy the graph of permitted settings tells which switches
need an extra half bit. For a fixed stabilizer state the number of
copies needed to serve many entanglement cuts is governed by
crossings between the requested splits. Linear records lead to
the first dimension in which matrix and field representations of
$q$-matroids differ. Four drafts follow a question about qubits through equal local probabilities,
consecutive losses, pure states and the capacity of quantum storage. The guide
lists the files, the checks and the main arguments to review.

These are proposed scopes and working titles. The manuscript sources live
in the independent `overleaf/` checkout. The geometry paper is in
`geometry.tex` and is published on Hexagon as [2612.10834](https://hexagonmath.org/abs/2612.10834v1). It contains proofs of all its statements. No person has
refereed them. For spaces of the same dimension, at least two, it needs only an inclusion of
finite orders when the source is not a round sphere. The proof for a source of
constant curvature is in [cut points](../notes/CUTPOINTS.md). It uses events that
light reaches along two shortest routes, instead of windings and rotation
multiplicities. A separate note, `finite-orders.tex`, asks what finitely many
orders tell. It gives [one order of 35 events](../notes/ROUND.md) that occurs over every closed three-manifold except the round
spheres, bounds on the size of distinguishing posets, and results on distances that are not smooth. The memory paper is in `memory.tex`. It proves
the theorem on programs and patterns, the six laws with their independence, and the equivalences with x86-TSO and
single-writer release-acquire. The step to closed manifolds comes last and is the only part that uses the geometry
paper. It uses other names for the laws than the notes, listed in a comment of the source. The short labels below are for
tracking arguments while the section numbers change. They carry no claim of
formal verification.

## Spacetime as a Memory Model

**Audience.** Programming languages and concurrency.

**Proposed main result.** For two worlds in the model, every finite read
outcome possible in the first is possible in the second exactly when every
finite pattern of signal comparisons in the first occurs in the second.
The characterization by six laws then asks which collections of complete
histories can occur at all.

Start with store buffering. Ask whether the two missed writes tell us how
far apart the threads were. Build up to a program that tests a prescribed
pattern without controlling where its registers sit. This gives a reason to
care about the representation theorem before introducing all six laws.

| Working label | Argument to present | Research source | Selected checks |
|---|---|---|---|
| `mem:model` | Separate the world's arrival rules, the register rule with forwarding, and restrictions on placement. | [Experiment](../notes/README.md#the-experiment), [placement](../notes/FORWARD.md) | `forward`, `ladder` |
| `mem:patterns` | Derive a finite description of each outcome. Compile a requested reach or miss into fresh bits. Include signals that never arrive. | [Patterns](../notes/PATTERNS.md), [horizons, Theorems 1–2](../notes/HORIZONS.md#statements) | `pattern`, `horizon` |
| `mem:laws` | Pass from partial patterns to complete histories on chains up to renaming. Prove necessity, representation and independence for nonempty families. | [Laws](../notes/LAWS.md#the-laws) | `laws` |
| `mem:examples` | Choose a small pair of distinguishing programs and state exactly which observations their witnesses require. | [Table](../notes/TABLE.md), [spaces](../notes/SPACES.md) | `table`, `spaces` |
| `mem:decision` | Separate recognizing a complete order from deciding a partial pattern or a program outcome. Explain the change from a line to a plane. | [Hardness](../notes/HARDNESS.md), [at rest](../notes/COMPLETE.md) | `between`, `hardness`, `complete` |

**Review first.** The helper for a missing signal and the passage from the
finite extension laws to a world were rederived step by step by an AI reviewer in
December 2026, without finding a gap. The helper's proof uses no reply. No person has read either.
State the results for read values: writes that never land can differ in their order. Position the laws against
Lamport's axioms for interprocess communication, and the program theorem
against bounded litmus tests ([prior work](../notes/PRIOR.md#memory-models)). Cite the single-writer
release-acquire equivalence only with its motion and placement hypotheses.
The [prior work notes](../notes/PRIOR.md) flag unread work by Walker and
others. It must be read before any priority claim about echoes, which this paper can leave out.

Close with the specialization to freely moving parts. Explain what the
second paper reconstructs from the resulting orders. Keep its proof and
the full shortest-test catalogue out of the main argument.

## Recovering Closed Riemannian Manifolds from Finite Causal Orders

**Audience.** Lorentzian geometry and metric geometry.

**Proposed main result.** Let $X$ be a connected closed Riemannian manifold
with ordinary time. In the ultrastatic product, define
$(s,x) \prec (t,y)$ by $t-s>d_X(x,y)$. Require incomparable pairs to be
strictly spacelike. Write $F(X)$ for the set of finite induced orders
realizable with these conventions. The claim is

$$
F(X)=F(Y) \quad\Longleftrightarrow\quad
(X,d_X)\text{ is isometric to }(Y,\lambda d_Y)
\text{ for some }\lambda>0.
$$

Give this definition directly. A reader needs no register semantics.
The hard step is that placements for different finite sets can be unrelated,
and their margins can go to zero.

**Place among known results.** Each row keeps less information than the one above.
The classes of spacetimes differ, so state them.

| Known about the spacetime | Class | Recovered |
|---|---|---|
| Chronology on all events | Distinguishing | Conformal geometry (Hawking, King, McCarthy, Malament) |
| Chronology on a countable dense set | Globally hyperbolic | The spacetime as a topological space (Martin and Panangaden), hence with the row above its conformal geometry |
| Probabilities of finite orders of random events | Globally hyperbolic, with a finite weighted volume | Conformal geometry and the measure (Braun, Theorem 1.5). With equal finite volumes, the metric (Theorem 1.4) |
| Which finite orders occur | Ordinary time over a closed space | The spatial metric up to scale (this paper) |

The bridge from the third row to the fourth is that, for any everywhere positive
continuous density, the orders that occur are exactly those of positive
probability. **Within our class the values of the probabilities are not
needed.** This is the comparison to make. Two others would be wrong. Braun's
Theorem 1.4 does not cover our spacetimes, whose volume is infinite, and it
assumes equal volumes instead of recovering the size. Braun's data also have
no clocks, coordinates or identification of events between samples, so
their absence is not what separates the two results.
For distances, the nearest result is Le Gouic's: comparisons between distances give a compact geodesic
space up to scale, from finite subsets that are known to fill it. Our finite orders do not come with that
knowledge. The example that separates a circle from a line and the dimension of flat space were known.
See [prior work](../notes/PRIOR.md#finite-patterns).

| Working label | Role in the proof | Research source | Selected checks |
|---|---|---|---|
| `geo:local` | Recover the dimension and detect which experiments fit arbitrarily small regions. Separate constant and variable curvature. | [Closed spaces](../notes/CLOSED.md), [tides](../notes/TIDES.md), [dimension](../notes/WINDINGS.md#dimension-and-the-cost-of-a-second-route) | `closed`, `tides` |
| `geo:constant` | Exclude collapse unless the source is a round sphere: the past of one event and the future of another would cover a region around a short light ray, but the sum of the distances to their places grows across the ray. An older and longer proof marks loops and recovers rotation multiplicities. | [Cut points](../notes/CUTPOINTS.md), [windings](../notes/WINDINGS.md), [space forms](../notes/SPACEFORMS.md) | `tori`, `spaceforms` |
| `geo:limit` | Reduce the global result to keeping a countable family of strict margins positive in compatible finite placements. | [Reconstruction criterion](../notes/RECONSTRUCTION.md#one-countable-experiment-would-suffice) | Review the proof directly |
| `geo:collapse` | For a variable-curvature source, exclude shrinking to a point or a null segment and analyze the plane-wave limit. | [Collapse](../notes/COLLAPSE.md), [constant curvature](../notes/CURVATURE.md), [cone estimates](../notes/CONE_LIMITS.md) | `collapse` |
| `geo:inclusion` | Explain why inclusion suffices in equal dimensions. Show that the round sphere is an exception. | [Theorem 1 and Corollaries 2–3](../notes/COLLAPSE.md), [equator](../notes/EQUATOR.md) | `equator` |

**Review first.** Read the countable-placement argument and its quantifiers
alongside the noncollapse proof. Recheck the repaired finite construction
in [Lemma 6](../notes/COLLAPSE.md#no-two-directions-at-one-point), the
escaping apex and second magnification in the cone estimates, and the use
of time reflection. Theorems 1.1, 1.2 and 1.3 and Corollary 1.4 are
proved in Lean, in part by other arguments. The checks exercise
examples and formulas. They cannot certify these limit arguments.

The stopping point is equality of finite outcomes on this class. Time-varying
metrics, noncompact spaces and bounds on distinguishing experiment size
would require additional results.

## Lean audit

Choose the formalized subset after the statements stabilize. Keep the
manuscripts useful without a Lean installation and the build reproducible
without access to Overleaf.

1. For each paper revision under review, record its commit, printed labels,
   precise hypotheses and intended coverage. Mark each item as proved,
   dependent on an external result, experimental or outside the chosen scope.
   Track the status of its Lean counterpart separately.
2. Make [Paper.lean](../Paper.lean) the reader's entry point. Use manuscript
   order, stable labels and explicit statements. Restate definitions and
   check their agreement with the library, ideally by `rfl`. Keep the proofs
   in library modules. Split the audit into imported sections if needed.
3. Compare the declared inventory with the labels in scope. Reject an empty
   inventory, missing or duplicate labels, proof gaps and undeclared
   assumptions. Inspect transitive axioms with the expected allowlist of
   `propext`, `Classical.choice` and `Quot.sound`.
4. Have a reader compare the displayed Lean statements with the manuscript,
   especially quantifier order, strictness, dimension and motion hypotheses.
   A successful build checks proofs against their Lean statements.

The inventory for the memory paper, the dependencies and the plan are in [LEAN.md](LEAN.md). A passing
`./check.sh` reports only the executable experiments, not the Lean build.
