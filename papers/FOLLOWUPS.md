# Six companion manuscripts

These working drafts develop the [research directions](../notes/DIRECTIONS.md).
The [original program and geometry papers](README.md) give the two
starting points. The six new papers can be read separately. Each one
specifies which experiments can change between runs.

For the knowledge question start with the three readers in `visibility.tex`.
The quantum comparison in `knowledge.tex` keeps the apparatus fixed. For
the inverse problem start with Theorems 1.1–1.3 in `four-ticks.tex`. For
the strongest failure of dimension recovery with ordinary time start with
Theorem 1.1 in `regularity.tex`.

The file names refer to the independent `overleaf/` checkout. The numbers
below refer to the drafts of December 30, 2026. Bylines are open. OpenAI
Codex prepared the drafts and worked on the arguments. Claude Opus 5.6
reviewed the mathematics, with further contributions credited in each
paper. This was AI review. The drafts still need independent mathematical
review and a priority check.

## Knowledge

### Knowledge at a deadline · `visibility.tex`

* The sender, readers and relays stay still for the scheduling problem.
  Every signal arrives. The readers and deadlines are given, and the
  sender can choose relay positions and release dates. A public schedule
  has to serve all inputs. Each reader must retain exactly the specified
  possibilities, including ignorance. Pooling records is a separate
  requirement.
* Theorem 3.3 minimizes the number of release dates on geodesic spaces
  using a greedy rule. Theorem 4.1 gives a converse among proper spaces
  for a single deterministic bit. Theorem 4.2 gives a set cover
  reduction for finite metrics. Proposition 5.2 gives a different
  criterion with private coins and only individual observers.
* Theorem 5.1 characterizes the spaces where one release with private
  coins suffices for every causal family of individual partitions.
  For $n$ readers one list of at most $n(n-1)+1$ sites works even when
  the input set and the desired partitions are chosen afterwards.
* Sections 6–7 separate choosing the order of the readers from placing
  registers carrying unchanged bits. Theorem 8.2 compares worlds with
  the freedom to choose all lines and dates anew. With fresh slots and
  all bit assignments, exact replay distinguishes the same worlds as
  ordinary read values. A slot cannot be skipped or moved during play.
  Section 9 treats nesting and restrictions on the possible assignments.

[Knowledge and replay](../notes/KNOWLEDGE.md) ·
[Channel tests](../notes/DISCLOSURE.md) ·
[Visibility](../notes/VISIBILITY.md) ·
[Release dates](../notes/RELEASES.md) ·
[Private bits](../notes/PRIVATE-BITS.md)

### Exact knowledge from simultaneous messages with classical and quantum sources · `knowledge.tex`

* The senders cannot communicate once they have their inputs. External
  readers see fixed subsets of the classical words. Theorems 3.1 and 4.1
  give the same criterion for input partitions with independent classical
  sources and finite-dimensional quantum sources of the same incidences,
  allowing arbitrarily long finite words.
* In Section 5 the inputs are bits of even sum. One reader must learn
  exactly the parity of half that sum. Each reader missing one word must
  still consider every input possible. The omission readers are tested
  separately. Theorem 5.1 gives $2n-1$ bits with shared randomness on
  any connected network. Entangled pairs give the same cost. A common
  quantum source gives $n$ bits. Theorem 5.5 distinguishes two networks
  of five senders with maximum source size three. Their costs are eight
  and nine bits at the same sites and deadline.

[Source graph](../notes/SENDERS.md) ·
[Word lengths](../notes/KNOWLEDGE-COST.md) ·
[Joining sources and the lower bound](../notes/SOURCE-SIZE.md)

## Recovering geometry

### Four ticks of a clock determine the scale of a closed Riemannian manifold · `four-ticks.tex`

* One stationary thread executes four instructions at a fixed positive
  spacing. The remaining operations, motions and dates are unrestricted
  within the model. The data are all possible read values. In dimension
  at least two Theorems 1.1–1.2 give isometry and a round obstruction
  with only three timed instructions. There is no bound of four on
  the size of a program.
* Theorem 1.3 concerns a possibility oracle and a round radius in
  $[1,2]$ of known spatial dimension. Locating it within an interval
  of length $2^{-b}$ takes $b+1$ questions at unit spacing, even
  allowing arbitrary positive algebraic spacings. Exact real spacings
  allow $b$. Section 6 separates the number of questions from the
  number of operations and the number of available settings.

[One clock](../notes/ONE-CLOCK.md) ·
[Four timed operations](../notes/FOUR-TICKS.md) ·
[Query and program costs](../notes/TICK-COST.md)

### A regularity threshold for recovering dimension from finite causal orders · `regularity.tex`

* Each experiment places its events freely. Comparisons are timelike
  and incomparabilities spacelike. On closed manifolds with ordinary
  time, inclusion of finite orders forces the dimension inequality if
  the target metric is $C^{1,1}$. With continuous metrics one can still
  separate dimensions one, two and at least three.
* In dimension at least three, for any fixed $0<\alpha<1$ one can
  perturb any smooth metric arbitrarily little in $C^{1,\alpha}$ so
  that every finite order occurs. The perturbation can be smooth away
  from a single point and twice differentiable there. Theorems 1.1–1.2
  separate this result from the corresponding questions for changing
  metrics under uniform bounds.

[Regularity estimates](../notes/REGULARITY.md) ·
[Earlier construction](../notes/ONEPOINT.md) ·
[Reconstruction](../notes/RECONSTRUCTION.md)

### Finite causal orders in changing spacetimes with compact spatial slices · `changing.tex`

* Theorem 1.1 allows prescribed distinct stationary laboratories and
  relative event times up to translation and a common positive factor.
  One complete history in each spatial dimension at least three works
  for every finite order. It allows arbitrarily fast travel. Theorem
  1.2 gives a separate recurrent family satisfying the dominant energy
  condition, with continuum many conformal classes sharing the same
  finite orders.
* Theorem 1.3 recovers dimension by requiring the events to be spacelike
  to one fixed event. In spatial dimension at least two, Theorem 6.1
  recovers conformal geometry using four separated windows on a fixed
  timelike arc. The small causal diamond assumption is needed in both
  spaces. These results use a uniform upper bound on spatial metrics.

[Changing spaces](../notes/CHANGING.md) ·
[Prescribed sites](../notes/FIXED-LABS.md) ·
[Recurrence](../notes/REPETITION.md)

### Finite causal orders on the cylinder and three moving observers · `cylinder.tex`

* Theorem 1.1 gives a cyclic list test, a linear extension test and the
  connection with Shi posets. Every order of width at most three occurs.
  Width four can fail. The read comparison permits nonarrival in the
  source. The exact statement about six arrival maps in Theorem 4.1
  assumes increasing bijections, the relay inequalities and no triple
  meeting.
* Theorem 7.1 fixes a smooth triple of disjoint paths once and for all,
  with dates still free. For each prescribed common period there is a
  finite test that defeats every triple of that period.

[Orders on a circle](../notes/CIRCLE-ORDERS.md) ·
[Three chains](../notes/THREE-CHAINS.md)

## Proof and review guide

[Lean coverage](LEAN.md) lists the formal statements. See the
`knowledge_` and `circle_` families in `Notes.lean`. In particular,
formal results cover exact replay, the depth bounds, the channel tests,
the single-release equivalence and uniform site bound, a classical
edge-source criterion, the circle equivalences and positive three-line
results. The formal reconstruction theorem for untimed
smooth products is an input to the clock paper. The clock, changing
metric, regularity, release optimization and quantum bounds have
written proofs. The finite checks below exercise examples, calculations
and constructions.

| File stem | Checks for `./check.sh` | Where to concentrate a human review |
|---|---|---|
| `visibility` | `knowledge disclosure releases private_bits` | Postponing replies with pools. Exact replay across nonarrival and ties. |
| `knowledge` | `senders knowledge_quantum` | Lemmas 5.6–5.7 and the change of measurement setting in the nine-bit bound. |
| `four-ticks` | `four_ticks one_clock` | Normalization of collapsing round copies in Proposition 3.1. The distinction between a cut and a limit of cuts. |
| `regularity` | `regularity` | Exclusion of shortcuts away from the intended edges. Uniform control at the Lipschitz endpoint. |
| `changing` | `changing fixed_labs repetition one_clock four_ticks` | Completeness of the approximation and extension of a single countable realization. |
| `cylinder` | `circle_orders three_chains` | The quantifiers on periodic motion. Transfer between read outcomes and finite orders. |

The review led to separate treatments of one and several senders,
a direct test for all pools, an explicit support argument for the
four-outcome instrument, and more detail on normalizations and
timing windows. The reviews used the same model and do not establish
independent replication.

## Building the manuscripts

Run from the research checkout with `overleaf/` present and a TeX
installation including `latexmk`, pdfLaTeX and BibTeX. Figures are
drawn by TeX. Each file uses `refs.bib` and builds independently.

```sh
cd overleaf
out=$(mktemp -d)
for name in visibility knowledge four-ticks regularity changing cylinder
do
    mkdir "$out/$name"
    latexmk -pdf -halt-on-error -outdir="$out/$name" "$name.tex" || exit 1
done
printf 'PDFs are under %s\n' "$out"
```
