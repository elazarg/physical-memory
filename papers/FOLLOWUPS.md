# Twenty-five companion manuscripts

These working drafts develop the [research directions](../notes/DIRECTIONS.md).
The [original program and geometry papers](README.md) give the two
starting points. Each companion can be read separately.

For the knowledge question start with the three readers in `visibility.tex`.
The pooled version in `pooling.tex` leads to a question about covering
the unit sphere in `slices.tex`. For the bit cost of serving individual
readers start with the table for eight readers in `delivery.tex`.
The quantum comparison in `knowledge.tex` keeps the apparatus fixed.
For how much entanglement is needed, see `sums.tex`. For which laboratories
have to share it, see `branching.tex`. When the reader can err, start
with `robust.tex` for general groups, `binary.tex` for the sharp one-bit
bound and `majority.tex` for the limit of many senders.
For quantum inputs and a single exchange, start with the three
labels per laboratory in `algebraic.tex`. Follow the rounding
construction in `precision.tex` to see how error changes the cost.
For the smallest messages selecting a qubit measurement, start with
`labels.tex` and its two networks of fifteen senders. For several
switches choosing the basis of a whole block, see `switches.tex`.
For the price of keeping the reader ignorant after one omission,
compare the square and its diagonal in `private.tex`. For the choice
of a receiver after the helpers measure, start with the pentagon
in `linking.tex`. For the difference between mixing individual bits
and treating each record as one field element, start with the five
planes in `widths.tex`.

With quantum carriers, start with seven labs in `local-states.tex`. Follow the change of deadline to
`circular-states.tex` and the question of which joint states can look
uniform to `marginals.tex`. The exact storage rates in `matroid-erasures.tex`
use the same construction.

For the inverse problem start with Theorems 1.1–1.3 in `four-ticks.tex`.
For the strongest failure of dimension recovery with ordinary time start with
Theorem 1.1 in `regularity.tex`.

The file names refer to the independent `overleaf/` checkout. The numbers
below refer to the drafts of December 30, 2026. Bylines are open. OpenAI
Codex prepared the drafts and worked on the arguments. Claude Opus 5.6
reviewed the mathematics of twenty-four drafts, with further contributions credited in
each paper. `local-states.tex` did not receive that review. This was
AI review. The drafts still need independent mathematical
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

### One release or arbitrarily many · `pooling.tex`

* With one stationary sender, freely placed stationary relays, private
  coins and a fixed pool bound, Theorem 1.1 gives a dichotomy. Either
  every causal request works at zero or every positive integer occurs
  as a minimum number of dates. Each request must work across all
  inputs. All signals arrive. Receipts include deadline ties.
* Theorems 3.3–3.4 give the sharp finite bound and a one-bit test for
  the number of sites on a proper space. Theorem 4.1 needs just two
  excluded readers and one bit to force arbitrarily many dates on
  the Euclidean plane. Theorems 5.1–5.2 show why moving the sender
  can cost precisely one in the pool bound outside geodesic spaces.
* Theorem 6.1 gives a matching formula for separate words when every
  channel reaches an interval. The same cost serves contiguous pools.
  For $n$ readers at $1,\ldots,n$ with a common deadline above $n\ge2$
  and sender at zero, Corollary 6.3 gives $\max(n,2n-1-D)$ bits
  with at most $D\ge1$ dates, for one bit each. Allow arbitrary pairs
  and $n-1$ dates are necessary. Theorem 7.2 gives a separate minimax
  statement for loss measured in units of time.

[Pooling, geometry and date costs](../notes/POOLING.md) ·
[Greedy scheduling](../notes/RELEASES.md)

### How many balls cover a unit sphere? · `slices.tex`

* Theorem 1.1 fixes $k\ge2$ and a nonzero real Banach space whose unit
  sphere cannot be covered by $k$ balls of radius less than two with
  centres on the sphere. With $m>k$ balls the radius must be at least
  $1+\max(2k-m,\lfloor k/2\rfloor)/m$. One separable space per $k$
  attains equality for every $m$. Corollary 1.2 inverts this formula.
* Theorem 2.2 is a minimax identity using successive refinements of
  weak-star slices. Theorem 3.1 gives sharp weighted bounds for sums
  of these slices. A single equivalent norm on $\ell_1$ per $k$
  attains all of them. Proposition 4.1 shows that the two weighted
  functions together still leave the covering radii undetermined.
* Theorems 5.2–5.3 express the worst timing loss through the same
  slices and determine the sharp increase with pool size. Theorem 6.1
  describes the entire interval of losses at fixed norm roughness.
  The covers and weighted sums can be read independently of timing.

[Proofs and examples](../notes/SPHERE-COVERS.md) ·
[Prior work](../notes/PRIOR.md#pooling-and-covers)

### How many bits does private delivery take? · `delivery.tex`

* A stationary sender launches at zero. Each stationary relay
  broadcasts immediately. Every signal arrives. The readers have
  individual deadlines and must each learn exactly their own word
  by then. All input combinations are possible. The sender has
  private randomness. No requirement is imposed on pooling.
* Theorem 1.1 gives the worst minimum $\binom n2+1$ for one bit
  per reader in Euclidean dimension at least two, the weighted
  version and an equality test in any nonzero real normed space.
  Theorem 1.3 gives the exact price of a site limit for layouts
  attaining the bound. With $n\ge2$ readers, $n+1$ sites always
  suffice for feasibility at equality. Just $n$ may fail.
* Theorem 1.2 classifies the growth rates in each finite dimension
  and gives intermediate rates in infinite dimension. Corollary 6.2
  gives exact finite answers in every normed plane. For long words
  Theorem 6.3 gives the asymptotic price through fractional covers.
* Theorem 7.1 bounds the number of distinct relay sites in the
  Euclidean plane by $O(n^{4/3})$ using a theorem on cutting
  pseudo-parabolas. Whether a linear bound suffices remains open.

[Costs in bits](../notes/BIT-COST.md) ·
[Costs in sites](../notes/PRIVATE-BITS.md) ·
[Prior work](../notes/PRIOR.md#private-delivery)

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
  quantum source gives $n$ bits.
* In Theorems 5.7–5.8 the inputs range from zero to $M-1$, $M$ a
  power of two at least two. The total is a multiple of $M$, and the
  reader learns its quotient modulo two. Allow one bit at sender $i$
  and minimize the alphabet at $j$ with all remaining words unrestricted.
  With shared coins the minimum is $M+1$ symbols for equal supports,
  $M+2$ for equal laws. This distinction disappears in fixed-length bits.

[Source graph](../notes/SENDERS.md) ·
[Word lengths](../notes/KNOWLEDGE-COST.md)

### Simultaneous messages for a sum in a subgroup · `sums.tex`

* Each of $n\ge3$ senders gets an element of a finite abelian group $A$.
  Their sum is promised to lie in $H\le A$. The reader learns exactly
  that sum and each deletion must leave every input possible. A random
  mask gives privacy for free on these full input domains.
* Theorems 2.2 and 3.1 give classical length regions for cyclic
  prime-power answers and for vectors of sums modulo four. Three senders
  need five bits for one even sum modulo four and nine for two. Theorem
  3.2 forces inversion pairings at the first saving.
* Theorem 4.1 characterizes the given states that allow everyone to
  reach the minimum $|H|$ symbols. Local isometries must extract a GHZ
  state of dimension $\min |L|$ over subgroups $L\le H$ for which the
  quotient map $H\to H/L$ extends to $A$. All pair sources can be
  removed at the minimum. Section 5 uses a construction of Diao to
  give an example where a source serving five of six senders is
  essential and can be returned intact.
* Theorem 6.1 treats a prescribed set of senders with minimal alphabets,
  with arbitrary finite alphabets elsewhere. Review especially the
  arbitrary decoder, independent sources and phase corrections on trees.

[Subgroup sums](../notes/SUBGROUP-SUMS.md) ·
[Finite tests](../checks/subgroup_sums_check.py)

### The cost of private parity with independent quantum sources · `branching.tex`

* Each source may supply arbitrary finite-dimensional states on a fixed
  set of senders. For the binary task of `knowledge.tex`, Theorem 1.1
  gives bounds in terms of blocks of the graph and connected covers by
  sources. On a tree of $m$ sources of maximum size $k$ they agree at
  $\min(2n-1,2n-k+m-1)$.
* Theorem 1.2 handles all connected families with $k=n-2\ge3$. This
  completes the classification on five senders. With maximum source
  size three, the cost is eight if two triples cover all five, nine
  otherwise. For one source of size $k$ with $r$ further senders
  attached by pairs, Theorem 4.2 and Corollary 4.3 give
  $\min(2n-1,k+3r)$ through $r=12$. With a generalized GHZ state and
  shared coins at the large source, Proposition 4.4 handles all $r$.
  The argument in `labels.tex` removes both restrictions.
* Check the dimension estimate for arbitrary sign functions in Lemma 3.1,
  the equality case at a separating sender in Theorem 4.1 and the
  four-label argument in Sections 5–6.

[Source patterns](../notes/SOURCE-SIZE.md) ·
[Finite tests](../checks/source_size_check.py)

## Approximate decoding

### Uniform GHZ extraction from approximate group sums · `robust.tex`

* The inputs are uniform on the full subgroup promise of `sums.tex`.
  No privacy assumption is needed. At least two senders are restricted
  to $q=|H|$ symbols each. All signals arrive and the reader can use any
  decoder. For extraction alone the senders with unrestricted words
  count as one joint laboratory.
* Theorem 1.1 bounds the loss in overlap with the required GHZ state
  by $C_q$ times average error. The constant depends only on the number
  of possible answers. It can be large. The proof uses equivariance
  to reverse all the measurements at once in Lemma 2.1 and groups
  senders into at most $\max(3,q)$ blocks in Section 3.
* Theorem 1.2 gives the same source criterion as for zero error when
  the sets of senders and sources stay fixed. If $D>1$ and no source meets
  all $m$ laboratories after merging, the error is at least $1/(m C_q)$. Disconnectedness among the senders
  with unrestricted words forces at least $1/(3C_q)$.

[Uniform extraction](../notes/ROBUST-SUMS.md) ·
[Finite tests](../checks/robust_sums_check.py)

### Sharp GHZ extraction from the parity game · `binary.tex`

* Inputs are uniform modulo four subject to an even total. Each
  sender reports a bit, with one sender allowed an arbitrary word. For bias at least $b$,
  Theorem 1.1 gives the least overlap with an $m$-party GHZ state
  obtainable by local channels. It is $\max(1/2,1-a_m(1-b))$.
  The slope is $1+1/\sqrt2$ for $m=3$ and $m\ge5$.
* At four the slope rises to about $1.726169$. A mixture on four
  qutrits forces this exception. The converse uses a polynomial
  inequality verified by exact arithmetic. Theorem 2.1 covers a
  family of Bell expressions and is sharp at every phase for $m\ge5$.
  The phase distinction matters for comparison with MABK bounds.

[Sharp curve](../notes/BINARY-SUMS.md) ·
[Certificate](../checks/binary_sums_check.py)

### Coherent voting with overlapping quantum sources · `majority.tex`

* Source $i$ gives a GHZ state to every laboratory except $i$.
  Theorem 1.1 gives the optimal leading loss $\sqrt{2/(\pi n)}$
  for both extractable GHZ overlap and one-bit parity bias. The
  minimum decoding error is asymptotic to $1/\sqrt{2\pi n}$.
* The converse permits arbitrary generalized GHZ sources on proper
  subsets and arbitrary additional quantum states each missing
  $\omega(\sqrt n)$ laboratories. Theorem 1.2 gives a weighted
  bound when sources miss different sets. Theorem 6.1 shows how
  few marginals suffice to replace a family by simpler sources.
* Theorem 7.1 extends the converse to all stabilizer states on proper
  subsets and gives a second criterion in terms of average squared
  pair correlation. This covers W and other qubit Dicke states
  even on all $n$ labs. The case of arbitrary states on all $n$
  sets of size $n-1$ remains open.

[Coherent voting](../notes/MAJORITY.md) ·
[Finite tests](../checks/majority_check.py)

## Quantum inputs and one exchange

### Exact nonlocal quantum computation and algebraic unitaries · `algebraic.tex`

* With finite-dimensional shared entanglement and one simultaneous
  exchange, Theorem 1.1 characterizes bipartite unitaries by
  algebraicity after local changes of input and output bases.
  Classical messages suffice. Theorem 1.3 gives the corresponding
  test for a projective measurement with an external reader, for
  arbitrary ranks and no prescribed post-measurement state.
* Theorem 1.5 gives the worst-case logarithm of the required
  Schmidt rank for two-qubit gates with classical messages.
  For entries of degree at most $d$ and minimal polynomial
  coefficients of at most $h$ bits it is $\Theta(\log(d+h))$.
  The same order holds if both the shared size and the larger
  quantum message count. These are dimension bounds. They do
  not charge for the precision or synthesis of the local operations.

[Algebraic gates](../notes/ALGEBRAIC.md) ·
[Finite tests](../checks/algebraic_check.py)

### The cost of precision in nonlocal quantum computation · `precision.tex`

* Theorems 1.1 and 1.2 give the order $\log\log(1/\epsilon)$
  of shared qubits per laboratory for almost every two-qubit gate
  at diamond error $\epsilon$ with simultaneous classical messages.
  The same holds almost everywhere on the controlled phase circle.
  With infinite Schmidt rank, every two-qubit gate works exactly
  with at most 24 bits of initial entropy and at most 24 expected
  bits in each direction. The messages can be arbitrarily long.
* Theorem 1.3 bounds how far an approximate solution can move
  modulo local unitaries in all fixed dimensions. It also accounts
  for joint quantum and classical communication. Section 5 shows
  that the exceptional gates have Hausdorff dimension zero modulo
  local changes of bases and contain a dense countable intersection
  of open sets. The optimal leading constants remain open.

[The cost of precision](../notes/PRECISION.md) ·
[Finite tests](../checks/precision_check.py)

### Four labels for a qubit and the cost of private parity · `labels.tex`

* Alice's bit selects which of two ordered bases to measure on Bob's
  qubit. They each send one label to the reader. For noncommuting
  bases, Alice can use three labels exactly at overlap $1/3$ and
  then Bob needs six. Theorems 1.1 and 1.2 give the reduced state
  there and the full structure at a right angle with four labels.
  Even four fail at acute angles. The obtuse list is open.
* For several sites with four labels, Theorems 5.1 and 5.2 factor
  the decoder and give a fractional covering bound on the other
  sites' communication. Theorem 6.1 gives an integral bound when
  each site lies in at most two maximal traces of crossing sources.
  Check the projection argument in Section 4 and the use of central
  blocks with internal sources in Section 6.
* Theorem 7.1 proves the formula for arbitrary pair attachments
  to one large source for arbitrary finite-dimensional states and any number of outsiders.
  Theorem 7.6 gives sufficient conditions for a connected cover to
  be optimal. With one sender per edge of a connected simple graph
  and sources at its vertices, Corollaries 7.7–7.9 give an exact
  formula and NP-hardness even of sufficiently close approximation.
  For the cone over $G$ the optimum is $2n-\alpha(G)$.

[Four labels](../notes/FOUR-LABELS.md) ·
[Finite and symbolic tests](../checks/four_labels_check.py)

### Who can change a quantum measurement? · `switches.tex`

* Several remote switches select the measurement on one unknown
  input. Theorem 1.1 determines every communication and entanglement
  rate on a tree of independent sources. The key inequality is
  Corollary 2.2, charging a lab for all of its incident shares.
* Proposition 5.1 bounds the dimension of a subspace on which
  all predictions are perfect. With single switches it gives the
  rank estimate in `branching.tex` from fewer settings.
* For general networks Theorem 6.1 prices only the input word.
  The answer is one plus a fractional transversal number, even
  with privacy if hidden common coins are free. The other words
  can be linear in the block length.

[Remote switches](../notes/SWITCHES.md) ·
[Operator and entropy tests](../checks/switches_check.py)

### The price of privacy for remotely chosen measurements · `private.tex`

* Every allowed switching set has total quantum budget one.
  The full record reveals only the outcome and losing a single
  word hides everything. Theorem 1.2 gives the exact rates for
  a common source and independent pairs. With graph edges and
  half a qubit per vertex, an extra half bit over one is
  necessary and sufficient precisely on triangles.
* Theorem 1.3 determines the minimum input word for a partition
  into independent groups. For two groups with constant contributions
  Theorem 1.4 gives the complete tradeoff between the input word
  and any one controller word. A one-bit saving can cost two at 0.
* Theorem 7.1 prices individual leakage limits for public settings.
  Proposition 8.1 gives a fractional covering bound with additional
  quantum storage.

[Private measurement](../notes/PRIVATE-SWITCHES.md) ·
[Graph and phase tests](../checks/private_switches_check.py)

### One set of measurements for many entanglement cuts · `linking.tex`

* Theorem 1.1 gives the exact worst-case number of copies of
  a pure stabilizer state for a fixed family of terminal splits.
  For prime dimension $p$, take the least positive $r$ with $p^r$
  at least the largest number of pairwise crossing splits. Theorem
  2.1 gives a sufficient condition when the set of terminals
  can also change. Proposition 3.2 quantifies the obstruction.
* Theorem 4.1 gives a universal measurement on $2m$ copies
  when one helper holds $m$ qudits per copy. No smaller count
  suffices for every resource and all splits. Proposition 4.2 gives
  a universal choice of bases for several helpers.
* Theorem 5.1 prices the choice of a receiving group. The
  worst-case bound is sharp even for groups of two allowed
  to act jointly. Corollary 6.2 gives the exact share budgets
  on any network with unpriced classical words. Proposition 6.3
  handles every pattern of separate switches on a cycle.

[Crossing cuts](../notes/LINKING.md) ·
[Stabilizer and cycle tests](../checks/linking_check.py)

### The widths of multilinear representations of $q$-matroids · `widths.tex`

* Theorem 1.1 gives the least ground dimension where a matrix
  representation can work without a scalar one of the same width.
  It is five over every finite field. In the example no scalar
  extension works. Section 2.1 uses a finite enumeration to prove
  that the binary example requires six columns.
* Theorem 1.2 proves closure under unions of pullbacks. Direct sums
  have exactly the common widths of their factors up to finitely
  many omissions. Theorem 1.3 finds every width in a family with
  no scalar representation over any extension.
* Theorem 4.3 bounds every width of a direct sum of nontrivial
  uniform ranks below by the total dimension. This answers the
  width part of [Borello, Polverino and Zullo, Question 2.34](https://arxiv.org/abs/2509.24409).
* Proposition 6.1 quantifies the coordinate lift. Corollary 6.2
  gives width 40 for the non-Pappus example. The general existence
  results and the width 168 construction by Nistal are prior work.

[Four planes and a fifth](../notes/WIDTHS.md) ·
[Finite width certificates](../checks/widths_check.py)

## Bits, qubits and quantum storage

### The same possibilities or the same probabilities? · `local-states.tex`

* One sender prepares a classical message in bits and qubits. A joint
  measurement of all carriers reads it without error. In a separate run
  a selected group can perform any joint measurement on its carriers.
  Sites and times stay fixed. In Theorem 7.2 all seven labs together
  read the message. If every five must leave every message possible,
  seven bits allow three messages and seven qubits sixteen. If the
  probabilities must also agree, the numbers are two and eight.
* If a test misses $a$ bits and $b$ of the $q$ qubits, let $k$ be
  the smallest $a+\min(q,2b)$ over tests. Theorem 1.1 gives at most
  $2^k$ messages for equal supports, with equality for $k\le q$.
  Even a relative error of $2^{-o(n)}$ from uniform, bounded above by
  one half, recovers the same first-order rate for all mixtures.
* With exactly equal probabilities, Theorem 1.2 gives a positive
  rate for tests of every group of a given size exactly when the
  limiting visible fraction is below $1/2+\gamma/4$, where $\gamma$
  is the limiting fraction of qubits. Theorem 1.3 treats budgets on
  overlapping groups of bounded size. Corollary 5.2 treats a single
  stationary receiver with a deadline, allowed to choose its location.

[Local states](../notes/LOCAL-STATES.md) ·
[Proof coverage](LEAN.md#coverage-of-the-notes-and-slides)

### Consecutive quantum erasures on a circle · `circular-states.tex`

* Place $n$ stationary sites on a circle with one $D$-level system
  per site. Lose $b$ consecutive sites, with their positions known to
  the receiver. When $1\le b\le n/2$, Theorem 1.1 attains the upper
  bound $D^{n-2b}$ on the dimension of exactly recoverable quantum
  data unless $D=2$, $b=1$ and $n$ is odd. In that case the bound
  is strict. The exceptional maximum is a separate question.
* Alternatively, all sites must read a classical message, while
  every arc of $n-b$ sites has the same local state across messages.
  Theorem 1.2 gives $D^{\min(n,2b)}$ messages, except for the same odd
  case where it gives two. With only equal supports there is no
  exception. Classical sites give $D^b$ messages for both requirements.
  Section 1 gives the deadline producing the arcs. All signals arrive.
  Theorem 2.2 relates equality for a family of tests to subspaces
  correcting the corresponding missing sets with uniform lost states.

[The circle](../notes/CIRCULAR-STATES.md)

### Which marginals can be maximally mixed? · `marginals.tex`

* Fix the relative sizes of all sites. Theorems 1.1–1.2 prescribe
  the exact list of uniform sets of one pure state and decide which
  factors split off uniformly within sets of weight at most half.
  The block size can grow. Every feasible list of uniform sets works
  for all sufficiently large powers of any fixed base.
* A code with $n$ equal sites of dimension $D$ and $D^{n-2b}$
  logical dimensions can have **exactly** any nonempty family of
  correctable losses closed under subsets with each loss of size at
  most $b<n/2$ (Theorem 3.3). For a nonempty list of $b$-site losses one
  can do strictly better precisely when every two on the list meet
  (Theorem 3.4). The locations of losses are known to the receiver.
* Theorem 3.6 gives an implication test using the disjointness graph.
  Theorem 4.1 bounds the qubits per site required by stabilizer states
  and codes to prescribe the balanced cuts or the largest losses.

[Uniform marginals and erasures](../notes/MARGINALS.md)

### Quantum storage when the possible losses are matroid bases · `matroid-erasures.tex`

* Require recovery after any $a$ losses, and after each of a specified
  family of $b$ losses, $a<b$. Theorem 1.1 gives a two-dimensional
  convex hull formula when the large losses are matroid bases. There
  is no field representability assumption. For any nonempty family
  the construction still gives a lower bound.
* Theorem 3.1 bounds coherent information for arbitrary input ensembles.
  Theorem 4.1 treats general encoding channels and vanishing error.
  The same sites are lost throughout each block, and their locations
  are known at recovery. Sections 5–6 treat group quotas, prescribing
  failures as well as successes, and loss families beyond matroids.
* On five sites, losing any single site or any pair in a triangle
  gives rate $5/3$ in units of a site's storage. On seven sites,
  losing any pair or any one of a nonempty selection of Fano lines
  gives two if the selected lines have a common point, and $5/3$
  otherwise (Theorem 6.2).

[Loss families and storage rates](../notes/MATROID-ERASURES.md)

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
the single-release equivalence and uniform site bound, the finite
pool dichotomy and metric test, the cut and order bounds, both
prices for menus skipping at most one reader, a classical edge-source
criterion, the circle equivalences and positive three-line results.
The `knowledge_local_` entries check the Fourier and shadow bounds
and shortening, and `knowledge_joint_moments` checks the simultaneous
estimate for multiple budgets. The formal reconstruction theorem for untimed
smooth products is an input to the clock paper. The clock, changing
metric, regularity, geometry of bit costs, sphere covers and remaining quantum
arguments have written proofs. The finite checks below exercise examples, calculations
and constructions.

| File stem | Checks for `./check.sh` | Where to concentrate a human review |
|---|---|---|
| `visibility` | `knowledge disclosure releases private_bits` | Postponing replies with pools. Exact replay across nonarrival and ties. |
| `pooling` | `pooling` | Strict windows for unattained infima, completion of the star construction, endpoint incidences and contiguous pools. |
| `slices` | `covers` | The quantifier order in the refinements, the common norm on $\ell_1$, and the scalar bound in the last example. |
| `delivery` | `bit_cost plane_sites private_bits` | Disjoint columns, feasible site budgets, the dimension bound, the infinite sum and the lens reduction. |
| `knowledge` | `senders knowledge_quantum` | Lemmas 5.6–5.7 and the change of measurement setting in the nine-bit bound. |
| `sums` | `subgroup_sums` | Minimum alphabet with an arbitrary decoder, orbit sizes and correction of phases along a tree. |
| `branching` | `source_size` | Dimension at a junction and the equality cases for a separating sender. |
| `robust` | `robust_sums` | The joint reversal test, the error for a block and the two placements of an input across a cut. |
| `binary` | `binary_sums` | Phase conventions, four-qutrit example, coverage of boxes and use of coefficients. |
| `majority` | `majority voting_sources` | The chord estimate, small omissions, relative polynomial error, conditional cosets and pair bound. |
| `algebraic` | `algebraic` | The embedding equations for complex conjugates, rounding, signed compositions and elimination of the decoders. |
| `precision` | `precision` | Rounding at the last row, compactness with countable letters, quantitative local rigidity and the dimension of the exceptional set. |
| `labels` | `four_labels` | The mixed-table estimate, forcing one index by a crossing source, conditioning on fixed words, and restoring a connected cover. |
| `switches` | `switches` | Keeping residuals on cuts, charging a lab for both sides, realizing one code for all switches and hiding the setting. |
| `private` | `private_switches` | Intersecting the unchanged records, charging both source groups, canceling cross phases and descending ranks over prime fields. |
| `linking` | `linking` | Uncrossing with earlier measured labs, forcing disjoint Pauli supports, the universal basis and the receiving pairs. |
| `widths` | `widths` | The five plane relations, enumeration at width five, simultaneous rank calculation, quadratic actions and specialization degrees. |
| `local-states` | `local_states` | The center term in Theorem 4.1, near-uniformity for every effect, and deleting sites for all budgets at once. |
| `circular-states` | `circular_states` | The twirl in Theorem 2.2, the odd-length insertion, and the use of a four-party state for composite dimension. |
| `marginals` | `marginals` | The simultaneous extension in Lemma 2.1, the balanced cuts, exclusion of larger losses and the rank tests in Section 4. |
| `matroid-erasures` | `matroid_erasures` | The two linear spaces, windows with ties and partial blocks, the ensemble bound and the exact-profile claim in Theorem 5.2. |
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
for name in visibility pooling slices delivery knowledge \
            sums branching robust binary majority algebraic precision labels switches private linking widths \
            local-states circular-states marginals matroid-erasures \
            four-ticks regularity changing cylinder
do
    mkdir "$out/$name"
    latexmk -pdf -halt-on-error -outdir="$out/$name" "$name.tex" || exit 1
done
printf 'PDFs are under %s\n' "$out"
```
