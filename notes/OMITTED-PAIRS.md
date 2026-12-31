# Which two labs may a reader miss?

In the [seven-lab experiment](LOCAL-STATES.md) draw an edge between
each pair of labs that may be missing. Any five visible gives the
complete graph. [Five consecutive](CIRCULAR-STATES.md) gives a cycle.
For classical bits one graph test gives both answers.

| Graph | Equal possibilities | Equal probabilities |
|---|---:|---:|
| Three colors suffice | 4 | 4 |
| More colors needed | 3 | 2 |

The entries are maximum numbers of messages. There is one bit per
lab, any finite number of fixed labs, at least one edge, one sender
with private randomness and reliable delivery. A reader gets all
bits outside one edge. All bits together identify the message, so
message laws have disjoint supports. Each reader must see the same
support, or the same distribution, under every message.

The graph classification and the gap after 32 words below are due
to the sibling project `fresh`, `research/SIBLINGS.md`, section
“Physical memory”. We also give the exact cost in fair coins at two
and four messages. None of these classical converses restrict qubits.

## Why three colors?

Fix all the visible bits. Four completions remain, forming a square
of the binary cube. Mark every used word by its message. Each nonempty
square must show all messages. With four, every corner is marked
differently. Start at a marked word. The marks reached by flipping a
single bit give a proper coloring of the nonisolated vertices using
the other three marks.

Even **three** messages force this coloring if probabilities agree.
Pick a word of least positive mass $w$ among the three distributions.
Rename its message zero. Color each vertex by the mark reached on
flipping that bit, using zero also for a blank. On an edge, two zeros
would leave one corner to show both remaining marks. Two ones would
force the opposite corner to show two. The square would have mass
at least $2w$ for message one but exactly $w$ for message zero.
Two twos fail in the same way.

Conversely, use the three nonzero binary pairs as vertex colors.
Label a word by the bitwise sum modulo two of the colors at its ones.
The two hidden colors form a basis, so each square contains every
label exactly once. Sampling uniformly within each label works.
Without a coloring, weight modulo three still takes every residue
in every square. Parity gives two messages with equal probabilities.

## How much randomness?

For **two messages** with identical local distributions, let $\tau$
be the minimum size of a vertex cover. The fewest words in the support
of either message is exactly $2^{\tau-1}$. The minimum number of
independent fair coins in a fixed budget is therefore $\tau-1$.

In fact let any nonempty family of nonempty omitted sets replace the
edges and take $\tau$ to be the smallest size of a set meeting all
of them. Any $\tau-1$ sites miss some omitted set completely, so their
joint law is common. If all $t$-site laws are common then each message
needs at least $2^t$ words. Induct from $t=0$. Some bit varies because
the supports are disjoint. For $t>0$ both its values occur for every
message. Conditioning on either leaves common $(t-1)$-site laws on
the remaining bits, so the two lower bounds add. For equality encode
the message by parity on a smallest hitting set, using independent
fair bits there except for the last one, and fix all other sites.

For **four messages** on a three-colorable graph, let $s$ count the
nonisolated vertices. Each message needs at least $2^{s-2}$ words,
even for equal possibilities. From any used word one can flip any of
the $s$ bits and stay in the union of supports, by the square argument.
Thus a whole $s$-cube occurs. Partition it into squares along one edge.
Each message occurs once per square. The coloring construction with
isolated bits fixed attains this bound with $s-2$ fair coins. Pick
all active bits outside one edge freely, then solve for that edge.

| Seven labs | Two messages, equal probabilities | Four messages, equal probabilities |
|---|---:|---:|
| Any five | 32 words, 5 coins | Impossible |
| Five consecutive | 8 words, 3 coins | 32 words, 5 coins |

## The next support size

Return to any five and two messages. Assume the supports have the same
size $m$. On sign vectors $x$ the difference of the two probability
laws has the form
$$
             f(x)=\left(\prod_i x_i\right)(a_0+\sum_i a_i x_i).
$$
Indeed expectations of products of at most five signs agree, so the
expansion in the orthogonal basis of sign products uses only degrees
six and seven. Its nonzero set has size $2m$ by disjointness.

If three variable coefficients are nonzero, reverse signs to make
those three positive and fix the others. The zero set on that cube
is an antichain, with at most three elements by counting its six
maximal chains. Thus at most $3/8$ of the whole cube can vanish.
With at most two variable terms the affine factor vanishes on half
the cube or at most a quarter. Hence $m=32$ or $m\ge40$.
The factor $x_1+x_2+x_3-1$ realizes 40. Negating the last sign
interchanges the positive and negative parts. Normalize each part.

If both distributions are uniform, each square meets the union
in an even number of words. Over the binary field this says every
second mixed difference of its indicator vanishes. Each first
difference is therefore constant, so the indicator is affine.
The union has size 64 or 128. Both occur by parity on six or seven
bits respectively, fixing the unused bit in the first construction.
The same proofs for $n\ge4$ with any two omitted give minimum
$2^{n-2}$ and next equal sizes $5\cdot 2^{n-4}$ and $2^{n-1}$
respectively.

Run `./check.sh omitted_pairs` for [finite checks](../checks/omitted_pairs_check.py)
of the constructions and support sizes.
