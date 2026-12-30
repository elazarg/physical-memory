# When does a register become public?

Alice sends a bit down a long path to a register. Can Bob know that
Alice has already made her choice, yet have time to make his own choice
before he learns hers? Can both choices become public without either
player having to act again?

This is the commit and reveal question from Vegas. It suggests a question
about memory even before we give the players anything to win.

**Which protocols specifying who can tell what at each decision can be
realized by one fixed apparatus across all plays?** For a finite public
schedule and a fresh register for each choice there are three answers.

* With [free choices of player lines, register lines and times](#one-apparatus-for-all-plays),
  preserving **exactly** which plays each player can distinguish gives
  the same comparison of worlds as ordinary read outcomes, even with
  horizons. The copy may change the lines and times.
* With [given labs and deadlines on a line](#placing-registers-on-a-line),
  four checkpoints suffice to expose an impossible list of demands on one
  free bit. Given a table of allowed plays, placement for exact information
  sets is easy for two checkpoints and NP-complete for three.
* If a source can [encode the messages](DISCLOSURE.md), common knowledge
  determines what each register may say. Private randomness changes the
  criterion. Three readers already show why.

For the connection to causal order itself see [VISIBILITY](VISIBILITY.md).
For several senders see [SENDERS](SENDERS.md). Start with classical
data and classical messages. The [quantum comparison](KNOWLEDGE-COST.md)
becomes useful when there is a limit on the length of a message.

## A write can be fixed before it lands

Put Alice at 0 and Bob at 1 on a line. All parts stay at rest. Signals
travel at unit speed and always arrive. Each slot has a fresh register.
At the appointed time a sampler at the writer takes one bit, counting
silence as zero, and sends it irreversibly along the designated path.
The register passes on the value as soon as it lands. Each player
remembers their own choices and automatically records the replies.

Suppose the rules, schedule and synchronized clock are common knowledge.
Once the slot closes it is common knowledge that a bit has been fixed,
even while the write is in flight. Nobody needs a receipt. If the sender
can instead skip the slot altogether, evidence of submission needs a
path of its own. Automatic publication also removes the option of
withholding a reveal.

Let Alice make two choices. A bit sent at time $s$ from $a$ through a
register at $m$ reaches a reader at $b$ at $s+|a-m|+|m-b|$.

| Bit | Sent | Register position | Lands | Reply at Alice | Reply at Bob |
|---|---:|---:|---:|---:|---:|
| $x$ | 0 | $-8$ | 8 | 16 | 17 |
| $y$ | 4 | $-2$ | 6 | 8 | 9 |

At time 12 both bits have landed. The value of $y$ is common knowledge.
Bob can choose then, before the reply carrying $x$ reaches him. If all
four bit pairs are possible and Bob sees only the replies, either value
of $x$ is still possible for him. If it is common knowledge that Alice
copies $x$ into $y$, he already knows both. By time 18 both values are
public in either case. The registers never need to consult a clock.

More generally, for a desired publication time $r>s$, put the register
at distance $(r-s)/2$ from the writer. The reply returns to the writer
at $r$. By the triangle inequality its arrival at every lab lies in
$[r-D,r+D]$, where $D$ is the diameter of the labs in travel time.
Leaving the interval $[r-D,r+D]$ free of decisions lets a protocol
treat the staggered replies as one public reveal.

The restriction on paths matters. A direct signal from Alice at time 0
could reach Bob at time 1. Distance delays the reply through the register.
Keeping Bob from seeing the outgoing signal or receiving a separate
message is an assumption about the apparatus.

## From arrivals to common knowledge

[Execution.Known](../PhysicalMemory/Program.lean) asks whether news of
a landing has reached an operation. This is a condition on the route
and the deadline. $K_i$ instead asks what alternatives are left by
the player's record and the protocol. Even if everyone *can* read a bit,
Alice may be unsure whether Bob looked. Both may know the bit while
Alice still doubts that Bob knows it.

Fix a public time and consider all admissible histories. Give player
$i$ the local observation history $V_i(h)$. For a variable $X$ on histories,
its value is common knowledge at every history exactly when each player
can recover it alone, with a function $f_i$ satisfying

$$
X(h) = f_i(V_i(h)) \qquad \text{for every admissible }h.
$$

Indeed, join histories when some player has the same view in both.
Each step preserves $X$, so every finite chain does too. Conversely,
common knowledge implies constancy along each player's own edges.
In the example the delivery guarantee makes the reply available in
every player's view by the agreed deadline. Arrival times can differ.

This is a statement about *every* history. For example, let Alice
know only $x$, Bob only $y$, and all four pairs be possible. At $(1,1)$ both
know $x\lor y$. It is not common knowledge. Alice considers $(1,0)$
possible, where Bob considers $(0,0)$ possible.

## What a checkpoint means

A checkpoint $q$ names a player and a moment on that player's line.
The player sees every reply received by then, including ties, and
remembers earlier choices. Every slot sends a value, with a fixed
default if needed. Registers forward to all players immediately.
Incoming paths, times and the rules of observation are public and
independent of the values. There is no other communication. We compare
views **within** a design, so a constant timestamp carries no information
about which play occurred.

Let $H$ be the nonempty finite set of allowed plays. Include all choices
of values the players may make, even if they depart from their intended
strategies. The players cannot change routes or times, skip a write or
withhold a reveal. Slot $w$ sends $x_w(h)$ on play
$h$. Write $S_q$ for the slots whose values are visible at $q$,
including earlier choices of that player. The information set of $h$ is
the class of $h$ under

$$
h\sim_q k\quad\Longleftrightarrow\quad
\forall w\in S_q,\ x_w(h)=x_w(k).
$$

One may intersect this relation with equality of any given local data.
The statement $K_q\varphi$ holds at $h$ if $\varphi$ holds throughout
this class. For a group $G$, **distributed knowledge** $D_G$ uses
the intersection of their relations, as if pooling records. **Common
knowledge** $C_G$ uses finite paths along any of their relations, including
the path of length zero. Every member knows a fact if each knows it
separately. These are three different tests.

**Every combination is possible.** Suppose $H$ is the full product of
the slot alphabets and the players have no other data. Probabilities can
be arbitrary. If either value of $x$ is possible and $y$ copies it with
a 1% chance of error on each value, all four pairs are still possible.
A nonconstant slot value is known at $q$ exactly when it is in $S_q$.
Change just that coordinate to prove necessity.
Pooling corresponds to the union of the $S_q$, common knowledge to
their intersection. In fact for every nonempty list,

$$
K_{q_1}\cdots K_{q_k}\varphi\quad\longleftrightarrow\quad
C_{\{q_1,\ldots,q_k\}}\varphi.
$$

Every step preserves the common coordinates. To reach any assignment
agreeing there, go through the list once. At each step change every
coordinate unseen there to its target value. This also works for
checkpoints at different times. [Lean](../PhysicalMemory/Knowledge.lean)
checks the equivalence as `Notes.knowledge_iterated`.

The left side for Alice and Bob is $K_A K_B\varphi$. The weaker
$K_A\varphi\land K_B\varphi$ is compatible with Alice doubting that
Bob knows, as with $x\lor y$ at $(1,1)$ above.

## When does one order suffice in two steps?

For **any** set of possible plays and two readers, the following are
equivalent.

1. $K_AK_B\varphi\leftrightarrow C_{\{A,B\}}\varphi$ at every play
   for every fact about plays.
2. The two indistinguishability relations commute.
3. Draw Alice's possible records on the left and Bob's on the right.
   Each play gives an edge between its two records. Each connected
   component is complete bipartite.

Indeed, first keeping Alice's record and then Bob's takes $h$ to $k$
exactly when Alice's record at $h$ and Bob's at $k$ occur together.
Common knowledge allows every $k$ in the component. A missing edge
therefore separates the two tests using the fact "the play is different
from $k$". If the two-step relation covers each component, reversing it
gives the same relation. Conversely, if the steps commute, collect all
the Alice steps followed by all the Bob steps. Each block reduces to
one step, allowing a step that stays put.
[Lean](../PhysicalMemory/KnowledgeDepth.lean) checks all three tests
in the proof of `Notes.knowledge_commute`.

Perfect copying $x=y$ gives two separate complete components. Also,
if one reader sees everything the other sees, each component has
just one record on the less informed side, whatever the allowed plays.
But take the three pairs $(0,0),(1,0),(1,1)$ and give Alice the first
coordinate and Bob the second. At $(0,0)$ Alice knows that Bob knows
the pair differs from $(1,1)$. Bob considers $(1,0)$ possible, where
Alice considers $(1,1)$ possible. The reverse nesting fails.

**Prior work.** The collapse under pairwise commutativity is an
established result of commutative S5, including for larger groups.
See [Burigana et al., Proposition 1 and Theorem 2](https://www.inf.unibz.it/~montali/papers/burigana-etal-ECAI2023-semantic-del.pdf#page=5).
[Lomuscio, van der Meyden and Ryan, Lemma 3.1](https://arxiv.org/pdf/cs/9909019#page=8)
study full systems and hypercubes, where arbitrary combinations of
agents' local states occur. Their [Lemma 3.8](https://arxiv.org/pdf/cs/9909019#page=14)
relates this property on connected components to weak directedness.
Here all combinations of **slot values** may occur even when readers'
**records** overlap. For example, if Alice sees $(x,z)$ and Bob $(y,z)$,
their records must agree on $z$. Fixing $z$ leaves two freely combinable
private parts.

## How deep can knowledge go?

Write $E\varphi=K_A\varphi\land K_B\varphi$ and $E^0\varphi=\varphi$.
In $E^2$ **both** orders of nesting are tested. In the three-pair
example $E^2$ suffices for common knowledge even though $K_AK_B$ alone
can fail.

Suppose one reader sees only $u$ and the other only $v$. Allow the
first $k+1$ pairs of

$$
(0,0),(1,0),(1,1),(2,1),(2,2),(3,2),\ldots
$$

The graph of indistinguishability is a path with alternating edge
colours, apart from self-loops. Let $P$ exclude just the last play.
Number the plays from zero. At play $i$, $E^d P$ holds exactly when
$i+d<k$. The same alternating uncertainty occurs in message examples
such as [Fagin et al., Example 3.5](https://tark.org/proceedings/tark_mar22_92/p229-fagin.pdf#page=10).
Here all signals arrive. Use the two outer readers of the
[three-reader apparatus](DISCLOSURE.md#three-readers), with the same
sites and deadlines. Send longer binary labels through more parallel
registers at those sites. Each outer reader sees just its own label.

**Sharp bound.** If Alice and Bob can have at most $m$ and $n$ different
records respectively, with $m\ge n\ge 1$ and $m>1$, the least depth
that always makes $E^d\varphi$ equivalent to common knowledge is

$$
D(m,n)=
\begin{cases}
2n-2 & m=n,\\
2n-1 & m>n.
\end{cases}
$$

With $b\ge1$ bits each this is $2^{b+1}-2$. One, two and three bits each
allow worst-case depths of 2, 6 and 14. Starting with equal capacities,
extra room at just one reader can add at most one level.

**Proof.** Join plays that give the same record to at least one reader.
$E^d$ tests all plays at distance at most $d$. Common knowledge tests
the whole component. On a shortest path of length $r\ge2$, two
nonconsecutive plays cannot share either record. Consecutive plays
cannot share both, since that too would give a shortcut. Thus after
the first two record values each step adds a new value, counting the
readers' alphabets separately. Hence $r+2\le m+n$. At the even numbered
plays on the path both records are distinct across plays, giving
$\lfloor r/2\rfloor+1\le n$. Together the bounds give $r\le D(m,n)$.
Distances zero and one are already covered.

Conversely take $k=D(m,n)$ in the alternating path. Its first column
uses $\lceil k/2\rceil+1$ values and its second uses
$\lfloor k/2\rfloor+1$, within the two limits. At play zero the first
failure occurs at depth $k$. $\square$

If both records are constant, one step covers every history. Depth zero
suffices if there is only one history. [Lean](../PhysicalMemory/KnowledgeDepth.lean)
checks the alternating construction and the sharp bound as
`Notes.knowledge_depth` and `Notes.knowledge_depth_minimum`.

## One order of nesting

What if we test only $K_AK_BK_A\cdots\varphi$, always starting with
Alice? A step that keeps Alice's record can be forced to stay at the
starting play. This can cost one extra level.

| Bits per reader | Levels of "everyone knows" | Length of one alternating sequence |
|---:|---:|---:|
| 1 | 2 | 3 |
| 2 | 6 | 7 |
| 3 | 14 | 15 |

These are worst cases over allowed plays, with equal record capacities.
In the three-pair example at $(0,0)$, $K_AK_B P$ holds but $K_BK_A P$
fails. Thus $E^2 P$ already detects the failure. Starting with Alice
alone, it takes $K_AK_BK_A P$.

**Sharp bound for one order.** Give Alice at most $m>1$ records and
Bob at most $n\ge1$, in either size order. The least length that always
gives common knowledge when starting with Alice is
$$
L_A(m,n)=\min(2m-1,2n).
$$

**Proof.** To reach any play in the component, choose the shortest path
to it from *any* play with Alice's starting record. Say the length is
$r$. Use the initial Alice step to get to this path. If $r>0$ the path
must start with a Bob step, since an Alice step could be omitted.
It alternates from then on, since consecutive steps by the same reader
can be combined. We can always stay put to fill out the sequence.

Bob's records at plays $0,2,4,\ldots$ along this path must be distinct
or there would be a shortcut. So $\lfloor r/2\rfloor+1\le n$. Alice's
records at plays $1,3,5,\ldots$ must likewise be distinct, and none can
be her starting record by minimality. So $\lceil r/2\rceil+1\le m$.
The total length $1+r$ is at most $L_A(m,n)$.

For sharpness use the alternating path with $k=L_A(m,n)-1$. It fits
both record limits. At play zero the initial Alice step can only stay
put. Reaching the last play still takes $k$ further steps. $\square$

[Lean](../PhysicalMemory/KnowledgeDepth.lean) checks this as
`Notes.knowledge_order`. These levels count reasoning about the records
already present. They require no further messages.

## One apparatus for all plays

**Theorem 1.** Use the [worlds of the memory paper](HORIZONS.md#setting).
Lines may move as the world permits, and some signals may never arrive.
Give each player a finite ordered list of slots and checkpoints,
at distinct moments in that order. Each slot writes one free bit to
its own fresh register. Threads and registers may share lines. Only
each player's local order is prescribed. When copying a test from $M$
to $N$, choose **all** player lines, register lines and operation times
anew. Fix that choice **once** for all bit assignments. No clock readings,
cross-thread simultaneities or locations are prescribed.

The copy must agree on every pair of plays at every checkpoint. Two
assignments are indistinguishable in $M$ if and only if they are
indistinguishable in $N$. This preserves what the player cannot tell
as well as what the player can tell.

For two worlds $M,N$, the following are equivalent.

1. Every such test in $M$ has an exact copy in $N$.
2. Every finite program read outcome possible in $M$ is possible in $N$.
3. Every finite strict pattern of $M$ occurs in $N$.

Here an outcome means the returned values. No final values, full landing
orders, or timestamps are requested. The implication from 2 to 1 gives
more than the statement asks for. It reproduces the entire visibility
table at once, so the copy still works after restricting the allowed
inputs, changing the alphabets, adding the same private data, or asking
about nested, distributed and common knowledge.

**Why require equality?** If extra information were allowed, every
world could copy every other, even on one line. Nudge each checkpoint
forward enough to make ties strict, preserving local order and every
miss. Rank each operation by the number of operations whose direct
signals reach it strictly earlier. Ranks strictly increase along local
order and along every required receipt, by the relay condition.
Choose increasing times for these ranks on any single line of $N$ and
place all players and registers there. Every requested bit is visible,
possibly along with others. [Lean](../PhysicalMemory/Snapshots.lean)
checks this as `Notes.knowledge_more`.

**Proof.** By the [pattern theorem](HORIZONS.md#statements), 2 and 3
are equivalent. For 2 to 1, keep one write of 1 per slot. At each
checkpoint make a block of ordinary reads of the other players' bits.
Read all the bits already visible, asking for 1, then all the hidden
ones, asking for 0. Since the list is finite, the block fits just
after the checkpoint and before any new reply or next operation there.
A reply at the checkpoint already counts. In a replay take a time
between the two parts of each block. A fresh bit stays visible, so
the resulting checkpoint has exactly the requested view. Empty parts
need only a gap, and unused checkpoints can be inserted in order.
Own choices are remembered in either world.

For 1 to 3 take the [test of a pattern](HORIZONS.md#statements), with
one write per bit. In a successful execution replace each write by
a free choice and each read by a checkpoint. Record the *whole*
information partition there, including the extra bits the read did
not ask about. By changing one coordinate at a time, the partitions
force exactly the same visible sets in any realization. Put back
the writes of 1 and the original reads. They give the prescribed
outcome and hence the pattern. $\square$

For example, a requested miss from $e$ to $f$ uses a helper's bit
known just before $e$ and unknown just after $f$. A direct path from
$e$ to $f$ would relay the news in time. Merely requiring $f$ to be
ignorant of a bit written at $e$ would let the register take a detour.

The [Lean proof](../PhysicalMemory/Snapshots.lean) of
`Notes.knowledge_replay` uses a mark on a register line for each
comparison. A late mark can witness a miss even when the write never
lands. As in the program theorem, the copied design can change between
finite tests. Thus the [closed-space reconstruction](COLLAPSE.md) with
free motion applies to these tests as well.

## Placing registers on a line

Now prescribe all labs and times. All parts stay at rest. Signals
travel at speed one and always arrive. Only the placements of the
fresh registers are free. For a slot at $a$ at time $s$ and a checkpoint
at $b$ at time $t$, put $T=t-s$. The reply is visible there just when

$$
|a-m|+|m-b|\le T.
$$

If $|a-b|>T$ the interval of suitable positions $m$ is empty.
Otherwise it is

$$
I=\left[\frac{a+b-T}{2},\frac{a+b+T}{2}\right].
$$

Every nonempty interval contains $a$. An earlier choice known by
memory is already in the player's local data. The following tests
concern replies.

**Theorem 2.** For one write, intersect the intervals of all required
receipts and remove the union of the intervals of all forbidden
receipts. The remaining set is exactly the set of placements. Every
failure is witnessed by at most four checkpoints, and four are needed
in general.

**Proof.** An empty required interval suffices on its own. Otherwise
two intervals give the extreme endpoints of the intersection. Because
each nonempty forbidden interval contains $a$, two of them give the
whole forbidden union. An empty list of requirements gives the whole
line, an empty list of prohibitions removes nothing.

For sharpness take $a=s=0$.

| Reader position | Deadline | Request | Interval |
|---:|---:|---|---|
| 8 | 12 | see | $[-2,10]$ |
| −8 | 12 | see | $[-10,2]$ |
| −3 | 5 | miss | $[-4,1]$ |
| 3 | 5 | miss | $[-1,4]$ |

The two required intervals leave $[-2,2]$, covered by the two
forbidden ones. Dropping one row in order allows $-5,5,-3/2,3/2$
respectively. $\square$

With free input bits and no side information other than memory,
an exact information partition has to be equality on a subset of
coordinates. Recover that subset by testing pairs differing at one
coordinate, and check that it gives the entire target relation.
Earlier choices of one's own must be included. Each other required
coordinate must arrive, and every omitted coordinate must miss. Now
apply Theorem 2 independently to each bit. A requirement to know just
the parity of two free bits and neither bit itself fails the
partition test before geometry enters.

## When some combinations are ruled out

Suppose the input gives $H$ as an explicit table of rows. Each column
is a slot value. Give a label $B_q(h)$ for data already available at
each checkpoint, including own memory, and a label $E_q(h)$ for the
desired information class. Equal labels mean indistinguishable plays.
All bits are copied unchanged. The
apparatus cannot invent new encodings.

**Theorem 3.** With rational positions and times on the line, deciding
if one placement realizes all the partitions is polynomial for at most
two checkpoints and NP-complete for three, even with three simultaneous
readers and no prior data. For any number of checkpoints the decision
reduces to Boolean satisfiability with one variable per register.

**Construction.** Take a pair of rows and a checkpoint.

* If the rows must stay together, their prior data must agree. Forbid
  the arrival of every column that differs.
* If they must separate and prior data agree, at least one differing
  column must arrive.

These conditions suffice because a view is a tuple of labelled values.
They apply in any geometry with a fixed delivery rule.

For each column remove all forbidden intervals. If none was nonempty,
put the register at its writer. Otherwise their union is $[l,r]$
containing the writer. To the left, a point just below $l$ keeps every
receipt possible anywhere on the left. Choose it between $l$ and the
largest interval start strictly below $l$, or anywhere below if there
is no such start. Similarly choose a point just above $r$. Moving to the
chosen point on the same side can only add allowed receipts. Both
representatives have polynomial size in the rational input.

One Boolean variable selects the side. Each outstanding separation
is a disjunction of the side choices delivering some differing column.
Drop it if any such column arrives on both sides. An empty disjunction
means failure. This proves the reduction and membership in NP.
With two checkpoints, a column with any forbidden receipt has at most
one other checkpoint to serve. Pick the side serving it if possible.
Without a prohibition the writer's position serves all reachable
checkpoints. Thus no tradeoff remains. More generally, if the remaining
clauses all have at most two literals one can use 2-SAT.

**Why three suffice for hardness.** Start with two-colouring a
3-uniform hypergraph so every edge has both colours, the
[positive not-all-equal 3-SAT problem](https://arxiv.org/abs/2412.03395).
One writer at 0 uses distinct rational slots during $[0,1/10]$.
The three readers are at $-3,1,3$ and the deadline is 5.

A row is $(e,z)$ with $e$ an edge and $z$ a bit. Send a binary
identifier of $e$ and one bit $x_v$ per vertex, equal to $z$ on the
vertices of $e$ and zero elsewhere. The middle reader must learn
exactly $e$. Both outer readers must learn the full row.

Discard isolated vertices. For every $v$ there is an edge on which
$x_v$ varies with $z$, so the middle reader must receive none of
these bits. No bit can reach both outer readers and miss the middle
one, by the interval formula. To distinguish $(e,0)$ and $(e,1)$,
each outer reader must therefore get a different vertex of $e$.
Colour a vertex by the side receiving it, assigning unused vertices
arbitrarily. This gives the required colouring.

Conversely place the identifier registers at 0, the left colour at
$-3$ and the right colour at $7/2$. These placements give exactly
the desired views with strict margins. The construction is polynomial.
$\square$

This hardness uses a promise on the written values. If all the players
can freely change those values, rows violating the promise must be
included as well. The instance then changes.

## Reproduction and context

Run `./check.sh knowledge disclosure`. The
[line solver](../checks/knowledge_check.py) accepts a table of sends,
checkpoints, plays, desired labels and optional prior labels. It returns
a rational placement or `None`. Its finite tests compare 400 instances
with exhaustive interval search and 127 hypergraphs with exhaustive
two-colouring. [Lean](../papers/LEAN.md) checks Theorems 1 and 2 (the
bound in Theorem 2, without sharpness). The complexity proof is on paper.
The [disclosure checker](../checks/disclosure_check.py) also compares
commutation, the component test and both worst depths on all 70,499
nonempty tables of allowed pairs with $2\le m\le4$ and $1\le n\le m$.

For example, from the repository root run

```sh
.venv/bin/python -B - <<'PY'
from itertools import product
from checks.knowledge_check import synthesize

plays = list(product((0,1), repeat=2))
goals = [[y for x,y in plays], plays]
print(synthesize([(0,0), (0,4)], [(1,12), (1,18)], plays, goals))
PY
```

The two sends and two checkpoints are $(\text{position},\text{time})$
pairs. The goals ask Bob to distinguish exactly $y$ at the first
checkpoint and both bits at the second. The solver returns one
possible pair of register positions. The schedule in the opening
table is another solution.

* [Halpern and Moses](https://arxiv.org/abs/cs/0006009) explain the
  role of timing and delivery assumptions in common knowledge.
  [Ben-Zvi and Moses](https://arxiv.org/abs/1203.5399) study knowledge
  at agent-time pairs. The public clocks and guaranteed delivery times
  above matter. A protocol with uncertain delivery is a different model.
* [Su, Sattar, Lv and Zhang](https://arxiv.org/abs/1401.3472) use
  allowed assignments and observable variables to represent knowledge.
  Here the choice of one register position constrains the observable
  variables at many checkpoints together.
* [Fourny](https://arxiv.org/abs/2004.11217) takes earlier decisions
  in a player's timelike past to be visible in spacetime games with
  perfect information. Here the trip through the register matters even
  for timelike pairs.

No priority claim is intended.

## Adding a local device

Keep the actual register schedule, written values and observations.
Suppose each reader now **retains its old record** and appends an
outcome produced locally using that record. The devices may share
randomness or an entangled state initially independent of the play.
There is no communication between devices, no discarded trials and
no change to the inputs. Consider a single round of local processing.

For any group, the joint support of its extra outcomes depends only
on the group's original records. Classically this follows by fixing
the shared randomness. Quantum mechanically it is no-signalling for
the group, obtained by summing over measurements outside the group.
See [Beckman et al.](https://arxiv.org/abs/quant-ph/0102043) on local
operations and [Bostelmann, Fewster and Ruep](https://arxiv.org/abs/2003.04660)
on the importance of physical locality for relativistic measurements.

Every alternative with the same original group record can therefore
reproduce the extra outcomes too. No different original record can
match. By [the projection criterion](DISCLOSURE.md#what-is-being-compiled),
all nested, distributed and common knowledge **about the original
play** is unchanged. This says nothing about facts naming the new
outcomes or about the knowledge inside a quantum device. See
[D'Hondt and Panangaden](https://arxiv.org/abs/quant-ph/0507176) for
epistemic logic in distributed quantum systems. If the sender can
change the encoding itself, [the message budget matters](KNOWLEDGE-COST.md).

### When the record itself is a qubit

Fix seven sites and give each one a carrier. One sender chooses
a classical message. Together the seven can identify it without
error. No possible outcome on any five may rule out any message.
This permits [three messages with bits and sixteen with qubits](LOCAL-STATES.md).
Require instead that the five see the same probabilities for every
outcome, and the counts become two and eight. Each set can make
an arbitrary joint measurement in a separate experiment. The
condition on possibilities answers a question about knowledge
of the input alone. It leaves room for evidence that makes one
input far more likely than another.

If a deadline on a [circle](CIRCULAR-STATES.md) restricts the
tests to five consecutive sites, both conditions give four
messages with bits and sixteen with qubits. This time the
allowed groups have changed. The two carriers still use the
same sites and the same schedule.

## What carries over to a game?

The original [pattern experiment](PATTERNS.md) asks whether some layout
and schedule produce a given read outcome. A global protocol might
instead specify, at each choice, which histories the player may tell
apart. One apparatus must serve every play, including deviations.
For instance let Bob win for guessing $x$ at time 12. An early peek
can change his winning chances even if the public reveals are identical.

In a finite game with a fixed sequence of decisions, fix the legal
actions, chance moves and their laws, and payoffs. Compare two
deterministic observation rules on the same histories. Identical
partitions at every decision give the same strategies up to renaming
records. Indeed a decision rule is precisely a function on histories
constant on each information class. Matching these functions gives
the same play distribution by induction through the decisions, also
for unilateral deviations. In this setting equilibria transfer.

This argument uses every decision and every legal history. It does
not establish an equivalence for arbitrary programs with private
branching, optional reveals or new random observations. In particular,
[a randomized encoder may give players an extra way to coordinate](DISCLOSURE.md#an-extra-way-to-coordinate)
while exactly preserving all knowledge formulas about the original
inputs.
