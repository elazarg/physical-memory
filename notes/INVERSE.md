# How much of a shared memory can its histories reconstruct?

In the [shared-location model](LADDER.md) with positive round trips,
two threads and three locations, or three threads and two locations,
suffice even with **tagged reads alone**. These sizes are sharp.
[Two of each](TWOBYTWO.md) can hide a continuum of different ratios
even with every landing order given. With at least three of each,
[two positive round trips anywhere](#allowing-zero-delays) suffice.
There is just one kind of exception at these sizes.

## What is observable

Use a fixed table of nonnegative delays. A thread $i$ at time $t$ writes
to location $x$ at effective time $t+\omega_{ix}$ or reads its state at
$t-\rho_{ix}$. A read returns the latest earlier write by its own thread
to this location if that write is still ahead of the read's view. This
is local forwarding. Otherwise it returns the latest write in the view,
including a write exactly at the view time. Landings at one location
are strictly ordered. Each thread has a strict program order.

Compare two kinds of data, in each case for all finite programs.
**Tagged reads** give the source of each read, using a different value
for every write and the initial state. **Full executions** give in
addition the landing order, even for writes that no read returns.
Both allow repeated use of a location.

**Theorem.** Suppose every round trip $u_{ix}=\omega_{ix}+\rho_{ix}$
is positive. If the table has at least two rows and two columns and
at least one dimension is at least three, the following are equivalent.

1. Every tagged outcome of the first table occurs in the second.
2. The tables give the same tagged outcomes.
3. The tables give the same full executions.
4. For some $a>0$ and offsets $p_i,q_x$ we have

$$
\omega'_{ix}=a\omega_{ix}+q_x-p_i,\qquad
\rho'_{ix}=a\rho_{ix}+p_i-q_x.
$$

It suffices to observe experiments on subarrays of sizes $2\times3$
or $3\times2$. With full executions each experiment can keep the role of
every cell fixed, so a given thread only writes or only reads each
particular location in that experiment. With tagged reads this still
works for three threads. With two, one cell may need both roles.

In particular, if both tables are symmetric between reads and writes,
one recovers the whole table up to scale. There is no triangle
inequality assumption.

**Easy direction.** Map issue times to $at+p_i$ and effective times
to $am+q_x$. All order comparisons at the same thread or location,
including pending-write comparisons, survive.

## A reusable comparison

Fix the roles, with at least one writer per location. Use the signed
shift $s_{ix}=\omega_{ix}$ for a writer and $s_{ix}=-\rho_{ix}$ for a
reader. There is no forwarding in this subexperiment. Regard the table
as a bipartite graph on threads and locations. Traversing $i$ to $x$
has weight $s_{ix}$ and the reverse traversal has weight $-s_{ix}$.

**Walk lemma.** One can tell whether any closed walk has negative total
weight. Make a separate operation for each edge traversal. At each
thread join require the first issue to precede the next. At a location
join require the first effective point to precede the next as follows.

| First, next | Evidence required |
|---|---|
| Write, write | First precedes next in landing order |
| Write, read | Read returns this write or a later one |
| Read, write | Read returns the initial value or a strictly earlier write |
| Read, read | Add a marker write that the first misses and the second sees or passes |

The marker uses any designated writer of that location. These conditions
are a finite union of full histories. Unspecified local orders and
returned versions may be chosen freely. Write-to-read comparisons can
be weak. Every thread join is strict, so adding the inequalities gives
strict negativity.

Conversely distribute the negative of the weight as positive gaps at
all joins. Starting with any time, traverse each edge by its signed
shift and each join by its gap. This closes exactly. Insert markers
strictly inside their gaps, computing their issue times by subtracting
the write delay. Perturb operation times slightly to remove incidental
ties, preserving all gaps. Sorting the resulting times gives valid
local and landing orders. Other writes may intervene, which is why
the test accepts a later version. No fresh locations are needed.

For two closed walks $P,Q$ with a common starting point, the walk
$P^m(Q^{-1})^n$ tests $m w(P)<n w(Q)$. Reverse orientations as needed.
The signs and these rational comparisons determine the two sums up
to a common positive factor, including ties and zero. This transposes
the [clock-free delay argument](NOTES.md#what-all-untimed-tests-determine)
to reusable locations. In particular a rectangle has weight

$$
s_{ix}-s_{jx}-s_{iy}+s_{jy}.
$$

## Three columns or three rows

For **two threads** $i,j$, associate three marked numbers to each column
$x$. These are the possible differences $s_{ix}-s_{jx}$.

| Roles at $x$ | Number |
|---|---|
| Both write | $g_x=\omega_{ix}-\omega_{jx}$ |
| $i$ writes and $j$ reads | $H_x=g_x+u_{jx}$ |
| $i$ reads and $j$ writes | $L_x=g_x-u_{ix}$ |

For **two locations** $x,y$ use rows instead, with numbers
$s_{ix}-s_{iy}$ given by

$$
g_i=\omega_{ix}-\omega_{iy},\quad
H_i=g_i+u_{iy},\quad L_i=g_i-u_{ix}.
$$

**Calibration lemma.** Take three triples $L_i\le g_i\le H_i$,
at least two of positive width. Suppose we can compare differences
between three selected numbers, one per triple, whenever two choices
are complementary (one $H$ and one $L$). This recovers all the numbers
up to one positive affine map. It works for just the outer numbers too.

Choose $H_i>L_j$ on the two wide triples, swapping them if necessary.
Use these as anchors. For any choice $v$ on the third triple $k$ the
strict rational comparisons of $v-L_j$ with $H_i-L_j$ determine
$(v-L_j)/(H_i-L_j)$. Inclusion of the strict tests suffices, including
when the ratio is zero. At least one of $H_i\ne L_k$ and $H_k\ne L_j$
holds since both equalities would give $L_k>H_k$. That complementary
pair recovers the other original triple. Of the two triples now known,
at least one is wide, so they too have an unequal complementary pair.
Use it to recover the remaining triple.

**Application.** Differences of selected numbers are rectangle weights
and can be compared by the walk lemma. For rows the complementary
roles supply a writer and a reader at each location. For columns every
choice gives a writer. Further triples can use the same two anchors.

In both cases differences within each triple recover the round trips
up to scale. Differences between the both-write entries recover all
write rectangle sums on that subarray with the same scale. For larger
arrays take all pairs of threads if there are at least three columns,
or all pairs of locations otherwise. The scales agree on overlaps
because any common round trip is positive and the pairs are connected
by such overlaps.

Subtract $a$ times the original write table from the second. Every
rectangle sum of the residual table $B$ vanishes. Fix a thread $0$
and location $z$. Then $B_{ix}=B_{iz}+B_{0x}-B_{0z}$, precisely
$q_x-p_i$. The recovered round trips give the opposite offsets for
the read table. This proves the theorem for full executions.

**Hiding the landing order.** Whenever a location has a designated
reader, insert a read by it for every write at that location. Choose
its view time strictly between the landing and the next one, or after
the final landing. There is such a time because the sequences are
finite. Translate it to issue time, avoiding all local ties. Sort the
extra reads into program order, taking the finite union of possible
insertions. Seeing every tag in that order forces exactly the requested
landing order since the designated reader never writes there and its
view advances. Deleting the extra reads preserves the original outcomes.
With three threads and two locations the complementary anchors always
provide such readers. Apply that argument to each pair of locations,
aligning scales at common round trips. Equivalently, for three or more
locations a spare third thread can observe a two-thread experiment.

## Two threads can observe their own landing comparisons

With two threads the both-write number $g_x$ seems to require an
outside observer. It is enough to observe a **single direction** of
landing comparison, repeated with enough space between repetitions.

First apply the calibration lemma to the outer numbers $L_x,H_x$ of
every column. Each column has one writer, so its order is already known.

Fix $x$. On two other columns choose outer numbers $b,c$ with $D=c-b>0$,
interchanging the columns as necessary. Use these fixed roles throughout.
Orient a rectangle $R$ of weight $g_x-b$ so its traversal at $x$ goes
from $i$ to $j$. Let $S$ be the rectangle of weight $D$ on the two
other columns, based at the same thread. For $n>0$ and integer $k$
test the sign of
$$
 n(g_x-b)-kD.
$$
The walk lemma supplies both strict tests. We need each negative witness
to be readable from tags. Write the walk for the displayed weight as
$$
 (R S^m)^n\, S^{-(k+nm)}.
$$
Negative powers mean reversal. For the opposite test reverse the
whole walk. In either direction the only comparisons at $x$ are
between two writes, always in the same direction.

**Why the detour works.** Take $m$ large enough that
$g_x-b+mD>\max(u_{ix},u_{jx})$. With zero join gaps in the repeated
part, successive pairs of landings at $x$ are separated by exactly
this amount in absolute value, in reverse time order for the reversed
walk. For a negative total weight, put arbitrarily small positive
gaps throughout that part and spend the remaining slack at the join
closing the walk, outside the pairs. The pairs stay separated by
more than either round trip, including after small perturbations.

For each required comparison $U<V$ at $x$, let the writer of $U$
read the tag of $V$ just after $V$ enters view. This is after issuing
$U$ and before issuing its next write at $x$, because the gap to the
next pair exceeds its round trip. There is no intervening landing.
Conversely any such read after issuing $U$ forces $U<V$ by forwarding,
even in a completely different schedule. Inserting just these reads
therefore certifies every required comparison. At the other locations
the original single-writer tests still apply.

Even the choice of $m$ needs only the outer numbers. Take any
nonnegative integer with $L_x-b+mD>H_x-L_x$. Each individual witness
is finite and transfers with its tags. This recovers $(g_x-b)/D$ by
rational cuts, hence every middle number on the same scale. In fact the
argument for both array sizes needs only **inclusion** of the tagged
outcomes. All strict rational comparisons then transfer, forcing the
same ratios.

**Why some mixing matters.** With fixed roles and two threads, a
both-write column has no reader and can be deleted when observing
only tags. Its operations can always be reinserted in open issue gaps.
Thus only the outer numbers occur in these tests. For example start
with all delays 2, increase $\omega_{ix}$ by 1 and decrease $\rho_{jx}$
by 1 at a single column. Both outer numbers stay fixed everywhere and
the round trips change by different factors. The single-writer columns
give exactly the same tests because all the cross-thread effective-time
differences there are unchanged.

## Allowing zero delays

**Corollary.** On tables with at least three threads and three locations,
tagged outcomes and full executions give the same equivalence relation
even with zeros. Two tables agree exactly in the following cases.

* They differ by scale and offsets as above, or
* in both tables all delays vanish except for a positive write delay
  and a positive read delay at the same single thread-location pair.

Call a cell active if its round trip is positive. The proof uses just
two observations about small subarrays.

* A $2\times3$ subarray works if two columns contain active cells.
* A $3\times2$ subarray works if two rows contain active cells.

Indeed, a triple has positive width exactly when its column or row
contains an active cell. This is why the calibration lemma only asks
for two wide triples. The detour still works for every middle number
since the other two columns include at least one of positive width.
These small-array conclusions use only inclusion from the first table.

Any two active cells fit together in such a subarray. Use two rows
and three columns if their columns differ, and three rows and two
columns otherwise. Thus all active round trips have one common scale
$a$, and the second table has at least two active cells too. Reversing
the comparison shows that the active sets agree.

Again let $B=\omega'-a\omega$. It vanishes on inactive cells by
nonnegativity. Every rectangle with at least two active cells has
zero sum in $B$ by extending it to one of the small subarrays above.
For a rectangle with a single active cell $(i,x)$, if another active
cell meets its rows or columns, adjoin that cell's column or row.
Otherwise take any other active cell, replace the row other than $i$
by its row and adjoin its column. The replacement preserves the sum
$B_{ix}$ since both replaced entries and their replacements are zero.
This proves every rectangle identity. The same subtraction as before
gives the offsets.

It remains to compare tables with at most one active cell each.
On two threads $i,j$ and two columns $x,y$, let $i$ write first
$x$ then $y$, and let $j$ read the new $y$ then the initial $x$.
This is possible exactly when
$$
 \omega_{ix}+\rho_{jx}>\omega_{iy}+\rho_{jy},
$$
by placing the two issues on each thread sufficiently close together.
If the active cells differ, choose two rows and columns including one
and avoiding the other, possible since both dimensions are at least
three. The test in one of the two thread directions distinguishes them,
and likewise distinguishes one active cell from none. At a common
active cell the two directions tell separately whether the write and
read delays are positive. If only one is positive it is determined up
to scale. If both are positive use the [change of time below](#where-the-converse-breaks).

## Finite resolution

For the fixed-role tests with full executions, orient two nonzero rectangles and order them
so their weights satisfy $0<A\le B$. To bracket $A/B$ to width $1/k$,
compare $kA$ to $jB$ for $0\le j\le k$ by binary search. A walk uses
at most $8k$ operations plus at most $4k$ markers. Observing every
landing at most doubles this bound. These are bounds on the size of
individual histories. They presume access to exact possibility verdicts
for a finite disjunction of histories. They give no bound on how often
a physical apparatus will exhibit a witness.

**The linear dependence on precision can be necessary.** In a symmetric
two-thread, three-location table, set every distance to 1 except
$d_{1x}=1+\epsilon$, with $0<\epsilon<1$. These are metric tables by
the bipartite shortest-path construction. At $x$ and $y$ let both
threads write, and at $z$ let thread 1 write and thread 2 read. The
three column differences are $\epsilon,0,2$, so the two rectangles
measure $\epsilon/2$ and the preceding upper bound applies.

In **any** test of size at most $n$, even with mixed roles and
forwarding, the [fixed-table criterion](FORWARD.md#why-seven-is-the-last-size-with-no-advantage-from-motion)
reduces feasibility after coherence to signs of simple cycle sums.
Each is $m+k\epsilon$ with integers $m,k$ and $|k|\le 2n$, since
each edge contributes at most two signed distances. All these signs
are constant on $0<\epsilon<1/(2n)$. In particular $1/(8n)$ and
$3/(8n)$ are indistinguishable there. Measuring this normalized
ratio to worst-case error $\delta$ therefore needs histories of
length of order $1/\delta$ on this family. The bound concerns the
longest individual history and holds even with unlimited trials.

## Where the converse breaks

**One location or one thread.** With one location every execution is
coherent, and any coherent execution can be spaced out in a sequential
order with gaps greater than all round trips. With one thread the
latest earlier write always wins. These histories have no quantitative
resolution.

**One delayed connection.** On an arbitrarily large table let all
entries be zero except a single pair $(i,x)$ with positive write and
read delays $b,c$. All positive choices of $b,c$ give exactly the same
histories. For at least two rows and columns, $(3,2)$ and $(6,1)$ are
inequivalent under the displayed transformations. The write rectangle
through that cell scales by 2, the round trip by $7/5$.

To prove the stronger equivalence, take a realizing schedule. Form the
union $U$ of the intervals $[t,t+b]$ of all special writes. Change time
by a continuous increasing piecewise linear map $F$ of slope $b'/b$ on
$U$ and $c'/c$ off $U$. Apply it to every issue time. All writes now
land at the image of their old landing, so the landing orders and every
ordinary read are preserved.

For a special read at $t$ let $L$ be the landing of its latest prior
own write, or $-\infty$ if absent. Its answer is the latest write at
the **cutoff** $\max(L,t-c)$. There is no special write interval
inside $(L,t)$ if $L<t$. If $L\ge t$, the pending answer is immediate.
Otherwise $F$ has slope $c'/c$ from $L$ up to $t$, so

$$
\max(F(L),F(t)-c')=F(\max(L,t-c)).
$$

This covers ties and the case without prior own writes. The inverse
construction exchanges the two choices. Local forwarding hides exactly
the part of the read window where this change of clock is nonlinear.

**The positive two-by-two case.** With roles fixed within an experiment,
each choice gives at most the sign of one rectangle. Indeed the signed
shifts with that choice are equivalent up to row and column offsets and
a scale whenever those signs match. There are only finitely many sign
patterns. With arbitrary mixtures this argument no longer applies.
The [two-by-two theorem](TWOBYTWO.md) gives positive tables that
remain indistinguishable, and a family of mixed-role tests that can
measure integer thresholds. A full classification remains open with
two of each, and for some partially zero tables with just two threads
or just two locations.

## Checks

Run `.venv/bin/python -B checks/inverse_check.py`.
The [checker](../checks/inverse_check.py) exercises 4,104 repeated rectangle
comparisons, including 478 ties. It replays the negative cases with
1,280 marker writes in total and checks the decoded conditions from the
resulting histories. It recovers landing order from inserted reads on
1,035 histories and certifies 160 comparisons by the earlier writer,
half with one instantaneous column. It checks the overlap argument on
all $3\times3$ active sets, the 28 message-passing signatures with
at most one active cell, and 500 schedules under the nonlinear change
of time. The [two-by-two checks](TWOBYTWO.md#finite-checks)
are separate. The proofs supply the impossibility direction.
