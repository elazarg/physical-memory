# Two threads and two locations can hide a positive delay ratio

The last positive case in [the fixed-table inverse problem](INVERSE.md) has
a negative answer. Fix the threads $A,B$ and locations $x,y$ for all runs.
All delays are constant, finite and positive. Observe program order, the
source of every read (including the initial value), and the complete landing
order at each location. Allow arbitrary reuse and local forwarding, including
both reads and writes by both threads at both locations.

**Theorem.** Suppose the write delays satisfy
$\omega_{Ax}-\omega_{Bx}=\omega_{Ay}-\omega_{By}$.
Let the round trips, indexed by *reader* and location, be

$$
\begin{array}{c|cc}
 &x&y\\\hline
 A&p&q\\
 B&q&p
\end{array}
\qquad (p,q>0).
$$

All tables with $1<q/p\le 2$ give exactly the same finite executions.
Within this family, even tagged reads alone separate this interval from
every ratio outside it.

To simplify the proof, make all write delays equal to a common positive
number smaller than both round trips. This is just a change of
[clock offsets](INVERSE.md#what-is-observable) because the difference
of the two rows is constant. The read delays are the round trips
minus this number. In these coordinates, write order at a location
agrees with issue order.

For example, set every write delay to 1 and use $(p,q)=(3,4)$ or $(3,5)$,
subtracting 1 from each entry to get the read delays. No common scale and
clock offsets relate the tables, since these preserve ratios of round trips.
Even the directed triangle inequalities through three links hold in both
examples. Each write costs 1 and each read costs between 2 and 4, so neither
kind of link has a shorter detour. The tables are asymmetric. The theorem
leaves open identification with symmetric delays.

## What mixed roles can measure

For any integer $k\ge 1$ the following test asks whether $kp<q$.
Use distinct tags. Each thread runs its column from top to bottom.

| A | B |
|---|---|
| Read $b_1$ from $x$ | Write 1 to $y$ |
| For $i=2,\ldots,k$, write $a_i$ to $x$, then read $b_i$ from $x$ | For $i=1,\ldots,k$, write $b_i$ to $x$ |
| Read the initial value of $y$ | |

Write $t_i$ for the issue of $b_i$. For $i\ge 2$ seeing $b_i$ forces
$a_i$ to land before it, by forwarding. Each read of $b_i$ is at least
$p$ after $t_i$, since both writers have the same delay at $x$.
Hence $t_{i+1}>t_i+p$.
The entire interval from $t_1$ to the last read of $x$ is inside the
two operations at $y$, less than $q$ apart. Conversely, take
$t_i=(i-1)(p+3\epsilon)$, issue each $a_i$ at $t_i-\epsilon$ and
read $b_i$ at $t_i+p+\epsilon$. Issue the operations at $y$ at
$-\epsilon$ and $t_k+p+2\epsilon$.
Small enough $\epsilon>0$ works. Taking $k=1,2$ proves the separation.

The same program on an arbitrary fixed table tests
$k u_{Ax}<g_x-g_y+u_{Ay}$, where $u$ is the round trip and
$g_z=\omega_{Az}-\omega_{Bz}$. Indeed add $g_x$ to A's issue times
when measuring them on B's clock. This aligns the writers at $x$,
so each step still costs $u_{Ax}$. In these coordinates the time
allowed at $y$ is $\omega_{By}+\rho_{Ay}+g_x=g_x-g_y+u_{Ay}$.
Thus allowing mixed roles goes beyond comparing the signs of the
fixed-role rectangles. For instance $q/p=2$ and $q/p=3$ in the
displayed family give identical signs but the test with $k=2$
distinguishes them.

## Look only at the first failing cycle

Here is a useful reduction for fixed tables. Work in **issue times**.
After the [coherence check](FORWARD.md#eliminate-forwarding-choices), draw
the following edges, each giving a strict lower bound on the time of its
head minus that of its tail. For the displayed family the weights are

| Edge | Weight |
|---|---:|
| Any earlier operation to any later one on its thread | 0 |
| Earlier to later landing on the same location | 0 |
| External source write to its read | $+d$ |
| Read to any other thread's write later than its source in landing order | $-d$ |

Here $d$ is the reader's round trip at that location. Same-thread edges
of the last kind are redundant by coherence. The positive edges may
originally be weak, but cannot form a cycle alone. Every cycle must
therefore have negative sum, which also suffices by adding a small slack
and solving the difference constraints. This is the
[fixed-table criterion](FORWARD.md#why-seven-is-the-last-size-with-no-advantage-from-motion).

**Boundary lemma.** Fix one full execution and vary the delays
continuously from a table realizing it.
At the first failure some simple cycle has weight zero and all have
weight at most zero. Take a cycle of weight zero with as few edges
between threads as possible. Give all operations times satisfying the
nonstrict bounds, for instance by longest paths from a new source.
Every edge of the chosen cycle is tight. Contract its runs of thread
order into visits, keeping the order of operations within each visit.
It now visits each pair (thread, time) at most once.

Indeed there are only finitely many simple cycles. If two visits were
at the same time on one thread, take an operation in each. The
program-order edge from the earlier to the later is tight and shortcuts
a part containing a change of thread. The resulting cycle is tight
and has fewer changes. This argument works for general fixed delays
with the appropriate issue-time weights.

## Intervals of tight reads

Draw each nonzero edge of this cycle as an interval from the write
time $s$ to the read time $s+d$, with sign $+$ if the cycle follows
it forward and $-$ if backward. Call $s$ its start in either case.
All other edges stay at one time.

Three facts about these intervals will be used.

1. **Balance.** At each time the signed number of intervals starting
   equals the signed number ending. This follows by summing the incoming
   and outgoing edges at that time, including both threads.
2. **Overlap.** For either sign, every prior own write of the reader to
   this location lands before the indicated write, by coherence.
   So it has issue time at most $s$, even in the nonstrict schedule.
   There can be no write by the reader to that location in the open
   interval, or at its right end before the read in program order.
   In particular intervals with different readers at one location
   cannot overlap in their interiors. For unequal starts the later write
   would be forbidden, and for equal starts each write would have to
   precede the other in landing order.
3. **Two lengths.** When a $p$ and a $q$ interval overlap in their
   interiors, they have different locations and hence the **same
   reader**, by the table. In such an overlap all intervals present
   have that reader. For either length there is at most one interval
   with a given start there. Two in the same direction would repeat
   a visit, and opposite directions between the same two visits would
   be the whole cycle with weight identically zero. Such a cycle was
   already impossible at the feasible table.

Here and below a signed count of zero can usually hide cancellation.
Fact 3 rules this out for intervals meeting one of the other length.
For example, if a $q$ interval crosses a time $v$ in its interior
and a $p$ interval ends there, just to the left of $v$ both lengths
are present. A signed count of zero of $q$ endings there means there
is no such ending.

**An endpoint forces a write.** Suppose a $q$ interval crosses $v$
and a $p$ interval ends at $v$, with no other interval ending there.
The $p$ interval must be positive. Its reader must write at $v$ to
the location of the $p$ interval, so no other $p$ interval can cross $v$.
Indeed the other edge of the visit on that reader must involve a write
on the reader's thread (a landing comparison or the start of another
interval). The $q$ location is blocked. A write at the $p$ location
can only follow the read, forcing the sign. The same assertion holds
with the lengths interchanged. In particular a lone negative ending
cannot be crossed by an interval of the other length.

## Why no fraction strictly between one and two is a boundary

Write $P(s),Q(s)$ for the signed starts of lengths $p,q$. They have
finite support, and balance says

$$
 P(s)+Q(s)=P(s-p)+Q(s-q).
$$

We show that for $p<q<2p$ both total signed counts vanish. For $q=2p$
the total for $p$ is nonnegative. The following argument groups the
nonzero entries of the two lists in time order.

Start at the first time $t$ with a nonzero entry. The starts sum to zero,
so there is one of each length with opposite signs. At $t+p$ the short
one ends inside the long one, with no other ending. Indeed there is
no signed $q$ ending, and Fact 3 excludes cancellation. By the endpoint
argument the signs at $t$ are $P(t)=1,Q(t)=-1$.

More generally we will be in the following situation, initially with
$h=t$.

- A negative long interval starts at $h$.
- At $h+p$ the signed endings are either one positive short (the initial
  step), or one positive long (a continuation), with zero of the other
  length.

**No short interval can start strictly between $h$ and $h+p$.**
It would cross $h+p$ while the negative long interval is present.
In the initial step this violates the forced write. In a continuation
there would be a lone positive long ending inside a short interval,
forcing a write at the long location while the negative long interval
still blocks it. In both cases Fact 3 makes the signed counts exact.

At $h+q$ the signed long ending is $-1$. When $q<2p$ no short
interval ends there, since its start would lie strictly between $h$
and $h+p$. No short interval can cross this negative ending either.
If one did, Fact 3 would make this a lone negative ending.
Together the two exclusions rule out every short start in $(h,h+q)$.
For $q=2p$ the same reasoning works unless a short interval starts
exactly at $h+p$.

To spell out the bookkeeping, at the start of each step the only
unaccounted signed endings through $h+q$ after $h$ are the positive
one at $h+p$ and the negative one at $h+q$. In the initial step this
holds for the starts so far. In the absence of new short starts, new
long starts cannot end that early. Balance thus gives

$$
 Q(h+p)=1,\qquad P(h+q)+Q(h+q)=-1
$$

and no other nonzero starts in between. At $h+q$ the sum $-1$ must
be a single $-1$ in one list, since if both lengths start together
each count is at most one in absolute value.

- If $Q(h+q)=-1$, move $h$ forward by $q$. The positive long interval
  just started at the previous $h+p$ supplies the required positive
  ending at the new $h+p$.
- If $P(h+q)=-1$, finish the group. The two last starts end together
  with opposite signs. The group has one positive and one negative
  short start, and as many positive as negative long starts.

For the exception $q=2p$ with a short start at $h+p$, balance there
gives $P(h+p)=1,Q(h+p)=0$ by Fact 3. Finish the group right there.
Its last two intervals end together at $h+q$. This group contributes
two positive short starts and a net $-1$ long.

Each finished group satisfies balance by itself, so remove its entries
and repeat from the next nonzero start. Its last cancelling endings
occur at the last removed start plus $p$, strictly before the next
group's first short ending. Thus they do not affect the endpoint argument.
Finiteness ends the process.

Finally fix $p$ by scaling. A cycle with both totals zero has weight
zero for every $q$, impossible for a cycle at a first failure. At
$q=2p$ a zero cycle with positive short total has negative long total,
so it had **positive** weight just below $2p$, also impossible on
approach from a feasible table. This rules out a first failure anywhere
along a segment in $p<q\le 2p$, in either direction. $\square$

## Finite checks

Run `./check.sh inverse twobytwo`. The [two-by-two checker](../checks/twobytwo_check.py)
enumerates candidate tight cycles through 12 changes of thread, using
the visit and own-write restrictions directly. For a reduced ratio
$q/p$ a nontrivial zero sum requires at least $p+q$ changes, so there
are only eight ratios to check in $(1,2]$ at this bound. Only 2 admits
a nontrivial candidate, always with positive short total. The checker
also asks the original forwarding solver about 48 integer threshold
tests, half with unequal row differences, allowing every interleaving
of the two writers' landing orders. It transfers 120 sampled executions
among $q/p=4/3,5/3,2$ in both directions, preserving the read sources
and all landing orders.

Random schedules rarely come near a boundary, so the checker also goes
through all 262,422 full executions with four operations on one thread
and three on the other, using only the bounds on issue times. Each has
the same verdict for $q/p=61/60,3/2,2$. Exactly one tells $2$ from
$21/10$, the test above with $k=2$, and no execution of three and three
operations does. A separate program found the same constancy at seven
ratios in $(1,2]$ for all executions with eight or nine operations and at
least two on each thread. It is not kept here. The result for unbounded
programs is a proof on paper.
