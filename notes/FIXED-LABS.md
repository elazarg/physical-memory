# Every finite history at fixed laboratories

[CHANGING](CHANGING.md) uses a different spatial arrangement for each
experiment. How much does this matter? In a suitable changing universe
we can prescribe **all the sites**. The clocks can agree on the unit of
time and be synchronized. Only a start date and a common time scale
need to be chosen for a finite order.
If even the start date and duration of [one short clock](ONE-CLOCK.md)
are identified across tests, the inverse problem changes again.

## Statement

Fix a smooth connected closed manifold $X$ of dimension at least three
and any Riemannian metric $H$ on it. There exists **one** smooth
geodesically complete spacetime

$$
  -dt^2+\lambda(t,x)^2 H,\qquad 0<\lambda\le1,
$$

with the following property. In this one spacetime choose

* any finite partial order with a partition into chains,
* any **distinct** places $x_i$ for the chains, and
* any real numbers $u_e$ for the events with $u_e<u_f$ whenever $e<f$.

Then for some $t_0$ and $s>0$ place event $e$ of chain $i$ at
$(t_0+s u_e,x_i)$. Exactly the required pairs are strictly timelike
in the prescribed direction, and all incomparable pairs are spacelike.
The run can be arbitrarily late and arbitrarily short.

The vertical laboratories are timelike geodesics. Proper time on every
one is $t$, since $g_{tt}=-1$, $g_{ti}=0$ and $\Gamma^\mu_{tt}=0$.
Their distances can change. As in [CHANGING](CHANGING.md#what-counts-as-the-same-experiment)
the time slices are Cauchy and every signal arrives. All changes can
be confined to intervals of arbitrarily small total duration. This
theorem has no energy condition or uniform lower bound on $\lambda$.

There is also an [analytic version](#an-analytic-universal-history)
with the same universal property and geodesic completeness.

For example, fix three labs A, B and C. Each has one event at time
zero and one at time one in the proposed test. Each later event must
have heard from itself and the previous lab around the cycle, and
must still be missing the next. This is impossible with fixed symmetric
delays, since A would have to reach B faster than B reaches A over
the very same interval. It is one of the histories here. The equipment
does not move in the spatial coordinates.

## One finite experiment

Normalize the finitely many times into $(0,1)$ by a positive affine
map. We will choose a smooth $r(u,x)>0$ for the experiment in
$-du^2+r^2H$ on $[0,1]\times X$. It will be a large constant $R$ near
the ends. Two kinds of witness enforce the comparisons.

**For every required reach, a path.** Join the ends of each cover
$e\lessdot f$ on different chains by a spatial arc between their sites.
Use a separate arc for each cover, even between the same two labs.
The arcs are simple with interiors mutually disjoint and missing all
sites. To see this, insert one fresh vertex per arc in the multigraph.
Draw the resulting simple graph in a coordinate ball with vertices
on the [moment curve](ONEPOINT.md#copying-a-table-inside-a-ball).
Move its original vertices to the prescribed places by a diffeomorphism.
Indeed one can start in a ball missing the prescribed places, then
move one vertex at a time along a path avoiding all other marked points
by a succession of slides supported in coordinate balls. Use piecewise
smooth arcs with bounded speed.

Parametrize the arc from $e$ to $f$ by $u\in[u_e,u_f]$. Let $P$ be
the union of these finitely many **spacetime** paths. A sufficiently
small constant $r$ on $P$ makes them timelike. Vertical paths already
give all the comparisons within a chain. Transitivity does the rest.

**For every source, a barrier.** For each event $a$ form the upper set
$U_a=\{b:a\le b\}$. Construct a smooth function $F_a:X\to(0,1)$ with

$$
 u_e>F_a(x_i)\quad(e\in U_a), \qquad
 u_e<F_a(x_i)\quad(e\notin U_a)
$$

on each chain $i$. At the site itself this is just a threshold in a
finite list. We require in addition that its graph $u=F_a(x)$ meet
$P$ only where $F_a$ is constant on a spatial neighborhood.

Here is how to extend the thresholds. Along an arc from $e$ to $f$
use one constant on the middle part.

| Membership of $e,f$ in $U_a$ | Middle value |
|---|---|
| both outside | strictly between $u_f$ and $1$ |
| both inside | strictly between $0$ and $u_e$ |
| outside, then inside | $(u_e+u_f)/2$ |

The fourth case is impossible by transitivity. Keep the site values
near the ends and interpolate close enough to each end that **both**
values being blended stay on the required side of $u$. In the third
case the sole crossing is in the constant middle part.

For a smooth spatial extension take disjoint small neighborhoods of
the vertices and disjoint thin neighborhoods of the remaining portions
of the arcs. Allow overlap only near the ends, in the strict regions
just described. Assign the site and middle constants respectively.
Use a partition of unity there, with a further open set disjoint from
the graph drawing carrying value $1/2$. Near a crossing there is only
the middle constant. This also handles corners of a drawn arc.

**Make them hold together.** The compact sets
$$
 P \quad\text{and}\quad
 Q=\bigcup_a\{(F_a(x),x):x\in\operatorname{supp}dF_a\}
$$
are disjoint. Choose $R>1+\max_{a,x}|dF_a(x)|_H$.
Take $r=R$ away from a small neighborhood of $P$ missing $Q$ and the
end slices. Use a smooth cutoff to make $r$ a positive constant on $P$
small enough that $r|\dot x|_H<1$ on each path. Keep $r\le R$.

On the graph of every $F_a$ we now have $|dF_a|_H<r$. Thus every
future causal path points strictly into the side $u>F_a(x)$ at a
crossing. Indeed

$$
 \frac{d}{du}(u-F_a(x(u)))\ge 1-|dF_a|_H/r>0
$$

almost everywhere near the graph, by continuity of the strict bound.
This excludes a crossing in the other direction, also for nonsmooth
causal paths. Since $a$ starts strictly above its own graph, it cannot
reach any event outside $U_a$. Applying this to both ends of an
incomparable pair rules out even a light contact. This proves the
finite construction.

## One spacetime for all choices of sites and times

For a fixed finite order and chain partition, the parameters are
tuples of distinct sites and lists of normalized times in $(0,1)$
respecting the order. Each metric just constructed works on an **open
neighborhood** of its parameters. Timelike reach is open, and a miss
persists since the relevant barrier has strict slack at both endpoints.
Alternatively, extend with constant $r=R$ at both ends and use
closedness of causality. No path between marks can exit the slab.

The parameter space is second countable, so a countable subcover
suffices. There are countably many finite orders and chain partitions
up to relabeling. List the resulting metrics $r_j$ with repetitions,
each infinitely often.

Crucially, **shortening a time interval need not shrink its set of
admissible sites**. Choose $s_j>0$ as small as desired with $s_jR_j\le1$.
On an interval of length $s_j$, put

$$
 t=t_j+s_j u,\qquad
 \lambda(t,x)=s_j r_j(u,x).
$$

The metric pulls back to $s_j^2(-du^2+r_j^2H)$. This preserves the
whole neighborhood of parameters simultaneously. Near the ends
$\lambda$ is the constant $s_jR_j$ and we can join it smoothly to
one outside the interval, keeping $0<\lambda\le1$. Make the sum of the
interval lengths including transitions as small as desired. Leave
static gaps as in [the completeness proof](CHANGING.md#completeness).
That proof only uses smoothness, the upper bound and the lengths of
the gaps. The resulting history has all the stated properties.

There is a tradeoff with the small travel-time errors of CHANGING.
Even two prescribed far-apart places here can exchange signals in an
arbitrarily short interval. The uniform additive approximation in that
note allows the sites to be chosen afresh in tiny balls.

## An analytic universal history

Assume $X$ is a compact connected real-analytic submanifold of Euclidean
space, $\dim X\ge3$, and $H$ analytic. For any $\varepsilon>0$ the
laboratory theorem holds with an analytic factor and
$$
   0<\lambda\le1,\qquad
   \int_{\mathbb R}\sup_X(1-\lambda(t,\cdot))\,dt<\varepsilon.
$$
The integral replaces the support-length conclusion. An analytic
nonconstant factor cannot equal one throughout an open time interval.

In each finite slab choose $R>1+\mathrm e\max |dF_a|_H$ and path
value $\delta$ so small that $\mathrm e\delta |\dot x|_H<1$.
The barriers work even at $r/\mathrm e$, and the paths even at
$\mathrm e r$. Choose the open neighborhood of parameters using
timelike comparisons for $\mathrm e r$ and the endpoint inequalities
for the barriers. Then it works for every factor between these two
extremes. Thus the countable-subcover construction gives a smooth
$\lambda_0$ with every realization still valid after uniform error
of at most one in its logarithm.

Use intervals $I_j$ including transitions of total length less than
$\varepsilon/2$. Write $f_0=-\log\lambda_0=\sum_{j\ge1} f_j$ with
$f_j\ge0$ supported on $I_j\times X$. Set
$L_n=\sum_{j\le n}\int_{I_j}\sup_X|\partial_t f_j|\,dt$.
Put the first interval after time four and make the gap after
$I_n$ longer than $D+4+\exp(L_n+1)$, with $D>\operatorname{diam}_H X$.

Extend each $f_j$ to a smooth nonnegative compactly supported
function of time and ambient spatial coordinates by tubular projection
and cutoff, keeping the time support. Convolve each extension with a
Gaussian of a width chosen separately for $j$. Each result $g_j$
is nonnegative on real space and extends to an entire function
using the sum of squares in the kernel. Require
$$
 \|g_j-f_j\|_\infty+
 \int_{\mathbb R}\left(\sup_X|g_j-f_j|+
                \sup_X|\partial_t(g_j-f_j)|\right)\,dt
 <2^{-j}\min(1,\varepsilon/2).
$$
This follows by convergence of approximate identities. Translation
of the extension and its time derivative is continuous in both the
uniform norm and the time integral of the spatial uniform norm.
Also require $|g_j(z)|<2^{-j}$ on the complex ball $|z|\le j$.
The input's time support lies beyond $4j$, so for real $y$ in
that support the real part of $\sum_k(z_k-y_k)^2$ is at least
$8j^2$ on the ball. Shrinking the width gives both estimates.

The sum converges normally on complex compact sets. Restrict
$f=\sum_j g_j$ to the history and take $\lambda=\exp(-f)$.
The log bound preserves every experiment. The integral bound follows
from $|e^{-f}-e^{-f_0}|\le |f-f_0|$. For completeness use the
[geodesic estimate](CHANGING.md#completeness) with
$B(t)=\sup_X|\partial_t f|$. Its integral up to the far end of the
$n$th gap starting even at $-\infty$ is at most $L_n+1$.
Thus crossing successive gaps still takes infinite affine time, and
at times bounded above the speed stays bounded.

## What this gives for programs

* Use a separate fixed place for each thread and each register. Every
  [history](LAWS.md#setting) respecting the chain orders can be
  realized at those sites. Every outcome of any world can thus be
  copied by the [separator construction](HORIZONS.md#proofs), taking
  a strict completion of its finite pattern. This also preserves read
  sources and full landing orders when all signals arrive in the
  source. With horizons the conclusion here is about read values.
* This includes the exact [knowledge experiments](KNOWLEDGE.md#one-apparatus-for-all-plays)
  at distinct prescribed player and register sites in the constructed
  target. Replay the blocks of reads from that proof, then put each
  checkpoint between its two groups of reads. One placement works for
  all choices of the bits.
* The common affine timing assertion concerns the events of a strict
  order. Replacing an execution by its pattern can adjust issue times.
  Prescribed absolute deadlines, a prescribed date, or mandatory
  coincidences of laboratories are separate restrictions.

### Eight operations at four fixed places

Take [the two rounds of FORWARD](FORWARD.md#eight-operations-with-two-fixed-locations).
Here is a strict order that produces the same reads with a fixed place
for each thread and register. Each number is a relative time. A mark
on a register in the last two columns is a separator, which costs no
operation.

| Writer A | Reader B | Register x | Register y |
|---|---|---|---|
| 0 write x = 1 | 4 read y = 1 | 3 | 2 |
| 1 write y = 1 | 5 read x = 0 | | |
| 10 write y = 2 | 14 read x = 2 | 12 | 13 |
| 11 write x = 2 | 15 read y = 1 | | |

Take the order generated by the columns and just two further chains
$1<2<4$ and $11<12<14$, using times as names. The first makes the
first y visible. The second makes both writes of x visible at 14.
At 5 the reader's view of x is before 3, and the write at 0 has yet
to reach x at 3. Likewise the view of y at 15 is before 13 and the
second y has yet to reach y at 13. For any constant delay table, even
directed, the first round would require the route from A to B via y
to be faster than via x. The second would require the reverse.

## Which readers can hear each register?

Use the observation rule of [DISCLOSURE](DISCLOSURE.md#what-is-being-compiled).
Fix distinct places for one sender, any finite list of registers and
any finite list of readers. The sender releases all messages together.
Registers relay them immediately. The readers see just the labelled
replies that arrive by a common deadline. In this one changing history,
**every zero-one table of visibility can occur**, by choosing a common
release date and elapsed time. Neither the places nor the shapes of the
laboratories' worldlines need to be selected to fit the table.

Use a release $S$ at relative time zero, two marks $L_j<A_j$ at
times one and two on each register $j$, and observations $B_i$ at
time three. Generate an order by

$$
 L_j<A_j,\qquad S<A_j,\qquad S<B_i,\qquad
 A_j<B_i\ \text{when entry }(i,j)\text{ is one}.
$$

The landing on $j$ is strictly after $L_j$ and before $A_j$. For
a zero entry even $L_j$ misses $B_i$, since there is no path from
$L_j$ to $B_i$. For a one entry even $A_j$ reaches $B_i$. Both
brackets matter. The schedule works for every choice of the messages.
The direct signal from $S$ can reach all readers. The information
restriction concerns what records they inspect.

For example, take the [private-bit task](PRIVATE-BITS.md) with
$n\ge2$ readers, private randomness at the sender, unrestricted word
length and no requirements on pooling. The exact minimum number of
distinct register sites here is

$$
 \min\{m:\tbinom{m}{\lfloor m/2\rfloor}\ge n\}.
$$

Indeed the sets of sites heard by the readers must form an antichain,
since anyone who sees all of another's replies learns their bit.
Sperner's theorem bounds the size, and choosing distinct middle-layer
subsets attains it. Send independent parity shares of each reader's bit
over the sites in its set. Other readers each miss at least one share,
so every completion of their unknown bits remains possible. This
antichain bound and coding argument are [known for abstract access
sets](https://arxiv.org/pdf/1801.04384#page=3). The geometric step is
that every such family is available at the same fixed places. For
six readers, four sites suffice by using the six pairs. With
deterministic messages six sites are necessary and sufficient, since
a record shared by two readers must be a function of each of their
independent input coordinates and is therefore constant.

## Checks

The proof is on paper and unrefereed. It takes the moving routes
suggested in [HOLOGRAPHY](HOLOGRAPHY.md#more-dimensions-order-alone-excludes-nothing)
and uses separating graphs to rule out all shortcuts.
`./check.sh fixed_labs` [checks](../checks/fixed_labs_check.py)
the finite certificates for every order labelled by a linear extension
through five events, with all 3,817 chain partitions and two choices
of times each. It also checks all 64 directed two-layer tests on three
sites, the eight-operation example, all three-by-three visibility
tables and all 4,096 plays of the six-reader code. It does not
construct a smooth spacetime.
