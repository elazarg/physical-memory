# One release date or arbitrarily many

A sender knows one bit. Two readers at the ends of a horizontal
segment may compare what they heard. They must still be unsure.
The readers on the perpendicular bisector must learn the bit.
**In the Euclidean plane this can take a separate release date for
each intended reader.** If the two ends are tested only individually,
one date works, however many readers lie on the bisector.

More generally, fix the sender anywhere in a metric space and a bound
on pool size. If *any* uniform finite date bound works, every finite
causally consistent request works at time zero. Otherwise **every
positive integer occurs as an exact minimum**. We also give a sharp
bound in terms of the number of inputs and sites, a matching formula
for [interval audiences](#interval-audiences), and the
[worst timing loss](#keeping-only-a-few-dates) with a limited calendar.

## What is fixed

Use the [release model](RELEASES.md#setup). The sender at $p$ learns
the input $h$ in a nonempty finite set $H$ at time zero. Every input
is possible. All parts are stationary, signals always arrive and
travel time is distance. A transmission released at $s\ge0$ to a
freely placed fresh register at $m$ is broadcast immediately on
landing. A reader at checkpoint $(b_i,t_i)$ gets the labelled word if

$$
                    s+d(p,m)+d(m,b_i)\le t_i.
$$

Only these words are observed. Even at $p$ a reader is an external
observer with no access to the sender's data. All readers start with
no input information. Sites, dates, word lengths and code are public
and fixed across inputs and private coin choices. Many channels can
use one date or site. Count distinct release dates. When counting
bits, charge every transmitted bit once, regardless of audience size.

Reader $i$ is assigned an equivalence relation $E_i$ on $H$. Every
possible record at $h$ must leave exactly the class of $h$ possible.
A permitted pool $G$ sees the tuple of its members' records and must
have exactly $E_G=\bigcap_{i\in G} E_i$. The empty pool knows
nothing. The union of channels seen by the pool is $V_G$, with $V_i$
for an individual. This is an additional constraint beyond
[iterating knowledge](KNOWLEDGE.md). For example a private random
bit $r$ and $r+h$ modulo two each reveal nothing about $h$ separately.
Together they reveal it.

Write $\lambda_i=t_i-d(p,b_i)$ and $i\preceq j$ when
$t_i+d(b_i,b_j)\le t_j$. Causal consistency requires $E_i$ to be
universal if $\lambda_i<0$ and $E_j\subseteq E_i$ if $i\preceq j$.
These are necessary by the triangle inequality. With free dates they
suffice. Transmit the class label at each reachable $i$ via $b_i$ at
$\lambda_i$. It reaches exactly the causal successors of $i$,
including itself. Deterministic equality of individual records always
gives their intersection on a pool.

With private coins, [channel inclusion](DISCLOSURE.md#the-two-tests)
gives the exact test, including each singleton and the empty pool.

$$
           E_G\not\subseteq E_i\quad\Longrightarrow\quad
                     V_i\setminus V_G\ne\varnothing .
$$

Indeed inclusion of the records implies inclusion of the possible
input sets. Conversely keep one witness per demand. Split each
nonconstant class label into strings of the same length, one per
channel heard by its owner, with bitwise sum modulo two equal to
the label. Any proper subtuple can occur with any value. Choose
independently across labels. A pool gets all its members' labels,
and every other label it gets in full is determined by those.
Uniform coins even give equal distributions within a class.

## One date or arbitrarily many

Fix $p$. Allow all pools of at most $k$ readers for fixed $k\ge1$,
or all finite pools ($k=\infty$). Consider any reachable $(b,t)$
and a nonempty list $C$ of at most $k$ excluded sites with deadlines
$u_c<t+d(b,c)$. The exclusion asks for **one channel** reaching
$(b,t)$ and missing every $(c,u_c)$.

**Dichotomy.** Exactly one alternative holds.

1. Every exclusion works at date zero. Every finite causally
   consistent request works there with relay sites chosen before the
   input partitions.
2. For every $N\ge1$ a request on $N+1$ inputs needs exactly $N$
   dates. It has $(|C|+1)N$ checkpoints for any one failing list $C$.
   Just $N$ deterministic one-bit transmissions suffice.

The first alternative suffices by the channel test. Reserve a
relay for each geometric exclusion and a direct one through $p$.
It is necessary for universal zero-date success by giving one bit to
the intended reader while the excluded pool must stay ignorant.
For deterministic senders use the same dichotomy at $k=\infty$
regardless of the pool sizes tested. If every finite exclusion
works, exclude all readers outside each intended reader's causal
future at once. Then send deterministic labels.

## Amplifying one failed exclusion

Suppose the exclusion fails at zero. Let $r=\min_c(t+d(b,c)-u_c)>0$.
For $0\le q<r$ raise all excluded deadlines by $q$, and let $a(q)$
be the infimum of the successful dates. Releasing at $t-d(p,b)$
via $b$ works. Crucially,

$$
              a(q')\ge a(q)+q'-q\quad(0\le q\le q'<r).
$$

A date serving $q'$ must exceed $q'-q$, since otherwise the same
site at zero serves the original exclusion. Move the date back
by $q'-q$. This still serves $q$. No infimum need be attained.

Choose $0\le\rho<r/N$ and small $e>0$. Choose positive shifts $q_i$
with $q_i+\rho+e<q_{i+1}$ and $q_N+\rho+e<r$. Take a successful
launch $s_i<a(q_i+\rho)+e$ via $m_i$ for shift $q_i+\rho$.
**Make its landing the new intended checkpoint** $B_i$ at site $m_i$
and time $\tau_i=s_i+d(p,m_i)$. Exclude $G_i$ at sites $c$ with
deadlines $u_c+q_i$. The landing misses them by more than $\rho$.
Any channel reaching $B_i$ and missing $G_i$ has date in

$$
                              [a(q_i),s_i].
$$

Indeed $s_i$ is the last possible date there, and reaching $B_i$
ensures reaching $(b,t)$. The shift inequality makes the windows
disjoint.

On inputs $0,\ldots,N$, transmit the indicator of $h=i$ at $s_i$
via $m_i$. Give each checkpoint exactly the tests from landings in
its causal past. These deterministic records witness feasibility.
At $B_i$ one must distinguish $0,i$. The members of $G_i$ together
must retain that ambiguity, since none receives test $i$. The
inclusion test forces a channel in each of the disjoint windows.
This proves both bounds.

## Sharp counts from finite sites and compact balls

With $m$ distinct reader positions and $h$ possible input values,
$m(h-1)$ dates always suffice. At each position send the class label
only at the strict refinements, starting from the universal relation.
All later checkpoints at the same site retain earlier replies.

**Any finite relay menu containing the reader positions attains the
bound**, even for individual readers with coins. Take $\delta>0$
below every positive detour $d(p,y)+d(y,b)-d(p,b)$ from that menu.
Choose $m(h-1)$ disjoint windows $(l_{bi},s_{bi}]$ in $(0,\delta)$,
in rounds $i=1,\ldots,h-1$ and within a round in decreasing order
of distance to $p$, ties arbitrary. At $b$ ask to know the first
$i-1$ equality tests at time $d(p,b)+l_{bi}$ and the first $i$ at
$d(p,b)+s_{bi}$. Each test asks if the input equals its index,
with input zero left over. Send test $i$ at $s_{bi}$ via $b$.
Positive detours miss. Zero detours through a different reader pass
a strictly closer position, whose copy of this test goes out later.
Each distinction between $0,i$ requires a new arrival, hence a date
inside its own window.

**For one bit with all pools, on a nonempty proper space, the worst
number of dates counts the points of the space**, with infinity for
every infinite space. The same holds deterministically. Take any
$n$ distinct intended sites $b_i$ and deadlines near a sufficiently
large common time with distinct $\lambda_i$ and
$t_j+d(b_j,b_i)>t_i$ for $j\ne i$. Take $\epsilon>0$ so small
that the last gaps exceed $4\epsilon$ and
$(\lambda_i-4\epsilon,\lambda_i]$ are disjoint. Use a finite
$\epsilon$-net of the compact closed ball of radius $\max t_i$
about $p$. All its readers must stay ignorant together. At a net
point $c$ use deadline $\min_j(t_j+d(b_j,c))-\epsilon$.

The direct copies via $b_i$ at $\lambda_i$ miss this whole pool.
Any witnessing transmission landing at $y$ at time $\tau$ for
reader $i$ has $\tau+d(y,b_i)\le t_i$. A net point within
$\epsilon$ of $y$ gives $\tau>\min_j(t_j+d(b_j,y))-3\epsilon$.
The minimum must occur at $i$ by the chosen gaps and triangle
inequality. Thus its date is above $\lambda_i-3\epsilon$.
Both $n$ dates and $n$ bits are necessary. The net can grow with
the instance. The next example uses a fixed excluded pair.

## One bit in the plane

Put $p=(0,0)$ and $c_\pm=(\pm1,0)$ with deadline 3. Use
$y_i=i/N$, $b_i=(0,y_i)$, $D_i=\sqrt{1+y_i^2}$,
$\epsilon=1/(16N)$ and $t_i=3-D_i+\epsilon$ for $1\le i\le N$.
Send the same bit via each $b_i$ at $\lambda_i=t_i-y_i$.
The ends receive each copy at $3+\epsilon$.

For a channel reaching $b_i$ and missing both ends put
$r=\|m-b_i\|$. It must reach $b_i$ after $t_i-\epsilon$. Also

$$
 D_i+r-\epsilon < \min_{\pm}\|m-c_\pm\|
              \le \sqrt{D_i^2+r^2+2ry_i}.
$$

The right bound follows by averaging the two squares.
Thus $r(D_i-y_i-\epsilon)<\epsilon D_i$. Since
$D_i-y_i\ge\sqrt2-1$ and $D_i\le\sqrt2$, we get $r<5\epsilon$.
Therefore $0\le\lambda_i-s<\epsilon+2r<11\epsilon$.
The last dates are spaced by at least $1/N$, forcing $N$ dates
and $N$ bits even with coins. With only individual readers,
[one date suffices](VISIBILITY.md#prescribing-the-knowledge).

## The metric test

At **every** source, date zero is universal for pools of size at
most $k$ exactly when for every $b$, $r\ge0$, $\epsilon>0$ and
list $C$ of at most $k$ sites, some $z$ satisfies

$$
 d(b,z)\le r,\qquad d(z,c)>r+d(b,c)-\epsilon\quad(c\in C).
$$

Equivalently, if at most $k$ closed balls cover a closed ball
about $b$ of radius $r$, one covering ball with centre $c$
must have radius at least $r+d(b,c)$. Take the minimum gap
in a violating cover, or reduce the error first to make the
covering radii nonnegative. At radius zero the test is automatic.

For necessity use the exclusion from $p=b$ reaching $b$ by $2r$
and missing $c$ by $2r+d(b,c)-\epsilon$. For sufficiency take
$8e=\min_c(t+d(b,c)-u_c)>0$. Starting at $z=b$, maintain

$$
 d(p,z)+d(z,b)\le t,\qquad d(z,b)+d(b,c)<d(z,c)+2e.
$$

If the first slack is below $4e$, each arrival is later than
$t+d(b,c)-6e\ge u_c+2e$. Otherwise apply the test at $z$
with radius $2e$ and error below $e$ and every strict slack in
the second inequalities. Travel to $b$ via the new point costs
at most $4e$ more, and the second inequalities persist. Each
distance to $C$ increases by more than $e$ and is bounded by
$t+d(b,c)$. Thus the process terminates. No paths are required.

In normed spaces this is a [sphere covering problem](SPHERE-COVERS.md).
For $k=1$ it reduces to [ball containment](VISIBILITY.md).
For unrestricted pools every nonempty proper space fails it.
Cover a compact ball of positive radius by finitely many balls
of half that radius.

## What changing the sender can cost

On geodesic spaces success at one source implies success at every
source for the same pool bound. Use $t=d(p,b)+2r$ and excluded
deadlines $t+d(b,c)-\epsilon$. Any successful relay $m$ has
$d(m,c)>d(m,b)+d(b,c)-\epsilon$ and $d(m,b)>r-\epsilon/2$.
If farther than $r$ from $b$, truncate along a shortest path.
Start with a smaller error to absorb the loss.

On **arbitrary** spaces success for $k+1$ at one source implies
success for $k$ at every source. For $0<\delta<r$ take
$t=d(p,b)+2r-\delta$ and exclude $C\cup\{p\}$ at deadlines
$t+d(b,c)-\delta$. Missing the external observer at $p$ gives
$d(p,m)>d(p,b)+r-\delta$. Hence $r-\delta<d(b,m)<r$, and all
the other distances exceed $r+d(b,c)-2\delta$. This also
gives source independence for $k=\infty$.

**The loss of one is sharp for every finite $k$.** Start with a
star centre $o$ and $k+1$ ends $H=\{p,c_1,\ldots,c_k\}$ at
distance two from $o$ and four from each other. Only vertices
are sites. Put
$\rho(x)=d(o,x)$, $u_h(x)=(\rho(x)+2-d(x,h))/2$.
These numbers lie in $[0,\rho(x)]$. Maintain

$$
 \sum_{h\in H}u_h(x)\le2,\qquad
 \rho(x)<1\ \Longrightarrow\
       u_p(x)=0,\quad\sum_{i=1}^k u_{c_i}(x)=\rho(x).
$$

At a stage, for every old $x$ and every rational $\theta>0$ add
relays for deadline $t=d(p,x)+2\theta$. Write $\rho=\rho(x)$.

* If $\rho+\theta\ge1$, attach a new site $y$ by an edge of
  length $\theta$ to $x$. Its $u$ values are unchanged.
* Otherwise add a site for each $h\in H$. Put
  $(r,w)=(\theta,\theta)$ for $h\ne p$ and
  $(r,w)=(1-\rho,1-\rho-\theta)$ for $h=p$.
  Attach $y$ to $x$ by an edge of length $r$ and to $h$ by
  one of length $d(x,h)+r-2w$. These lengths are positive and
  their sum is at least $d(x,h)$. The shortest route metric on
  vertices preserves old distances. A path through a new site
  cannot shorten one. Between new sites take the minimum over
  at most four routes through old neighbours.

An excluded point $a$ blocks $h$ if $u_h(a)>1$. Each blocks at
most one, so a list of at most $k$ leaves a choice. For any $a$
not blocking the chosen end,

$$
 d(x,h)+d(h,a)-d(x,a)\ge2(2-u_h(x)-u_h(a))\ge2(1-\rho)\ge2w.
$$

Thus $d(y,a)=r+d(x,a)$ including for $x,o$ and every other
end. The edge to $h$ gives the distance there. This increases
$\rho$ by $r$ and $u_h$ by $w$ with all other $u$ unchanged.
If $h=p$ we reach radius one exactly. Otherwise the second
invariant persists inside that radius. In either case
$d(p,y)+r=t$ and the excluded arrivals equal $t+d(x,a)$.

The union over finite stages is countable. Every finite list
eventually occurs. Approximate $\theta$ from below for strict
misses and use $x$ for $\theta=0$. The completion works too.
Approximate $x$ and the excluded sites within $\delta$, and
use deadline $t-\delta$ when $t>d(p,x)+2\delta$. Then reach
$x$ by $t$, losing arbitrarily little at the other sites.
The invariants persist by continuity.

From source $o$, try reaching $o$ by time one while missing the
$c_i$ by $3-1/k$. Any date-zero relay has $\rho\le1/2$, so
some $u_{c_i}\ge\rho/k$. That reply arrives by
$2+2\rho(1-1/k)\le3-1/k$. Thus the largest successful pool
bounds are exactly $k$ at $p$ and $k-1$ at $o$.

## Interval audiences

Reader $i$ should know exactly its word of $w_i\ge1$ bits, with
all combinations possible. Put $W=\sum_i w_i$. Suppose there is a
linear order of the readers making each channel audience an interval
$[i,j]$. All lengths are fixed. A bit starts at $i$ and ends at $j$.

**Allocation test.** At least $w_i$ bits must start at each $i$ and
at least $w_i$ must end there. This suffices with private coins even
if every contiguous pool compares records.

Fix a possible record at $i-1$. Every value of word $i$ remains
possible, and its different values require disjoint records at $i$.
Only channels starting at $i$ can vary there. For the first reader
use its whole record. The argument from the right gives the end count.

For sufficiency view a bit as an edge from its first to its last
recipient. Use singleton edges directly up to the word length.
For each remaining bit of word $i$ pair an incoming edge with an
outgoing edge at $i$, using each occurrence at most once on either
side. The nonsingleton edges decompose into paths of increasing
indices. On the first edge of each path send a fresh fair bit.
On each next edge send the previous bit plus the input bit assigned
to their common endpoint, modulo two. A contiguous pool sees a
consecutive segment of each path. It gets one uniform bit per
nonempty segment and exactly the differences at vertices it contains.
This proves the claim even for distributions.

For example, three consecutive edges $[1,2],[2,3],[3,4]$ can carry
$r,r+X_2,r+X_2+X_3$. Add private channels at 1 and 4.
This uses five bits for four one-bit words. The disconnected
pair $\{1,3\}$ learns $X_2$.

**Exact minimum.** Make $w_i$ copies of $i$ on each side of a
bipartite graph. Join every left copy of $i$ to every right
copy of $j$ for available $[i,j]$. Delivery is feasible just
when there are no isolated vertices. The minimum transmitted bits
is $2W-\nu$, where $\nu$ is the maximum matching size. Assign
distinct starting bits and distinct ending bits to the prescribed
copies. Bits paying twice form a matching. Conversely use a maximum
matching and an incident edge at each uncovered vertex.

Compare the general rate region of
[Wu, Liu and Kang, Theorem 1](https://arxiv.org/pdf/2302.03920#page=6).
Here the adjacent constraints suffice at individual binary symbols.
For arbitrary pairs of readers every singleton audience is necessary,
since the neighbours of $i$ together see all longer intervals through
$i$. The same follows deterministically since a shared word determined
by either of two freely variable inputs must be constant. All singleton
audiences suffice at cost $W$.

## The exact tradeoff on a line

Fix reader locations $b_1<\cdots<b_n$ and a sender $p$.
Causal consistency for the separate words forces distinct sites,
$t_i\ge |b_i-p|$ and $|t_j-t_i|<b_j-b_i$ for $i<j$.
At $s$ the reachable readers form
$I_s=\{i:\lambda_i=t_i-|p-b_i|\ge s\}$. These intervals are nested.
At $m\le p$ a reachable $i$ hears exactly when
$2m\ge p+b_i+s-t_i$. At $m\ge p$ the test is
$2m\le p+b_i+t_i-s$. Both thresholds increase strictly with $i$.
Thus the possible nonempty audiences are exactly the prefixes
and suffixes of $I_s$.

Some allowed date must reach everyone. For a finite calendar $S$
let $E(S)$ be the set of all endpoints of its nonempty intervals.
With private coins for individual readers or all contiguous pools,
the minimum transmitted bits is

$$
                       2W-\sum_{i\in E(S)}w_i .
$$

Indeed singletons occur exactly at these endpoints and give that
many matches. For a vertex cover take all left copies of left
endpoints of nonsingleton $I_s$, and right copies of right endpoints.
Nesting prevents overlap of the two roles. Cover any remaining
singleton by one side of its copies. Each edge is covered, proving
the matching upper bound. With all pairs or deterministic encoding
every index must be an endpoint. Then the minimum is $W$.

For a budget $D$ of dates, list the at most $n$ distinct nonempty
intervals in decreasing order. Start at the full interval. On
passing from $I$ to a proper subset $J$, credit each endpoint
of $J$ that was not an endpoint of $I$. No earlier chosen endpoint
can reappear after being lost. Keep the maximum total credit at
each interval and number of dates, taking $O(Dn^2)$ operations.

For one-bit words and $n\ge2$ there is a closed formula. Form the
graph on $2,\ldots,n-1$ joining distinct endpoints of a common
$I_s$ for any $s\ge0$. Let $\mu$ be its maximum matching size.
The first date covers two endpoints. Later dates adding two new
ones form a matching, and conversely one can take a matching
first, then cover remaining indices one per date. Every index is
an endpoint at its own $\lambda_i$, since last dates strictly
increase to the left of $p$ and strictly decrease to its right.
For contiguous pools the cost is

$$
                2n-\min\{n,D+1+\min(D-1,\mu)\}.
$$

All pairs need $n-1-\mu$ dates. For $p=0$, $b_i=i$ and common
deadline $T>n$, only prefixes occur as reachable intervals so
$\mu=0$. The bit cost becomes $\max(n,2n-1-D)$.

## Keeping only a few dates

The ideal latest arrival at $c$ compatible with reaching $(b,t)$
is $t+d(b,c)$. For an extra time $x=t-d(p,b)\ge0$, define

$$
 L_{b,C}(x)=\inf_{m:\ d(p,m)+d(m,b)\le t}
    \max_{c\in C} [t+d(b,c)-d(p,m)-d(m,c)],
 \qquad D_{p,k}(x)=\sup_{b,\,1\le|C|\le k} L_{b,C}(x).
$$

This is a loss in **time**. All knowledge requirements stay exact.
The loss is in $[0,x]$ by using $m=b$. A date $s\le x$ replaces
$x$ by $x-s$. On geodesic spaces [postponement](RELEASES.md#a-greedy-schedule)
shows the loss is nondecreasing in remaining time, and keeping the
same relay gives the other Lipschitz bound.

For finite lists of challenges $(b,C,x)$, $0\le x\le T$, choose at
most $B\ge1$ launch dates and a date and relay for each challenge.
A missed intended deadline costs infinity. **The supremum over
lists of the infimum of the maximum loss is $D_{p,k}(T/B)$.**
The grid $0,T/B,\ldots,(B-1)T/B$ works even before the list is
known. For the lower bound fix $b,C$ near the worst at $T/B$
and repeat the sites at $x=0,T/B,\ldots,T$. Zero is forced, so
some gap $((i-1)T/B,iT/B]$ has no date. At its right endpoint at
least $T/B$ remains.

On proper geodesic spaces $D_{p,\infty}(x)=x$. Take $b=p$ and a
finite $\epsilon$-net of the closed ball of radius $x/2$. A net
point near any eligible relay loses at least $x-2\epsilon$.
On real normed spaces the answer is $K_k T/B$ by scaling.
[Sphere covers and dual slices](SPHERE-COVERS.md) determine the
sharp cost of moving from $k$ to larger pools.

## Verification

[Lean](../PhysicalMemory/ReleaseDates.lean) proves the dichotomy
for positive finite pool bounds with coins, the amplification
without $\rho$ and the all-source metric test. See the three
[statement audits](../papers/LEAN.md) in `Notes.lean`. The other
arguments here are written proofs. Run `./check.sh pooling` for
[finite tests](../checks/pooling_check.py) of the windows, size
bound, star extensions, plane estimates, actual information in
the interval codes, and calendars with ties. The manuscript is
`pooling.tex` in the separate manuscript checkout.
