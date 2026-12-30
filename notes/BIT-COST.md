# How many bits does private delivery take?

Eight readers in the Euclidean plane each want one bit. Even with
free choice of relay positions, they can require **29 bits**. In the
example, restricting the sender to eight positions raises the cost
to 56 bits. Here is the entire tradeoff.

| Maximum sites | 8 | 9 | 10 | 11 | 12 | 13 | 14 or more |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minimum bits | 56 | 40 | 35 | 32 | 31 | 30 | 29 |

There are two general results.

* In any nonzero real normed space $X$, the worst minimum for $n$
  one-bit readers is at most $\binom n2+1$. Equality is characterized
  below. It holds in every uniformly convex space of dimension at
  least two. We also get the exact price of a site limit at equality.
* For **each fixed finite-dimensional norm** the worst cost grows
  linearly, or as $n^2/(2r)+O_X(n)$ with an integer
  $1\le r\le\lfloor\dim X/2\rfloor$. All these possibilities occur.
  The same unit-sphere geometry that controls [the cost of
  pooling](POOLING.md#the-metric-test) decides which. In infinite
  dimensions every intermediate power occurs.

A site is one distinct relay position. Stacking many bits there
still uses one site. The [plane has a subquadratic bound on sites](#sites-in-the-euclidean-plane)
even with different deadlines. In [three dimensions](PRIVATE-BITS.md)
the worst minimum site count is $\lfloor n^2/4\rfloor$ for $n\ge7$.

## Setup

Fix a stationary sender $p$, readers at $b_i$ with deadlines $t_i$
and freely placed stationary relays. Release once, at zero, along
direct links to the relays. Each one-bit slot at $m$ immediately
broadcasts its bit. Readers see only the labelled replies that have
arrived. All signals arrive. Receipt by $i$ means
$$
                    \|m-p\|+\|m-b_i\|\le t_i .
$$
The sites, lengths and rules are public and fixed. No silent slots,
waiting or detours are allowed. With individual launch dates a
sender can instead time each bit to reach its intended reader
through a relay there at the deadline. The cost then drops to the
total input length.

Every combination of words of lengths $w_i\ge1$ is possible. The
sender knows the input and has arbitrary private randomness. Each
possible record at $i$ must determine word $i$ and be possible over
**every input with this word**. Readers are tested individually.
No conditions on pooling are imposed. Histories count distinct
vectors of transmitted bits over a fixed input. The lower bounds
use only possibilities. Our codes with fair coins give identical
record distributions within each prescribed class.

Call the set of readers hearing a slot its *audience*. We need
a nonempty view at each reader and, for $i\ne j$, some audience
containing $i$ and omitting $j$. Otherwise $j$ learns word $i$.
These requirements suffice by [the coin criterion](DISCLOSURE.md).
For each $i$ choose audiences whose intersection is $\{i\}$. Use
one share of its word in each, with all choices of shares having
the required bitwise sum modulo two. Every other reader misses a
share. Use independent choices for different words.

Write $d_i$ for the smallest size of an available audience containing
$i$. Use that audience and one more for each other member, missing
that member. Thus we can use at most
$$
             D=\sum_i w_i d_i\quad\text{bits},\qquad
             2^{D-W}\quad\text{histories per input},\quad W=\sum_iw_i .
$$

## An order from a linear functional

Feasibility with free sites requires
$$
         t_i\ge\|b_i-p\|,\qquad |t_i-t_j|<\|b_i-b_j\|\quad(i\ne j).
$$
Indeed a causal successor hears every reply its predecessor hears.
These inequalities also suffice.

Work in a nonzero finite-dimensional subspace containing the data.
For a generic dual unit vector $f$, rank in decreasing order of
$t_i+f(b_i)$. Each tie hyperplane cuts the interior of the dual
ball, so contains no open patch of its boundary. One can see this
by radial projection from an interior point on the hyperplane.
Every pair admits both orders, by perturbing the two signed
norming functionals of its difference.

Choose a unit $u$ with $f(u)=1$. For reader $i$ take
$m=b_i+s u$ with $\|m-p\|+s=t_i$, possible by continuity and
growth for $s\ge0$. The arrival time at $j$ is at least
$t_i+f(b_i)-f(b_j)$. Thus the audience contains $i$ and is
contained in the prefix ending at $i$. This proves sufficiency.
When all readers are strictly reachable, one can make receptions
strict too. Move a site a little towards $p$ and use convexity,
retaining the strict misses.

For $k<n$ the first $k$ positions cannot have the same set of
occupants for every $f$, since every pair can reverse. Their
union has size at least $k+1$. Thus the sorted $d_i$ are bounded
term by term by $1,1,2,\ldots,n-1$. For $n=1$ just use 1.

**Weighted bound.** Let $w_{(1)}\le\cdots\le w_{(n)}$, and put
$R=\sum_{i=3}^n(i-2)w_{(i)}$. Rearrangement gives at most
$W+R$ bits and $2^R$ histories per input, simultaneously. For
unit words the bit bound is $\binom n2+1$.

## One order for all the readers

Here is a lower bound for any fixed menu, including ones with
no geometric description. For reader $j$ and a set $T$ of other
readers, let $C(j,T)$ be the slots missed by $j$ but heard by
some member of $T$. Then
$$
                   |C(j,T)|\ge\sum_{i\in T}w_i .
$$
Indeed fix a possible record of $j$. Every assignment on $T$
remains possible. Their combined records determine the assignment.
Only $C(j,T)$ can vary in those records. This is the support version
of the perfect-privacy cuts of [Wu, Liu and Kang, Theorem 1](https://arxiv.org/pdf/2302.03920#page=6).

For each intended reader $i$ make a graph on the **other** readers.
Join two when some available audience contains $i$ and omits both.
Order all readers once, using this same order in every graph.
Let $s_i$ count the vertices with no earlier neighbour in graph $i$.
The first outsider always counts. For $n\ge2$ we need at least
$$
              B=\sum_i s_iw_i\quad\text{bits},\qquad
              2^{B-W}\quad\text{histories over each input}.
$$
One can also count just a nonempty selection of these vertices
in each graph.

For each $j$ take the list $T_j$ of readers $i$ counting $j$.
Every slot of column $C(j,T_j)$ is heard by **every** earlier
reader. Otherwise some $i\in T_j$ witnesses an earlier neighbour
of $j$. The columns are therefore disjoint. Sum the cuts.

For the history bound fix one target input. Start with one
history there and process the columns from last to first.
At $j$ keep its record fixed. Branch over every assignment
of the words in $T_j$ except those counting $j$ as their first
selected vertex. Leave everything else at its target value.
From one starting record different branches must differ on
the current column, by the same argument as for the cut.

After each step, restore the target input one word at a time.
Each changed word
$i$ has an earlier selected vertex different from $i$. Hold
that reader's current record and put word $i$ back, keeping
all other words at their current values. Every such change
is possible by exactness and preserves the current column and
all previously processed columns. Thus all the branching counts
multiply. Each word varies at $s_i-1$ steps, proving the bound.

At equality in bits, each input has **exactly** $2^{B-W}$
histories. Every binary vector of length $B$ occurs over exactly
one input. Indeed the $2^W$ supports are pairwise disjoint and
together already require all $2^B$ vectors. This counting
statement imposes no probabilities within a support.

For instance, in the [array of rows and columns](PRIVATE-BITS.md#two-exact-costs-in-bits)
put the $b$ column readers before the $a$ row readers. Every
row counts all $b$ column readers, giving $ab+b$ bits together
with one count per column reader. With just the compulsory cell
sites each column reader counts the $b-1$ other column readers,
giving $b(n-1)$ bits. The same argument gives both history counts.

## Exactness when at most one reader is skipped

Consider *any* feasible menu of audiences in which
$$
                  A\subseteq [|A|+1], \qquad [k]=\{1,\ldots,k\}.
$$
Equivalently each is a prefix with at most one reader removed.
The menu can omit many of these sets. On this menu **both**
bounds $D,2^{D-W}$ are exact for every weight list.

For $n=1$ this is immediate. Otherwise $d_i\le n-1$ by
separation, and $i\le d_i+1$. In graph $i$ count the $d_i$
other readers in $[d_i+1]$. Indeed any audience containing
$i$ has size at least $d_i$. It can omit one of these readers
only if it contains every earlier reader. This proves exactness
by the ordered bound and the share construction.

## Which spaces attain the upper bound?

Call a nonempty finite list of unit vectors *compatible* if
$$
            \sup_{\|u\|=1}\min_j\|u-v_j\|=2.
$$
For a finite list this says no radius below two covers the unit
sphere with these centres. See [sphere covers](SPHERE-COVERS.md)
for bounds when *every* list of a specified size is compatible.

If the directions $v_j=(b_j-b_i)/\|b_j-b_i\|$ of several other
readers as seen from $i$ are compatible, one site can reach $i$
and miss them all. Take $u$ with $\|u-v_j\|>2-\epsilon$ and the
same ray construction at $i$ as above. For $a=\|b_j-b_i\|$,
$$
            \|su-av_j\|\ge s+a-\epsilon\max(s,a)
$$
by subtracting from the larger multiple of $u-v_j$. Use $s\le t_i$
and choose $\epsilon$ small compared with the finitely many strict
gaps $t_i+a-t_j$.

**Equality test.** For $n\ge2$ the triangular bit bound is attained
exactly when the unit sphere has a list of $n-1$ vectors with **no
compatible pair**. The same condition gives sharpness for any
prescribed positive word lengths, with the corresponding history
bound. For necessity sort by increasing $d_i$. Equality in the bit
bound forces $d_i=\max(1,i-1)$ at every index, by positivity.
No relay heard by $n$ can miss two others. Apply the ray argument
to the directions from $n$.

Here is a construction also needed for the growth theorem. Suppose
$n-1$ unit vectors have **no compatible sublist of size $r+1$**.
Choose $0<\epsilon<1/2$ so the patches
$$
            P_j=\{u:\|u\|=1,\ \|u-v_j\|>2-2\epsilon\}
$$
have multiplicity at most $r$. This is possible by finiteness.
Take $p=0$, $a_1=1$, $0<a_{j+1}<\epsilon a_j/4$ up to $a_{n-1}$,
and $a_n=0$. Put
$$
 b_j=a_jv_j\ (j<n), \qquad b_n=0,\qquad
 t_j=4+(1-\epsilon)a_j .
$$
All readers are strictly reachable and spacelike by the reverse
triangle inequality. If $j$ misses a bit heard by some $k>j$,
then $\|m\|>1$ by the miss, and subtracting the arrival tests gives
$$
 \|m-a_j v_j\|>\|m\|+(1-\epsilon)a_j-(2-\epsilon)a_k
                       >\|m\|+(1-2\epsilon)a_j .
$$
Writing $m=\|m\|u$ and splitting off $(\|m\|-a_j)u$ gives
$u\in P_j$. Thus every audience skips at most $r$ earlier readers.

For $r=1$ the preceding exact formula applies. Each $d_i\ge i-1$
and $d_i\ge1$, giving the weighted bound with words placed in
increasing order. In any uniformly convex space of dimension at
least two all distinct unit vectors are pairwise incompatible.
Indeed distance approaching two forces convergence to the antipode.
In particular this covers all Euclidean spaces of dimension at
least two. On the line there are only two directions and the
[exact cost](POOLING.md#the-exact-tradeoff-on-a-line) is $2n-2$
for unit words, $n\ge2$.

## Trading sites for bits

At equality for unit words order the readers by $d_i$. Since
$i\le d_i+1$, every available audience skips at most one.
In fact **all** sets $[i]\setminus\{j\}$, $j<i$, occur. Choose a
functional ranking $i$ before $j$. Every reader in its first
$i-1$ positions belongs to $[i]$ since its $d$ is at most $i-1$.
So $i$ is in those positions. Its ray audience must have at least
$i-1$ members and omits $j$, proving the assertion. Also $\{1\}$ is available
by $d_1=1$, and $[n]$ at the sender. This leaves only the other
prefixes in question.

Write $N=n-1$, $n\ge2$. The $N$ audiences $[n]\setminus\{j\}$,
$j<n$, are compulsory to let $n$ miss each earlier reader in turn.
To separate earlier readers from $n$, additional audiences avoiding
$n$ must cover $[N]$. These conditions suffice. Thus at least $n$
sites are needed. Exactly $n$ suffice if and only if $[N]$ is
available. In the construction with disjoint patches it is available
in dimension at least two. The disjoint open patches contain
$-v_j$ respectively. Take a direction outside all of them by
connectedness (for one patch take $v_1$). At $m=2u$ the last reader
hears exactly on time. For $j<n$,
$$
       \|2u-a_jv_j\|\le 2-a_j+a_j\|u-v_j\|
                              \le 2+(1-2\epsilon)a_j .
$$
Increase the radius slightly. Then precisely $[N]$ hears.

**Exact tradeoff.** For a feasible budget of $s\ge n$ sites let
$\ell=\min(s-n+1,n-1)$ and write $n=q\ell+a$, $0\le a<\ell$.
The minimum bit cost and the minimum histories over each input are
$$
        B=\binom n2+\ell\binom q2+aq,\qquad 2^{B-n}.
$$

For the proof take any feasible menu and sort its extra audiences
avoiding $n$ by increasing size. Ignore those adding nobody. Write
$g_i>0$ for the number of readers newly covered at step $i$ and
$p_i=g_1+\cdots+g_i$. Their minimum audience sizes are at least
$p_1$ at the first step and $p_i-1$ thereafter. Indeed the union
through an audience of size $k$ is contained in $[k+1]$. Reader
$n$ costs $N$. The exact menu formula yields
$$
  N+\sum_i g_i(p_i-1)+g_1
   =\binom n2+\binom{g_1+1}2+\sum_{i>1}\binom{g_i}2 .
$$
These group sizes sum to $n$. The sum of binomial coefficients
is minimized by using $\ell$ groups differing by at most one,
with a largest group first. The first group has at least two
members. Here $\ell$ is sufficient even for larger budgets
since the first size is $g_1+1\ge2$.

For $\ell=1$ use $[N]$. For $\ell\ge2$ use the balanced sizes
to define $g_i,p_i$ as above. Take $[p_1+1]\setminus\{1\}$ at
the first step and $[p_i]\setminus\{2\}$ for $i\ge2$. The second
audience adds 1 and any new indices above $p_1+1$, so the first
two together cover $[p_2]$. These are guaranteed audiences, including
$\{1\}$ if $p_2=2$. This attains both minima. Thus any budget
$s\ge n+1$ works. A missing $[N]$ is possible even in the
Euclidean plane. Take the [radial forms](#sites-in-the-euclidean-plane)
$1-u_1/2,1+u_1/2,1$. The first two readers can each hear a
site alone. The third must share. No site reaches both of the
first two while missing the third. Four sites are necessary.

For **arbitrary weights** keep the compulsory cost $Nw_n$.
Process up to $s-N$ extra audiences avoiding $n$ in order of
nondecreasing size. Store the least additional cost for each
number used, last size $k$ and union $U$. After a choice of
size $k$, $U$ is $[k+1]$ or this set with one deletion.
Append any available $A$ with $|A|\ge k$ still avoiding $n$,
paying $|A|\sum_{i\in A\setminus U}w_i$ for those first covered.
Start empty, ignore steps adding nobody, and end with $[N]$.
The exact menu formula proves the recurrence. There are
$O(n^2)$ states at each depth and $O(n^2)$ choices per state.

## The possible rates of growth

Let $B_X(n)$ be the worst minimum bits, one bit per reader, with
free sites and fixed launch at zero. For $k\ge1$ ask if there is
an $M$ such that **every** list of $M$ unit vectors contains a
compatible sublist of size $k$. Use distinct indices throughout,
allowing equal vectors. Let $r$ be the largest successful $k$,
or $\infty$ if unbounded.

**Growth theorem.** If $r<\infty$, then
$$
              \frac1r\binom n2\le B_X(n)
                 \le\frac1r\binom n2+O_X(n).
$$
For $r=\infty$, $B_X(n)=o(n^2)$.

For any successful $k$, use one smallest audience at each $i$.
Group its other members $k$ at a time by compatible directions
as long as at least $M$ remain. Use one share to miss each
group, then one per leftover. This costs at most
$$
             \frac1k\binom{n-1}2+
               n\big[1+(M-1)(1-1/k)\big]
$$
by summing $d_i-1$. This proves both upper statements. For finite
$r$ take the construction with no compatible $r+1$. The bits
missed by $j$ but heard by some later reader number at least
$n-j$ by fixing $j$'s record. Each bit contributes at most $r$
times. Sum over $j$. Both arguments scale by the common word
length when all words are equally long.

In particular if equality in the triangular bound fails even
once, every sufficiently long list contains a compatible pair.
The leading coefficient immediately falls from $1/2$ to at most
$1/4$. In dimensions two and three the only alternatives are
exact equality for every $n$ or linear growth, as we now show.

### The dimension bound

In finite dimension $d$ compatibility means there is a common point
in the stars $\{u\in S:\|u-v\|=2\}$, by compactness of the unit
sphere $S$. A finite cover of $S$ by $L$ such stars gives at most
$L$ shares per reader by the ray argument. The pigeonhole principle
gives $r=\infty$.

If there is no finite cover, choose arbitrarily many smooth
directions $v_i$ as follows. A smooth direction has a unique
norming functional $f_i$. Such directions are dense by finite
dimensional differentiability of convex functions. Its star is
$S\cap H_i$ with $H_i=\{u:f_i(u)=-1\}$. For every intersection
of earlier hyperplanes meeting $S$, including the empty family's
intersection, take one point there on $S$. Choose the next
smooth direction outside the stars of these finitely many points.
Their union is closed and proper. By symmetry of distance
$H_i$ misses each witness.
Every surviving intersection drops at least one dimension.
No $d+1$ of these stars meet, proving $r\le d$.

In fact $2r\le d$. Start with arbitrarily many vectors with no
compatible $r+1$. Perturb to smooth vectors preserving this by
compactness. Colour the $r$-subsets according to compatibility.
By finite Ramsey and the definition of $r$, arbitrarily large
sublists have **all** $r$-subsets compatible. Every $r$ of the
corresponding dual points lie on a supporting hyperplane of the
dual ball. No $r+1$ do.

Suppose $2r>d$. Apply Radon's theorem to $d+2$ of these indexed
points. The smaller part of the partition has at most $r$
members. Extend it to $r$ with fresh points. A supporting
hyperplane through these $r$ contains the Radon point, hence
a member of the other part with positive coefficient, a contradiction. This is
the dimension bound from neighbourly polytopes.

### Realizing the coefficients

In dimension $2r$ take the dual ball to be the convex hull of the
two arcs $\pm f(t)$, where
$$
 f(t)=(t,t^2,\ldots,t^{2r-1},t^{2r}-2),\qquad |t|\le1/4 .
$$
The curve spans the space by polynomial independence. Any $r$
plus points lie in one supporting hyperplane. Indeed
$$
    2+\prod_i t_i^2-\prod_i(t-t_i)^2
$$
is linear in the coordinates of $f(t)$, strictly positive on the
plus arc and largest at the prescribed parameters. This is the
classical moment curve argument, with a translation to keep the
opposite arc out. Compare [Barvinok, Lee and Novik](https://arxiv.org/abs/1104.5168)
on the symmetric moment curve.

Every primal unit vector has a norming functional on one of
the arcs. Among $2r-1$ vectors some $r$ have the same sign and
are compatible. Conversely each interior plus point is uniquely
exposed by taking all the parameters equal. Take arbitrarily
many corresponding smooth primal directions. A supporting
hyperplane through $r+1$ distinct interior plus points would
force a polynomial of degree at most $2r$ to attain its maximum
at $r+1$ interior points. Each zero after subtracting the maximum
would be at least double. Constancy is impossible for a nonzero
linear functional on this curve. Thus the index is exactly $r$.

For larger dimension take the maximum norm with a cube factor.
Vectors attaining their norm on the old factor still admit the
same grouping. Those attaining it on the cube fall in finitely
many groups according to a signed maximizing coordinate. The old
incompatible lists persist on adding zero coordinates. Cubes
alone have a two-star cover by opposite corners and give the
linear case. A nonpolyhedral example with two stars is
$\mathbb R\oplus_1\mathbb R^2$ with a round plane factor.

### Infinite-dimensional examples

Let $h(n)$ be nondecreasing, with $1\le h(n)\le n$ and $h(n)/n$
nonincreasing. One separable Banach space has
$$
                       B_X(n)=\Theta(nh(n)).
$$
In particular all powers between one and two occur.

For each $m=2^j$, $j\ge0$, put $s=\lceil m/h(m)\rceil$. In the
preceding construction with $r=s$ retain just $3m$ equally spaced
parameters including the endpoints, on each arc. The points span since $3m>2s$.
Mark parameters numbered $2,5,\ldots,3m-1$. No supporting
hyperplane contains more than $s$ marked plus points. Indeed the
polynomial obtained by subtracting its value from the support
level is nonnegative at the grid points. At a marked zero it has
two roots counted with multiplicity in the closed interval between
the adjacent grid points. A simple zero forces another root on
one side. These intervals are disjoint. As before, each mark gives
a smooth direction.

Take the $c_0$ sum of the primal blocks, with the supremum norm
and block norms tending to zero. For $m<n\le2m$ take $m$ marked
directions and $m$ corresponding readers in the construction of
the lower bound, followed by a last reader. The same obstruction
holds in the full sum since an almost antipodal witness must be
almost antipodal in this block. One can extend to $n$ readers
at smaller positive scales before the final zero. Counting only
the first $m$ columns gives at least $\binom{m+1}2/s$ bits.
This is at least $nh(n)/16$ since $s\le 2m/h(m)$, $m\ge n/2$
and $h(m)\ge h(n)/2$.

Conversely each of $n$ directions attains its norm in some
block. Assign it to such a block and choose a signed norming
parameter. Within a block group at most $s$ different parameters
of one sign together, including all repetitions. This uses at
most $2+\min(n,6m)/s\le2+6h(n)$ groups in that block.
A group has a common witness in the block. Use the same group
numbers across blocks and combine witnesses by taking them as
the corresponding coordinates, zero elsewhere. Only finitely
many blocks are used. Hence $O(h(n))$ shares suffice per reader.

## A finite cover and a fractional cover

For any $K$ let
$$
               F_K(n)=1+\sum_{i=1}^{n-1}\min(i,K).
$$
If every finite list of directions can be partitioned into $K$
or fewer compatible groups, $B_X(n)\le F_K(n)$. Each reader can
use the cheaper of $d_i$ shares and $K$ shares covering all
other directions. If in addition $K$ pairwise incompatible
directions exist, equality holds for every $n$.

More generally put $e_i=\min(K,\max(1,i-1))$ here, indexing the
word lengths in increasing order. The sharp worst bit and
history bounds are $B=\sum_i e_i w_{(i)}$ and $2^{B-W}$ by
the same upper bound and rearrangement. For the lower bound
take $k=\min(K,n-1)$ pairwise incompatible directions at the
first $k$ scales, then arbitrary directions on the remaining
positive scales. Keep the first $k$ patches disjoint. Each
$i>1$ counts all of $1,\ldots,\min(k,i-1)$ in its graph.
A slot heard by $i$ missing such a reader cannot miss an
earlier one as well. Reader 1 counts reader 2. This gives
all the bounds for $n\ge2$. For $n=1$ use the input length.

**Every normed plane.** For a polygonal unit ball with $2K$
edges use alternate vertices to cover all edges by stars, and
choose points interior to alternate edges for the disjoint
stars. Hence the answer is $F_K(n)$. A nonpolygonal unit ball
has arbitrarily many distinct exposed faces, with arbitrarily
large pairwise disjoint subfamilies. Indeed if there are infinitely
many edges each meets at most two other edges. Otherwise the
sphere outside the finitely many edges has infinitely many
singleton stars. Thus for a nonpolygonal plane the answer is
$\binom n2+1$. In particular even a square and a nearly round
polygon eventually give linear costs, with different slopes.

### The price per bit of a long word

For a list of $m$ directions take its compatible index sets. Assign
nonnegative masses to these sets with mass at least one covering
each index. Let $H(m)$ be the largest minimum total mass among
such lists. Only finitely many families on $[m]$ occur. We have
$1\le H(m)\le m$, and $H$ is nondecreasing and subadditive.

Let $B_X(n,L)$ use words of $L$ bits each, and put
$b(n)=\inf_{L\ge1} B_X(n,L)/(nL)$. For $1\le m<n$,
$$
              (1-m/n)H(m)\le b(n)\le H(n-1).
$$
Consequently $\lim_{n\to\infty} b(n)=\sup_m H(m)$, allowing
infinity. In finite dimension the groups just have to share
a point in their stars. For a polytope this gives the fractional
minimum number of vertices hitting all facets. Directions
in relative interiors of facets force those facets to be hit,
and a witness lying on several of them can be moved to a vertex
of their intersection.

For the lower bound use a maximizing list at the first $m$
scales. Choose $\epsilon$ small enough so that indices of patches
meeting at any point are compatible. A bit heard by any of the
last $n-m$ readers is missed among the first $m$ only by a
compatible group. Each of the first $m$ must miss at least
$(n-m)L$ such bits by fixing its record. Give each bit mass
$1/((n-m)L)$ on its missed set, discarding empty sets.

For example take the norm
$\max(|x_1|,|x_2|,|x_3|,|x_1+x_2+x_3|/2)$. The ball is a
cube with two opposite corners cut off. Every vertex meets
three of eight facets. The limit is at least $8/3$. Mass $1/3$
at each of the six new vertices and $1/9$ at each surviving
one covers each facet with mass one, proving equality.

For the upper bound fix $n$ and a recipient. Use an optimal
fractional cover of the other $n-1$ directions, with at most
$n-1$ positive entries by linear programming. Give a group of
mass $\lambda$ exactly $\lceil\lambda(L+c)\rceil$ slots reaching
the recipient and missed by that group. Thus every outsider
misses at least $L+c$ slots. Use [coset coding](https://doi.org/10.1002/j.1538-7305.1984.tb00072.x).
Choose one binary column of length
$L$ per slot so that each outsider's missed columns span.
Indeed independent uniform columns fail for one fixed outsider
with probability below $2^{-c}$, by summing over nonzero linear
functionals. Take $2^c>n$. Transmit a uniformly chosen binary
solution of the matrix equation with the desired word on the
right. Every record of an outsider has the same distribution
for all words, by surjectivity on the missed coordinates.
Use independent solutions for the recipients. The overhead is
bounded in terms of $n$ alone, so let $L$ tend to infinity.

The bounds determine $b(n)$ up to constant factors by $H(n)$,
using $m=\lceil n/2\rceil$ and subadditivity for $n\ge2$.
Thus the growth examples above exhaust the possible **orders**
of $b(n)$ up to constant factors. In those examples the same
bounds hold for every word length by the column count and
repetition. Conversely $h(n)=n\sup_{m\ge n}H(m)/m$ is
nondecreasing, $h(n)/n$ nonincreasing and
$H(n)\le h(n)\le\min(n,2H(n))$ by subadditivity. The exact
slope for a *single* bit when the packing and covering numbers
differ is a separate question.

## Sites in the Euclidean plane

With free bit lengths the minimum number of sites is the smallest
number of audiences separating every ordered pair. For $n\ge2$
the worst minimum in the Euclidean plane lies between $2n-2$ and
$O(n^{4/3})$. The [general bound](PRIVATE-BITS.md#a-bound-independent-of-geometry)
makes the lower value exact for $2\le n\le7$.

Put $p=0$. For a strictly reachable reader the [radial
formula](PRIVATE-BITS.md#an-array-forced-by-travel-times) is
$$
     F_i(u)=\frac{2(t_i-b_i\cdot u)}{t_i^2-\|b_i\|^2},
     \qquad \rho u\text{ is heard iff }F_i(u)\le1/\rho
     \quad(\|u\|=1,\ \rho>0).
$$
Every positive affine form on the unit circle is obtained.
The forms $2+(i/n)u_1$ give exactly the prefixes and suffixes,
forcing both cuts at each gap between consecutive readers.

Null readers ($t_i=\|b_i\|$) have a private site at $b_i$ by
spacelikeness and hear only on $[0,b_i]$. For the strict readers
avoid those finitely many rays. With at most one strict reader
this takes at most one further site. Otherwise each pair of strict
forms changes order, so crosses twice transversely. Choose a
generic base direction and take all cuts between consecutive
values to serve one orientation of every pair.

Stereographically parametrize the other directions by $x\in\mathbb R$
with the base at infinity. Multiply all values by $1+x^2$.
We now have quadratic graphs with distinct leading coefficients,
each pair meeting twice. For a pair in increasing order at the
base, the reverse comparison holds on a bounded open interval.
To serve it, take a point strictly between the two graphs over
that interval. This is the open lens of the two curves.

Conversely every such quadratic family gives an instance. Add
a common $C(1+x^2)$ for strict positivity after division, including
at infinity. The resulting functions on the circle are positive
affine forms. Thus if $\tau$ points are necessary and sufficient
to pierce the open lenses, the site minimum lies between $\tau$
and $\tau+n-1$. A threshold tied on its lower side can always be
raised a little while keeping the strict misses.

[Agarwal, Nevo, Pach, Pinchasi, Sharir and Smorodinsky,
Theorem 2.19](https://math.nyu.edu/~pach/publications/lensesvegso.pdf#page=18)
cut pairwise intersecting pseudo-parabolas into $O(n^{4/3})$
pseudo-segments, allowing concurrent crossings. Each lens has
a cut on at least one of its two closed boundary arcs. Otherwise
two uncut pieces intersect twice. At each cut take a generic
abscissa just to its left and just to its right, with no
intervening crossings. On each side sample just above and below
the cut graph. Every incident lens containing the cut on its
boundary contains one of the four samples.

Here is a greedy procedure requiring no access to the cuts.
Among remaining pairs choose one with the earliest right endpoint.
Just to its left choose a generic abscissa after every strictly
earlier crossing. Take levels just above and below each of the two
graphs there. This serves every remaining pair sharing a graph
whose open interval meets the chosen open interval. Delete those
pairs and repeat. The chosen intervals on any given graph have
disjoint interiors. Charge each chosen pair to a cut on one of
its boundary arcs. At most two closed chosen intervals on that
graph contain the cut. The theorem now gives the site bound.
All samples can avoid the finitely many forbidden directions.

Can the bound be made linear? A piercing point may serve lenses
on many unrelated pairs of curves. A cut is assigned to one curve.
The cutting result only provides an upper bound for this question.

## Checks

[Lean](../PhysicalMemory/BitCost.lean) proves the individual cut,
the ordered bound, the equality count and both exact prices for
menus skipping at most one reader. The [statement audit](../papers/LEAN.md)
gives the precise scope. No geometry or probability assumption
enters these results.

Run `./check.sh bit_cost plane_sites private_bits`.
The [cost checker](../checks/bit_cost_check.py) enumerates the
32,650 feasible menus of nonempty proper audiences with at most
one skip through six readers, checks ranks of 1,002 weighted
codes through five, compares the weighted recurrence with 680
exhaustive calculations and checks balanced menus through 34.
It also verifies the fractional cover of the truncated cube,
uses exact rational landing tests in the plane through 14
readers and checks 174 impossible sets of maxima in finite
moment curve blocks by real linear arithmetic. The [plane
checker](../checks/plane_sites_check.py) verifies actual strict
receipts and the greedy procedure in 180 arrangements including
multiple crossings. The asymptotic bounds are written proofs.
The manuscript is `delivery.tex` in the separate checkout.
