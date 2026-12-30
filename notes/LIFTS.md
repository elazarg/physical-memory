# One finite order rules out all flat tori of a given dimension

The [43 events that detect tides locally](TIDES.md#three-or-more-dimensions-of-space)
can occur on a [flat cylinder](CYLINDER.md). One signal gets there by going
the other way round. Making a long row of copies [beside one event](CLOSED.md#many-copies-beside-one-event)
bounds the duration of one copy, but a torus can have a very short loop
compared with its diameter.

**In three spatial dimensions a different order of 4,554 events works
against every flat torus at once.** It occurs in any open region of a smooth
static product where the spacetime Weyl tensor is nonzero. The number is
an upper bound. The argument below works in every spatial dimension $d\ge3$.

The idea is to force signals to use independent directions around the torus.
When they use all the periodic directions, we get a lower bound on the
time needed for the experiment in terms of the diameter of the periodic
part. This protects selected comparisons when we discard those directions.

## Statement and scope

Use ordinary time over a smooth connected complete Riemannian space $X$ of
dimension $d$. Write $a\ll b$ when $t_b-t_a>d_X(x_a,x_b)$ and $a\perp b$
when $|t_b-t_a|<d_X(x_a,x_b)$. An order specifies one of the two strict
time directions or strict spacelike separation for each pair. Positions
are freely chosen. In the program interpretation all parts may move
slower than signals, all signals arrive, and the [pattern program](HORIZONS.md#statements)
uses read values alone. All sizes below count events.

**Theorem.** Suppose a finite order $P_0$ is impossible in Minkowski space
with $d$ spatial dimensions and occurs in every nonempty open subset of
some open spacetime region $U$ over $X$. Assume $U$ is nonempty. There is
an order $P_d$ depending only on $P_0,d$ that still occurs in every such
subset and is impossible over every $\mathbb R^d/\Lambda$ for a discrete
group of translations $\Lambda$ of any rank.

**Application.** For $d\ge3$ use [TIDES, Theorem 2](TIDES.md#three-or-more-dimensions-of-space)
as the local input. Its order has $3+8(d+1)+2^d$ events. A nonzero Weyl
tensor stays nonzero in an open region. In particular, if $X$ is Ricci-flat
and nonflat, the product $-dt^2+g_X$ is Ricci-flat and its Weyl tensor is
its Riemann tensor, nonzero somewhere. This gives one test per dimension
for all such sources, including [Calabi–Yau manifolds](CALABI.md).

The target class matters. Flat manifolds whose deck transformations include
rotations would need a further argument. A complete [hyperbolic space with
infinitely many handles](UNIVERSAL.md) can realize every finite order.
The proof here and the local input from TIDES are on paper and have yet to
be independently checked.

## How many directions must the signals use?

Fix a spatial dimension $d$. At step $m$, assume $P_{m-1}$ has already
been excluded over all translation quotients of rank less than $m$.
Enclose one copy between two new events $a,b$, with $a\ll x\ll b$ for
every member $x$. Suppose this occurs over a quotient of rank $m$.

**Lemma 1 (consistent lifts).** Fix a lift of $a$. Among the lifts of $b$
reached by paths through this finite experiment there are $m+1$ affinely
independent ones.

*Proof.* Give each event $x$ a reference spatial lift $\tilde x$, using
the fixed one at $a$. For each comparison $x\ll y$ choose one shortest
spatial path, traversed during the available time. Lift it starting at
$\tilde x$. It ends at $\tilde y+g_{xy}$ for some $g_{xy}\in\Lambda$.
The gain $g(P)$ of a directed path of comparisons is the sum of its edge
labels. Let

$$
H=\langle g(P)-g(Q)\mid P,Q\text{ go from }a\text{ to }b\rangle_{\mathbb Z}
\ \subseteq\ \Lambda .
$$

For any two paths from $a$ to $x$, append the same path from $x$ to $b$.
Their gains differ by an element of $H$. Thus
$\tilde x+g(P)\pmod H$ is a well-defined lift of $x$ to $\mathbb R^d/H$,
where $P$ is any path from $a$ to $x$. Appending a single edge shows that
each chosen reach survives. Spacelike pairs survive because distances can
only increase in the cover. Conversely, any subgroup allowing consistent
lifts of **these chosen paths** must contain $H$.

If the endpoints $\tilde b+g(P)$ spanned an affine space of dimension
less than $m$, the discrete subgroup $H$ would have rank less than $m$.
The lifted copy of $P_{m-1}$ would contradict the induction hypothesis.
This proves the lemma. A proper subgroup of full rank causes no problem.
$\square$

**Relation to Multitubes.** Give each vertex the fiber $\Lambda/H$ and
each edge the map $z\mapsto z+g_{xy}\pmod H$. The continuation argument
proves path independence from $a$. The consistent lifts form the unique
section with value zero there. This is exactly the implication of
`Maths.Transport.existsUnique_isRootedSection_iff_pointwise_path_independence`
in [Multitubes, Exact.lean](https://github.com/elazarg/multitubes/blob/c754d1a86fbc389a76747b99730674a235508653/Maths/Multitubes/Exact.lean#L136-L147).
Testing directed cycles alone would say nothing on this acyclic graph.
This describes a possible formalization. The proof above is self-contained
and the geometry build does not import Multitubes. [NETWORKS](NETWORKS.md#the-correspondence)
uses a different theorem about scheduling.

## What one enclosed copy costs

Write $V=\operatorname{span}_{\mathbb R}\Lambda$. The spatial quotient is
$V^\perp\times(V/\Lambda)$. Let $D$ be the diameter of $V/\Lambda$, equal
to $\sup_{v\in V}d(v,\Lambda)$ by translation invariance. Project spacetime
by $\pi(t,x)=(t,x_{V^\perp})$. For a future causal projected pair set

$$
\tau(a,b)=\sqrt{(t_b-t_a)^2-\|x_{b,V^\perp}-x_{a,V^\perp}\|^2}.
$$

All the lifted paths in Lemma 1 have length strictly below $t_b-t_a$.
Their final $V$ coordinates therefore lie in the **open** ball of radius
$\tau(a,b)$ about the initial $V$ coordinate. Choose $m+1$ affinely
independent ones, translated by that common center to $u_0,\ldots,u_m$.
In particular the $m$ independent lattice vectors $u_i-u_0$ have norms
less than $2\tau(a,b)$. This proves $\lambda_m<2\tau(a,b)$ directly for
the last successive minimum $\lambda_m$. These vectors need only span
$V$ over the reals. They need not be a basis of $\Lambda$.

**Lemma 2 (diameter).** For every enclosed copy,
$D<k_m\tau(a,b)$, where

$$
k_m=
\begin{cases}
1 & m=1,2,\\
\lceil\sqrt{(m+1)/2}\rceil & m\ge3.
\end{cases}
$$

*Proof.* Put $\rho=\max_i\|u_i\|<\tau(a,b)$. Given $x\in V$, write
$x=\sum a_i u_i$ with $\sum a_i=0$, using the basis $u_i-u_0$ of $V$.
Any integers $n_i$ summing to zero give a lattice point $\sum n_i u_i$.
Rounding the coefficients of $u_i-u_0$ to nearest integers already
gives $D\le m\rho$ by the triangle inequality. Here is a better rounding.

Start at $z=a$ and let $f_i=z_i-\lfloor z_i\rfloor$. Keep the sum of the
coordinates fixed and consider

$$
\Phi(z)=\left\|\sum_i(z_i-a_i)u_i\right\|^2+
2\rho^2\sum_i f_i(1-f_i).
$$

If a coordinate is fractional, at least two are. Change two by $s,-s$
up to the first integer hit in either direction. On this interval the
coefficient of $s^2$ is $\|u_i-u_j\|^2-4\rho^2\le0$, and the function
is continuous at both endpoints. One endpoint has value at most the
current value. Choose it and repeat. The final squared distance to the
chosen lattice point is at most $\Phi(a)\le(m+1)\rho^2/2$.

For $m=1,2$ the original fractional parts sum to zero, one or two.
Zero needs no rounding. For sum one put $\bar u=\sum f_i u_i$. Then

$$
\sum_i f_i\|u_i-\bar u\|^2
=\sum_i f_i\|u_i\|^2-\|\bar u\|^2\le\rho^2 .
$$

Round one coefficient up at an index of positive weight with
$\|u_i-\bar u\|\le\rho$, and the others down. For sum two there are
three coordinates. Apply the sum-one argument to $1-f_i$, rounding one
coefficient down and the other two up. The error changes sign. Thus
$D\le\rho$ in both low ranks. $\square$

## Keeping a missed signal after projection

Write $p'\le q'$ for a future causal comparison in the projection, allowing
equality and light contact. For a future causal vector $u=(t,x)$ put
$L(u)=\sqrt{t^2-\|x\|^2}$. For another such vector $v=(s,y)$,
Cauchy–Schwarz applied to $(x,L(u))$ and $(y,L(v))$ gives
$ts-x\cdot y\ge L(u)L(v)$. Hence $L(u+v)\ge L(u)+L(v)$.

Each strict reach survives projection. In the other direction, if
$a'\le b'$ and $\tau(a,b)>D$, then $a\ll b$ by the product distance
formula. A chain of $k_m$ enclosed copies sharing successive endpoints
has projected duration greater than $D$ by Lemma 2 and superadditivity.

**Lemma 3.** Let such a chain start at $a$ and end at $b$.
If $a\perp q$, then $b'\le q'$ is impossible. If $q\perp b$, then
$q'\le a'$ is impossible.

Indeed, in the first case the projected chain followed by the supposed
comparison would give $\tau(a,q)>D$, forcing $a\ll q$. In the second
case prepend the supposed comparison to force $q\ll b$. $\square$

## The induction and the event count

Let $r=d-m$ be the spatial dimension left by projection. We give an order
possible with $r+1$ Euclidean spatial coordinates. Replace selected events
by chains as above, with the selected event as one end. Two consecutive
enclosed copies share a tip. Between distinct blocks keep **all** the old
comparisons, so blocks at incomparable events are entirely spacelike to
one another. A singleton counts as a block.

This replacement preserves occurrence in every nonempty open subset of
$U$. A finite strict Euclidean configuration fits at sufficiently small
scale in a spatial normal chart, since rescaled distances converge to
Euclidean distances. Choose small neighborhoods of its events preserving
all cross comparisons. Inside each, place successive tips on a short
vertical interval. Each intervening open diamond contains a copy of
$P_{m-1}$ by induction. This defines one order independently of the
chosen placement. A quotient of lower rank already fails on any one copy.

### At least two spatial coordinates left

Put $l=r+2$. Take a basis of $l$ future null vectors $v_i$ in spacetime
of dimension $l$, for instance $(1,w_i)$ with $w_i$ the vertices of a
regular simplex on the unit sphere. Start with $p_i=-v_i$ and $b_i=v_i$.
Write $Q(t,x)=\|x\|^2-t^2$ and $B$ for its bilinear form.
For each list of $l$ signs take a witness $q$ near zero with those signs
of $B(q,v_i)$. This is possible by invertibility of the linear map.
Scale each witness small enough that the linear terms in
$Q(q\pm v_i)=Q(q)\pm2B(q,v_i)$ decide the signs. Thus at every index
one of the following holds.

| Sign | Comparisons |
|---|---|
| $-$ | $p_i\ll q$ and $q\perp b_i$ |
| $+$ | $p_i\perp q$ and $q\ll b_i$ |

Move each $p_i$ slightly earlier and $b_i$ slightly later to get
$p_i\ll b_i$. Perturb times to remove any remaining contacts, keeping
all strict requirements. Fix the full induced order once. End a chain
at each $p_i$ and start one at each $b_i$. Leave the witnesses alone.

Suppose the resulting order occurs over a rank-$m$ quotient. In the
projection the affine functions

$$
h_i(z)=Q(z-p_i')-Q(z-b_i')
$$

still give the prescribed signs at $q'$. For a minus sign Lemma 3
excludes $q'\le b_i'$. If $Q(q'-b_i')\ge0$, the first term is strictly
negative. Otherwise $p_i'\ll b_i'\ll q'$. With $u=b_i'-p_i'$ and
$v=q'-b_i'$ future timelike,

$$
Q(u+v)-Q(v)=Q(u)+2B(u,v)<0
$$

since $B(u,v)\le-L(u)L(v)<0$. For a plus sign Lemma 3 excludes
$p_i'\le q'$. Either $Q(q'-p_i')\ge0$ and the second term is negative,
or $q'\ll p_i'\ll b_i'$ and the same inequality gives $h_i(q')>0$.

There are $l$ functions on a projected **spacetime** of dimension
$r+1=l-1$. Their linear parts are dependent. Some nonzero combination
is constant. Choosing the signs of its nonzero coefficients and then
the opposite signs makes that constant both positive and negative.
This excludes the placement.

### One spatial coordinate left

In a plane put $p_i=(0,w_i)$ and $b_i=(3/2,-w_i)$ for the three vertices
of an equilateral triangle on the unit circle. Then $p_i\ll b_j$ for
$i\ne j$ and $p_i\perp b_i$. End chains at the three $p_i$ only.
Lemma 3 excludes $p_i'\le b_i'$. In the two coordinates $t+x,t-x$
of the projection, at least one coordinate of $p_i'$ must exceed the
corresponding coordinate of $b_i'$. Two indices must use the same
coordinate, contradicting the strict cross comparisons.

### No spatial coordinates left

Use two spacelike events, ending a chain at each. By Lemma 3 their
projections cannot be ordered in either direction, impossible on a time
axis. This finishes the induction. $\square$

### Sizes

Write $N_m=|P_m|$ and $A_m=k_m(N_{m-1}+1)+1$ for the size of one chain
including both ends. With $r=d-m$, the three constructions give

$$
N_m=
\begin{cases}
2(r+2)A_m+2^{r+2} & r\ge2,\\
3A_m+3 & r=1,\\
2A_m & r=0.
\end{cases}
$$

| Spatial dimension | $N_0$ from TIDES | $N_1$ | $N_2$ | $N_3$ | $N_4$ | $N_5$ | $N_6$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 43 | 376 | 1,137 | **4,554** | | | |
| 4 | 59 | 642 | 5,168 | 31,020 | **124,086** | | |
| 5 | 83 | 1,084 | 10,892 | 174,312 | 1,045,884 | **4,183,542** | |
| 6 | 123 | 1,878 | 22,624 | 452,542 | 7,240,712 | 43,444,284 | **173,777,142** |

For comparison, taking $m$ copies and replacing **every** event in the
sign construction at every rank gives the recurrence
$N_m=(2(r+2)+2^{r+2})(m(N_{m-1}+1)+1)$. It gives 726,800 events in
dimension three. Both counts are construction sizes. How small one order
can be, and how much of the argument survives rotational holonomy, remain open.
