# One missing order identifies the round sphere in each dimension

**Theorem.** For each fixed spatial dimension $d\ge2$ there is one
finite strict partial order $P_d$ with the following property. For
every smooth connected closed Riemannian $d$-manifold $X$,
$$
 P_d\text{ does not occur over }X
       \quad\Longleftrightarrow\quad
 X\text{ is a round sphere up to scale}.
$$

Here are upper bounds on the number of events.

| Spatial dimension | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| Events | 41 | 34 | 50 | 74 | 106 | 154 |

Take ordinary time and distance on $X$, with every event's time and
position freely chosen. Comparable events must be strictly timelike,
unrelated ones spacelike. Threads and registers can move freely
slower than signals. All signals arrive. A single program with one
specified list of read values suffices by [the pattern theorem](PATTERNS.md#statements).
A negative answer means impossibility over all placements and schedules.
Failing to see a result in finitely many runs cannot establish this.

The same orders do more. Among **complete** connected smooth
$d$-manifolds they fail exactly on the three simply connected models
of constant curvature, up to scale. Thus [one further question](STATIC.md#the-sphere)
separates the Minkowski outcomes from all others in this class.
For general worlds the [question about short laws](AXIOMS.md#the-question-that-is-left)
remains open.

The construction builds on [ROUND](ROUND.md), [TIDES](TIDES.md) and
[STATIC](STATIC.md). In dimension three Lean checks both the
35-event theorem `Notes.round_iff` and the 34-event theorem
`Notes.round_shorter`. The other dimensions are research proofs on paper.

## Two ingredients

Write $D(p,q)=(t_q-t_p)^2-d(x_p,x_q)^2$. In the flat model there are
vectors in dimension $d+3$ whose pairings have the signs of $D$.
On the unit sphere use
$$
       (x,\cos t,\sin t),\qquad
       \langle P,Q\rangle=x\cdot y-\cos(t-s).
$$
All self-pairings vanish. For a spacelike pair the product is negative.
For a strict comparison it is positive **provided there is a third
event unrelated to both**. Indeed the time gap is less than the sum
of the distances via that third event, at most $2\pi-d(x,y)$ by
using its antipode. See [ROUND](ROUND.md#why-it-fails-on-the-round-sphere-and-in-flat-space).
The hyperbolic product is conformal to the interior of the future
cone in Minkowski space by using $e^t$ times the point of the unit
hyperboloid.

We replace a group with $k$ earlier partners by copies labelled by
$k$ signs, one per partner. For each earlier group a plus requires
a strict comparison with **every** copy of that group, a minus requires
incomparability with every copy. A row with no partners has one
copy. Pairing with any positive combination from the earlier group
therefore gives the same sign. If all $2^k$ lists are present we can
take a strictly positive combination of the new vectors orthogonal
to all $k$ earlier combinations. Pair opposite signs to cancel one
coordinate at a time. The $k$ earlier combinations are also independent,
by testing any proposed dependence against its signs. This is
[halving](TIDES.md#halving).

For existence, start with one mark per group, with the partner pairs
in light contact and all other signs already strict. Suppose the
gradients at each mark of its $k\le d$ contacts with earlier marks
are independent. Use only unique shortest routes without conjugate
endpoints. In **reverse** order replace each mark by copies in the
desired open sign regions on a small spacelike disk. A timelike normal
outside the span of the metric duals of the gradients gives full
rank on its perpendicular space. The disk can be locally acausal.
All strict signs already obtained persist, so later rows in the table
control earlier rows. Each group is an antichain.

## Dimension two

The starting incidence diagram is the one used by
[Nenashev and Baranovskii](https://arxiv.org/abs/2312.03487)
and [TIDES](TIDES.md#two-dimensions-of-space). We use a different
triangle and resolve four contacts together. This makes one order
work for a gradient of curvature and for a second light route.

### The 41 events

Use the following three flashes at time $-1$ and three at time $+1$,
with coordinates in fifths.

| Place | $5x$ | Early | Late |
|---|---|---|---|
| $U$ | $(-4,2)$ | 1 | 2 |
| $V$ | $(-1,3)$ | 3 | 4 |
| $W$ | $(0,0)$ | 5 | 6 |

At time zero use six more positions. The two listed in each row
are at distance one from both places indicated.

| Places | Mark | $5x$ | Mark | $5x$ |
|---|---|---|---|---|
| $U,V$ | $a$ | $(-4,7)$ | $b$ | $(-1,-2)$ |
| $U,W$ | $c$ | $(0,5)$ | $d$ | $(-4,-3)$ |
| $V,W$ | $e$ | $(4,3)$ | $f$ | $(-5,0)$ |

Keep the strict comparisons and incomparabilities of this picture
except for the 24 light contacts, which are decided as follows.

* Both $e,f$ miss 5 and precede 6. Here “miss” means spacelike.
* For the other twenty contacts use all sign lists in this table.
  Whenever the sign is plus, the direction is from earlier time
  to later time in the picture.

| Group | 1 | $a$ | 2 | $b$ | 3 | 4 | $c$ | $d$ | 5 | 6 | $e$ | $f$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Partners | | 1 | $a$ | 1,2 | $a,b$ | $a,b$ | 1,2 | 1,2 | $c,d$ | $c,d$ | 3,4 | 3,4 |
| Copies | 1 | 2 | 2 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 |

The three time levels are antichains. All early copies precede all
late copies, so transitivity holds. Every comparison used below
is between a letter and a number. Each number has one of the
nonpartner letters unrelated to it regardless of the copies. These
are $e$ for 1,2, $d$ for 3,4 and $a$ for 5,6. This supplies the
third event needed for the spherical signs.

### Why the three models fail

Take the orthogonal combinations in table order. Write $N_i$ for
the combinations of the numbered marks, and $A,\ldots,F$ for those
of the letters. In an ambient space of dimension five put
$$
 L=\langle A,B\rangle^\perp,\quad
 M=\langle C,D\rangle^\perp,\quad
 R=\langle N_3,N_4\rangle.
$$
$L,M$ have dimension three by the signs of 3 and 5 respectively.
$R$ has dimension two by the signs of $e$.

The two planes $\langle N_1,N_2\rangle$ and $\langle N_5,N_6\rangle$
in $M$ meet in a nonzero vector $w$. The first is a plane by
the signs of $b$. The second is a plane because $A$ is negative
on both $N_5,N_6$, while $E$ is negative on $N_5$ and positive
on $N_6$. Now $w\in L$. Writing $w=\alpha N_5+\beta N_6$ and
pairing with $A$ shows that $\alpha,\beta$ have opposite signs.
Consequently $E,F$ have the **same** nonzero sign on $w$.

But both annihilate the plane $R$ in $L$, so their restrictions to
$L$ are proportional. On $N_1\in L$ their signs are **opposite**
since $e$ is outside the unit circle about $U$ and $f$ inside.
This is the contradiction.

### A surface of nonconstant curvature

Choose a point where $\nabla K\ne0$ and the second coordinate axis
in the direction of this gradient. Boost the twelve initial marks by
$$
 (t,x,y)\longmapsto((5t+3x)/4,(3t+5x)/4,y).
$$
Use normal spatial coordinates and shrink space and time by $\rho$.
For two boosted spatial vectors $p,q$ write $[p,q]=p_1q_2-p_2q_1$.
The squared gap divided by $\rho^2$ is its flat value plus
$$
 [p,q]^2\left(\frac{\rho^2}3 K+
       \frac{\rho^3}{12}\nabla K\cdot(p+q)\right)+O(\rho^4).
                                                        \tag{1}
$$
For completeness, in polar normal coordinates the transverse Jacobi
length on a unit radial geodesic with initial direction $u$ is
$r-Kr^3/6-(\nabla K\cdot u)r^4/12+O(r^5)$ by its scalar equation.
Squaring gives the corrections to the metric on the angular component.
On the scaled straight segment $z=p+s(q-p)$ the determinant
$[z,q-p]$ is constant. Integrating from zero to one gives (1).
The actual short geodesic differs in scaled coordinates by $O(\rho^2)$
in position and derivative, by smooth dependence and the metric's
$O(\rho^2)$ perturbation. The first variation of the flat energy
vanishes, so the difference in energies is $O(\rho^4)$.

For the 24 contacts let $J$ be the matrix of differentials of the
flat squared gaps with respect to all 36 coordinates. The following
weights, divided by four, give a row $w$ with $wJ=0$.

| $4w$ | $a$ | $b$ | $c$ | $d$ | $e$ | $f$ |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 4 | −3 | −3 | | |
| 2 | −2 | −4 | 3 | 3 | | |
| 3 | −2 | −4 | | | 2 | 4 |
| 4 | 2 | 4 | | | −2 | −4 |
| 5 | | | 3 | 3 | −2 | −4 |
| 6 | | | −3 | −3 | 2 | 4 |

Here are short ways to check the calculation. At each vertex sum
the weighted differences to its partners, obtaining zero. This
works before or after the boost. The first 23 rows, omitting $6f$,
are independent. Use the sequence $1,a,2,b,3,4,c,d,5,e,6,f$.
Each new mark has at most three previous partners when $6f$ is
omitted. The corresponding null directions are distinct and hence
independent in dimension three. This also gives the rank assertion
for the smaller partner lists in the table. Summing the three
coefficients of $K,\partial_1 K,\partial_2 K$ in (1) with these
weights gives $0,0,9/40$ respectively. The
[check](../checks/round_dimensions_check.py) does all the arithmetic
over the rationals.

Set $\delta=\rho^3|\nabla K|/20$. By the implicit function theorem
move the marks by $O(\rho^2)$ in scaled units to obtain squared gaps
$-\delta,-\delta,+\delta$ on $5e,5f,6e$ and zero on the twenty
contacts in the table. Since $wJ=0$, the moves change the weighted
sum only by $O(\rho^4)$. The three prescribed changes contribute
$2\delta$ to the sum of the final gaps. The remaining gap at $6f$ is
therefore
$$
 \rho^3|\nabla K|(9/40-1/10)+O(\rho^4)>0.
$$
All noncontacts keep their signs. Spreading gives the order.

### Constant curvature with a second route

Every remaining complete surface of constant curvature is a nontrivial
quotient of a simply connected model. Apply [the concentration argument](STATIC.md#concentrating-a-figure-along-the-ray)
to the **unboosted** flat picture with $F=f$, $G=6$. For $u=t+x$,
$u(G)=1$ is the unique maximum and $u(F)=-1$. The only other
marks with $u\le-1$ are the three early flashes. They all strictly
precede $G$. Thus we can make the projection of $f$ strictly precede
6 by the second route, with every other original sign preserved,
including all 23 remaining contacts with their unique minimizing lifts.

Now perturb the flat picture *before* that fixed conformal map. Use
the same independent 23 rows as above to make the signs of $5e,5f,6e$
negative, negative, positive while keeping the twenty contacts.
Choose the perturbation small enough that all strict comparisons
and all needed gaps to competing lifts persist. This includes the
strict precedence on the second route. The gradients for spreading
remain independent. Spreading finishes the construction.

## Dimensions three and higher

Let $r+s=d+3$ with $s=\lfloor(d+3)/2\rfloor$ and $r\ge s$. Make
two antichains $x_1,\ldots,x_r,x_*$ and $y_1,\ldots,y_s,y_*$,
each name denoting a group. Put the ordinary groups in alternating
order $x_1,y_1,x_2,y_2,\ldots$, finishing with $x_r$ if $r>s$.
Append $x_*,y_*$. The partners of each group are all earlier groups
on the other side except that $x_*,y_*$ are unrelated throughout.
A plus always means $x<y$.

Use all sign lists with three omissions.

* Omit the all-minus list at both $x_*$ and $y_*$.
* Omit $(+,-,\ldots,-)$ at $y_*$. This is the extra saving over
  [ROUND](ROUND.md#the-order) for $d=3$.

There are $5\cdot 2^s-6$ events for $r=s$ and $7\cdot 2^s-6$ for
$r=s+1$. Each $y$ has a missing $x$, using the $x_*$ copies for
the ordinary $y$ groups. This supplies the spherical sign test.

### The obstruction and the saved event

Use the pairing above in dimension $d+3$. Take the orthogonal
combinations of the ordinary groups in table order. Write them as
$X_i,Y_j$. Each $X_i$ is orthogonal to each $Y_j$.

For the missing all-minus vector at $x_*$ borrow a real $y_*$
vector $Z$ whose first sign is minus. It is negative on all
ordinary $y$ vectors. The completed $x_*$ lists prove independence
of the $Y_j$ and give a positive combination $X_*$ annihilating
them all. Every real $y_*$ vector is strictly negative on $X_*$.
The pairing with $Z$ itself can be zero, but all pairings with
the real $x_*$ vectors are strictly negative.

Now cancel the first coordinate at $y_*$ **first**. For each list
of the last $r-1$ signs except the all-minus list we have the two
choices of first sign. Combine them to annihilate $X_1$. For the
remaining list take $X_1$ itself. It is a single vector of square
zero, negative on every other ordinary $X_i$ and on $X_*$. The
last assertion uses our choice of the first sign of $Z$.

The resulting vectors test every sign list on $X_2,\ldots,X_r$
while annihilating $X_1$, so the $X_i$ are independent, since
$X_1\ne0$. Halving again gives a vector $Y_*$ annihilating all
$X_i$ but strictly negative on $X_*$. This is impossible. The
$s$ independent constraints from the $Y_j$ have a common kernel of
dimension $r$, already spanned by the $X_i$. It must contain $X_*$.

In particular the 34 events for $d=3$ are obtained by deleting
the specified one from [the 35](ROUND.md). Any placement of
the latter already proves existence for the 34. The
[Lean proof](../PhysicalMemory/RoundTest/Shorter.lean) uses the
ordinary $y_3$ signs directly to prove independence of $X_1,X_2,X_3$.

### The flat picture

Use a spatial orthonormal basis $e_1,\ldots,e_d$. Take all sources
at time zero at the unit vectors
$$
 -e_1,\ e_1,\ e_2,\ e_4,\ldots,e_r,\quad -e_2 .
$$
The last is $x_*$. For the targets use $(\sqrt{1+|z|^2},z)$ with
$$
 z=-e_3,\ 0,\ e_3,\ e_{r+1},\ldots,e_d,\quad 2e_3 .
$$
The last is $y_*$. All cross pairs are light contacts. On each
side all distinct marks are spacelike. At any source the $s$
directions to ordinary targets are independent. First read the
extra axes separately, then use the three distinct null directions
left. At any target the $r$ directions to ordinary sources are
independent for the same reason. Thus the contact equations needed
for spreading have full rank. Here $r,s\le d$.

### Unequal sectional curvatures

In a manifold without constant sectional curvature, Schur's theorem
gives a point at which sectional curvatures differ. We may take
$K_{13}>K_{23}$. Indeed if every unit vector saw the same curvature
in all planes containing it, comparison along intersecting planes
would make all sectional curvatures equal at the point. Diagonalize
the sectional curvature quadratic form with $e_3$ fixed.

Shrink the flat picture by $\rho$ in normal coordinates as in
[ROUND](ROUND.md#nonconstant-curvature). Keeping the ordinary
targets fixed, move each source to achieve contact with all $s$ of
them, then move $y_*$ to achieve contact with the $r$ ordinary
sources. The displayed independence gives these moves by the
implicit function theorem, of size $O(\rho^2)$ in scaled units.

Use the same weights on the square and its four axial targets
as in ROUND, giving the extra axes weight zero. Explicitly,
$a=(1,1,-1,-1)$ on the square and $b_*=-1$ with $b$ annihilating
$1,z_3,\sqrt{1+z_3^2}$ on the four axial targets. Both are affine
dependences including the time coordinates. The moves cancel in
the first variation of the weighted sum with weights $a_i b_j$.
The only remaining scaled squared gap is
$$
 D_{**}/\rho^2 =
 -\tfrac23\rho^2(K_{13}-K_{23})(\sqrt5-1)(\sqrt5-\sqrt2)
       +O(\rho^3)<0 .
$$
This follows by (1) to second order in each corresponding tangent
two-plane. The extra axes do not enter the sum. Spreading now works.

### Constant curvature and a second route

Use the two shortest lifts of [ROUND](ROUND.md#constant-curvature-with-a-second-route)
from a point to a cut point halfway along a shortest segment to
another lift. Apply [conformal concentration](STATIC.md#concentrating-a-figure-along-the-ray)
with $F=x_1$ and $G=y_*$. Their $t+x^{(1)}$ values are the unique
minimum and maximum. Every other pair has a strict gap to competing
lifts. The second route for $F,G$ goes from too long to too short
as the aligned segment is lengthened through the cut point.

One detail when $r>3$ is the independence of the $r$ gradients at
$G$ **using the second route**. At the exact cut point the incoming
null directions of the first and second routes are different. We
can vary the aligning map by an arbitrarily small Lorentz transformation
fixing both ends of the original null segment. In flat null coordinates
with the segment on the $u$ axis, these transformations include
$$
 (u,v,w)\longmapsto
 (u+2c\cdot w+|c|^2v,\ v,\ w+cv).
$$
On null directions other than the $u$ axis, normalize $v=1$.
Such a direction has $u=|w|^2$. The transformation translates $w$
by $c$. A proper linear subspace cannot contain an open set of
$(|w|^2,1,w)$, by polynomial identity. Pulling back the fixed second
direction therefore lets us put it outside the span of the other
$r-1$ flat directions. Make this choice before the last small
perturbation. The strict gaps persist. At $F$ no earlier partner
requires a gradient.

In the original picture move only $G$, to
$$
 G_b=\left(\sqrt{5-2b+(r-1)b^2},\
  2e_3+b(e_1+e_2+e_4+\cdots+e_r)\right)
 \qquad (b>0).
$$
The direct squared gaps with $x_1,x_*$ are $-4b$ and all other
source gaps remain zero. Vary the alignment a little on either
side of the cut, then choose $b$ sufficiently small. The second route
still changes sign between these settings. At an intermediate alignment
it is a contact and now the unique minimizing route for $x_1,G_b$.
The direct miss from $x_*$ stays a miss, and all required ranks
persist. The short minimizing routes have no conjugate endpoints,
including for the spherical cover where the cut used here is at most
halfway to the antipode. We can spread. This proves the theorem.
$\square$

## From orders to programs

There is a useful saving in the general translation. Keep all covers
of the order and a miss on each ordered [critical pair](ROUND.md#one-fixed-question-about-read-values).
Use one thread per event. At an event $p$ do the following, breaking
ties within each step by any fixed ordering.

1. For each incoming cover, read the earlier event's positive bit
   and require 1. If $p$ has outgoing misses, read its own helper
   bit and require 1.
2. If $p$ has outgoing covers, write its positive bit once with 1.
   For each incoming miss read the other event's helper bit and
   require zero.

All bits start at zero. One helper thread per **tail** of a miss writes
its helper bit once with 1. The same positive bit serves all outgoing
covers, and the same helper bit all outgoing misses of that event.
Place a mark between steps. A cover gives a strict reach from mark to
mark. For a miss, news already present at the first mark is absent
at the second, ruling out that reach. The critical pairs suffice by
transitivity. Unused light contacts and ties can be perturbed away.
Conversely in a strict placement send the positive bit just after the
event, placing its register there, and arrange for the helper bit to
land just before. Strict margins allow all reads at the requested
cuts. All threads and registers can stay at their chosen positions
here. Programs only ask for read values, allowing arbitrary placement
and subluminal motion in the impossibility direction as well.

| Dimension | Events | Covers | Critical pairs | Tails of covers | Tails of misses | Operations |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 41 | 221 | 278 | 31 | 38 | 606 |
| 3 | 34 | 132 | 224 | 14 | 31 | 432 |

Count one read per constraint, one write per tail of a cover, and
a write and a read per tail of a miss. This shares bits across a
fixed group of comparisons. [The optimality argument for 979](ROUND.md#one-fixed-question-about-read-values)
concerns the older translation with a separate bit per pair on
the earlier 35-event order.

## Checks and questions

Run `./check.sh round_dimensions round static`.
The [new check](../checks/round_dimensions_check.py) constructs
the surface order, checks all its pairs and the signs of the
spherical witnesses, computes the stress and expansion in rational
arithmetic and checks the changed route on a flat cylinder. It
also checks the counts and ranks for dimensions three through nine,
and that the 34-event order is the prescribed restriction of the
35. It does not check the differential geometry in arbitrary spaces.

The [lower bound of eleven](ROUND.md#how-small-could-the-test-be)
applies in every dimension here. What are the true minima? Can the
exponential bound in $d$ be made polynomial? Which other individual
closed shapes, if any, can be isolated by a single negative answer?
