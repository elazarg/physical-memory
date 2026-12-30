# One missing order identifies the round three-sphere

**Theorem.** There is a fixed order $P$ on **35 events** with the following
property. For a smooth connected closed Riemannian three-manifold $X$,

$$
 P\text{ does not occur over }X
 \quad\Longleftrightarrow\quad
 X\text{ is a round three-sphere up to scale}.
$$

Thus a negative answer can determine the entire shape. A positive answer
leaves open even whether the sectional curvature is constant. For instance,
every flat three-torus gives a positive answer.

[One test in each dimension](ROUND-DIMENSIONS.md) now gives 41 events
on surfaces, 34 here by deleting one event, and bounds for every
higher dimension. It also gives a shorter translation to read values.

Use ordinary time, signal speed one and freely chosen events. A comparison
$x<y$ means $t_y-t_x>d(x,y)$, writing $d$ for spatial distance. Every
incomparable pair must satisfy $|t_y-t_x|<d(x,y)$. In the program
interpretation all signals arrive, both threads and registers may move
slower than signals, and [read values alone suffice](PATTERNS.md#statements).
The size here counts events. It is an existence question. Failing to
observe an outcome in repeated runs does not establish impossibility.

The logical implication uses no prior. The average information does.
If the round shape has prior mass $a$, the expected information in the
answer is the binary entropy $-a\log_2 a-(1-a)\log_2(1-a)$ bits,
using $0\log 0=0$. For $0<a<1$ the negative answer alone has surprise
$-\log_2 a$ bits. A prior putting zero mass there can give the test
zero average information even though its negative answer fixes the shape.

The order shortens the [43 events of TIDES](TIDES.md#three-or-more-dimensions-of-space)
by alternating the two sides when replacing contacts by strict signs.
We give a direct proof for static products using just spatial curvature.
The other ingredient is a change to the [second route argument](STATIC.md#a-second-shortest-route).
It gives a **miss** at the last pair, even though the second route can
only make signals earlier.

## The order

There are two antichains of events, the $x$ groups and the $y$ groups.
Make copies in the following list. A copy is labelled by a sign for each
partner group listed in its row.

| Group | Partners | Copies |
|---|---|---:|
| $x_1$ | none | 1 |
| $y_1$ | $x_1$ | 2 |
| $x_2$ | $y_1$ | 2 |
| $y_2$ | $x_1,x_2$ | 4 |
| $x_3$ | $y_1,y_2$ | 4 |
| $y_3$ | $x_1,x_2,x_3$ | 8 |
| $x_4$ | $y_1,y_2,y_3$ | 7 |
| $y_4$ | $x_1,x_2,x_3$ | 7 |

Use all sign lists, omitting only the all-minus list in each of the last
two rows. Between $x_i$ and $y_j$ use the sign in the later row against
the earlier group, independently of which copy of the earlier group is
chosen. A plus means $x<y$ and a minus means incomparable. All pairs
between $x_4$ and $y_4$ are incomparable. This specifies **every pair**.

## Why it fails on the round sphere and in flat space

In both cases we would get vectors in a space of dimension six with a
nondegenerate symmetric bilinear form. Between distinct copies the
product is positive for a comparison and negative for incomparability.
Each vector has square zero.

- In Minkowski space use the [interval product](TIDES.md#halving).
- On the unit sphere use $(u,\cos t,\sin t)$ with $u\in S^3\subset\mathbb R^4$,
  and product $u\cdot v-\cos(t-s)$, of signature $(4,2)$.
  The sign for a spacelike pair follows from $|t-s|<d\le\pi$.
  For $x<y$ we need an upper bound on $t_y-t_x$ as well. Every $y$
  misses at least one $x'$ by the table. The two $x$ events are
  incomparable. Thus
  $$
   d(x,y)<t_y-t_x<d(x',y)+d(x,x')\le 2\pi-d(x,y).
  $$
  The last inequality is the triangle inequality through the antipode
  of $x'$. Hence the product really is positive, even for time
  differences greater than $\pi$.

Restore the two omitted vectors for the following algebra only. For
$x_4$'s all-minus vector use **any existing $y_4$ vector**. It pairs
negatively with every member of the first three $y$ groups. Similarly
use an existing $x_4$ vector for $y_4$'s all-minus vector. All products
between the two enlarged last groups are nonpositive, with every
original product strictly negative. Reusing a vector gives a zero on
its own copy, which does no harm.

In table order replace each group by a positive combination of all its
members orthogonal to the combinations already chosen for its partners.
This is [halving](TIDES.md#halving). Pair opposite signs in one coordinate
and combine with positive weights to cancel that coordinate. The other
signs agree, so iterate. Denote the results by $X_i,Y_j$.

The first three $X_i$ are independent because the enlarged $y_4$ group
pairs with them in all eight orthants. A dependence tested against the
signs of its coefficients is impossible. Likewise the first three $Y_j$
are independent. Their two spans are orthogonal and each has dimension
three. They are therefore each other's orthogonal complements.
Consequently $X_4$ is in the span of the first three $X_i$, so
$X_4\cdot Y_4=0$. Yet the positive combinations give
$X_4\cdot Y_4<0$. This is the contradiction.

## Turning fifteen contacts into the order

Start with four individual $x_i$ and four individual $y_j$, mutually
spacelike on each side. All cross pairs are future light contacts from
$x$ to $y$ except $x_4,y_4$, a strict spacelike pair. Assume the contacts
use unique shortest routes without conjugate endpoints. At any mark
the incoming or outgoing directions to partners are distinct, since
points on the same light ray would violate the same-side spacelike
condition.

Spread the groups in **reverse** table order. At a mark with $k\le3$
partners the differentials of the $k$ arrival gaps are independent.
Indeed their metric duals are nonparallel null vectors. Any three such
directions are independent since the plane of two distinct null lines
contains no third null line. Restrict to a spacelike three-plane on
which the differentials still have rank $k$. Its timelike normal can
be chosen outside their span. Use a small spacelike disk tangent to
this plane. The submersion theorem gives copies in all requested orthants.
The disk can be taken locally acausal in a causally convex neighborhood.

All comparisons already made strict persist for sufficiently small
motions. This is why a copy in a later row controls the comparison
with **every** copy in the earlier row. Each side stays an antichain.
This gives $P$. The same spreading works for the original 43-event
order by starting with the three $y$ marks, then the four $x$ groups,
then $y_4$, and retaining all sign lists.

## Nonconstant curvature

By [Schur's theorem](https://www.wim.uni-mannheim.de/media/Lehrstuehle/wim/schmidt/FSS2024/Riemannian_Geometry/RG.pdf#page=121)
there is a point with unequal sectional curvatures. Choose an orthonormal
frame there with $K_{13}>K_{23}$. For example, take two planes of unequal
curvature, use their common line for $e_3$ and diagonalize the sectional
curvature quadratic form on $e_3^\perp$.

Use tangent coordinates in units of $\rho$, so $(t,v)$ means
$(\rho t,\exp_p(\rho v))$. Start with

$$
 x_i=(0,v_i),\quad (v_1,v_2,v_3,v_4)=(-e_1,e_1,e_2,-e_2),\qquad
 y_j=(\sqrt{1+z_j^2},z_je_3),\quad z=(-1,0,1,2).
$$

At scale zero all sixteen cross pairs are contacts. Write $F_{ij}$
for the squared time difference minus squared distance in these units.
The [normal coordinate expansion](BEND.md#bend-the-line) at these marks gives

$$
 F_{ij}=\tfrac13\rho^2 K(v_i,e_3)z_j^2+O(\rho^3).
$$

The scaled squared distance is smooth through $\rho=0$ by Taylor
expansion at the diagonal. Hold $y_1,y_2,y_3$ fixed. Move each $x_i$
to zero its first three gaps, then move $y_4$ to zero the gaps with
$x_1,x_2,x_3$. Each move is $O(\rho^2)$ by the implicit function theorem.
At scale zero the three differentials in each step are independent
by the null direction argument above.

Take $a=(1,1,-1,-1)$. Write $t_j=\sqrt{1+z_j^2}$ and choose $b$ with
$b_4=-1$ and $\sum b_j=\sum b_jt_j=\sum b_jz_j=0$. This is possible and
unique since the first three points $(z_j,t_j)$ are not collinear.
In particular $\sum a_ix_i=\sum b_jy_j=0$ in the initial flat coordinates,
**times included**.
Consequently the first variation of $\sum a_i b_j F_{ij}$ under
**any** moves of the marks vanishes at scale zero. For example, the
coefficient of a move of $x_i$ is proportional to
$\sum_j b_j(x_i-y_j)=0$. Thus the moves do not affect the leading
term. After the moves,

$$
 F_{44}=\sum_{ij}a_i b_j F_{ij}
 =\tfrac23\rho^2(K_{13}-K_{23})\sum_j b_jz_j^2+O(\rho^3).
$$

We can read off the sign without solving for the weights. Since
$z_j^2=t_j^2-1$ and $b$ annihilates affine functions of time, replace
$z_j^2$ by any monic quadratic in $t_j$. Choose its roots to kill the
first three terms. Their times are $\sqrt2,1,\sqrt2$, so

$$
 \sum_j b_jz_j^2=\sum_j b_j(t_j-1)(t_j-\sqrt2)
 =-(\sqrt5-1)(\sqrt5-\sqrt2)<0.
$$

Thus $F_{44}<0$ for all sufficiently small positive $\rho$.
For the symmetric choice $z=(-2,-1,1,2)$ the same trick with roots
$\sqrt2,\sqrt5$ kills **all four** terms, so that choice loses the signal.
All other strict comparisons persist. Spreading gives the order in
arbitrarily small neighborhoods.

### A direct placement without solving contact equations

The [Lean proof](../PhysicalMemory/RoundTest/Placement.lean) uses the
same asymmetric square. It moves each copy once, by $\rho^3$ times a
fixed displacement in time and normal coordinates. Work with the
coefficient of $\rho^4$ in the **unscaled** squared time gap minus
squared distance. Put $k=K_{13}/3$, $l=K_{23}/3$. The initial entries
are $k_i z_j^2$ with $k_i=(k,k,l,l)_i$.

The [first variation](../PhysicalMemory/RoundTest/Variation.lean)
of this coefficient is the flat one. Indeed, squared distance between
$\exp_p(\rho u)$ and $\exp_p(\rho v)$ divided by $\rho^2$ extends
smoothly enough to $\rho=0$, with value $|u-v|^2$. Changing $u,v$
by order $\rho^2$ therefore gives the ordinary first variation of
that quadratic form. A source displacement adds an arbitrary affine
function of $(t_j,z_j)$ to its row. A target displacement adds an
arbitrary affine function of the first two coordinates of $v_i$ to
its column.

First add $-k_i(t_j-1)/(\sqrt2-1)$ to each row. This cancels the first
three columns and leaves the fourth equal to $k_iD$, where

$$
 D=4-\frac{\sqrt5-1}{\sqrt2-1}=(\sqrt5-1)(\sqrt5-\sqrt2)>0.
$$

Cancel the first three entries of the fourth column. The fourth value
of any affine function on the square is its first plus its second
minus its third. The corner is therefore $2(l-k)D<0$.

Now add a small multiple of a second set of row and column functions.
Prescribe their values at the first three opposite groups. Use the
copy's signs, with zero where the other side decides. In the last two
groups multiply the prescribed signs by a common number large enough
to dominate all the extrapolated fourth values of the earlier groups.
This [splits the fifteen zeros](../PhysicalMemory/RoundTest/Square.lean)
and keeps the corner negative.

For a source, choose the free horizontal displacement perpendicular
to its radius to be twice its time displacement. For a target, impose
the same condition on the vertical displacement. This leaves all
three affine coefficients free since $t_j-2z_j\ne0$. Different copies in
one group must have different displacements because their signs differ.
The [chosen displacements](../PhysicalMemory/RoundTest/Motion.lean)
then separate them strictly in space relative to time. All the signs
hold simultaneously at sufficiently small positive radii.

## Constant curvature with a second route

By the [space form theorem](https://encyclopediaofmath.org/wiki/Space_forms),
the remaining closed spaces other than the round sphere are nontrivial
quotients of the simply connected constant curvature models.
The argument here works also for complete nontrivial quotients.

Take a point $p$ upstairs, a nearest other lift $p'$ of its projection,
and a midpoint $q$ of a segment of length $2a$ between them.
There are exactly two minimizing lifts from the projected start to $q$.
Indeed any further image within distance $a$ of $q$ would give equality
in the triangle inequality from $p$ and must be the same continuation
of the first half as $p'$. Each proper subsegment of the first half
is uniquely minimizing downstairs. See [STATIC](STATIC.md#a-second-shortest-route).
In the spherical case normalize the curvature to one, so $a\le\pi/2$.

Use the same flat square and the same $z=(-1,0,1,2)$.
Take $F=x_1$, $G=y_4$. Their null coordinate $u=t+x^{(1)}$ is respectively
the unique minimum and maximum. Apply the
[conformal concentration of STATIC](STATIC.md#concentrating-a-figure-along-the-ray)
to put this segment on the lifted null ray from $(0,p)$ to $(a,q)$.
All other marks can be put arbitrarily near the start, with their limiting
longitudinal parameters strictly inside the segment. All other pairs
have a strict gap to competing lifts. Keep the concentration parameters
fixed, varying only the final aligning similarity so that the end of
the original ray can run a little short of or beyond $q$. At the shorter
end the way from $p'$ is too long. At the longer end it is strictly
shorter than the available time. These are strict signs of the second
route at the two settings.

Now **before** the conformal map change just $G$ to

$$
 G_b=(\sqrt{5-2b+2b^2},\ b e_1+b e_2+2e_3),\qquad b>0.
$$

It keeps contacts with $x_2,x_3$. Its squared time minus squared
distance to **each** of $x_1,x_4$ is $-4b$. In the chart these two
direct pairs are therefore spacelike throughout the short range of
alignments. All gaps to competing lifts other than the second route
from $F$ persist by taking the range small and then $b$ small.
The two strict signs of this second route persist too. By continuity
some alignment makes it a contact. At that setting the route from
$p'$ is the unique minimizer for $F,G_b$, since the direct way is
too long and all other lifts are farther. The direct miss from $x_4$
remains a miss downstairs.

The chart preserves causal signs upstairs and the short minimizing
segments are free of conjugate endpoints, including on the unit sphere.
We have the fifteen contacts and can spread. This proves the theorem.
It also shows that the original 43-event order has the same negative
answer on exactly the round sphere. For that order the sphere exclusion
above works directly, with no omitted vectors.

### A direct construction with one distant target

Here is a shorter argument for the 35 events, as used in
[Lean](../PhysicalMemory/RoundTest/Round.lean). In the closed case
[the cut point argument](../PhysicalMemory/RoundTest/Cut.lean)
gives either a round sphere or two shortest routes from some $p$ to
some $q$ at distance $L>0$, with $L<\pi/\sqrt k$ if $k>0$.
We use $q$ for just **one** target, the $y_4$ copy labelled $(+,+,-)$.

Why this one? Its four signs are $+,+,-,-$. On the square these
separate the diagonals, which no affine function can do. For all
other $y_4$ copies choose the first two values from $1,-4$ and
the third from $3,-1$, according to sign. The fourth, the first
plus the second minus the third, is then strictly negative.
Multiply these column functions by a large number so they dominate
the row contributions. For the earlier columns use the same
splitting of zeros as above. With these displacements multiplied
by a small positive parameter, the first-order signs are strict
and copies on the same side are spacelike. This places the
[other 34 events in flat space](../PhysicalMemory/RoundTest/Nearby.lean)
arbitrarily close to the unperturbed configuration.

Among the initial unit directions of shortest routes to $q$ take
one $u$ and [a nearest other one](../PhysicalMemory/RoundTest/Fan.lean)
$v$. Indeed, sufficiently close directions give routes that stay
close up to $L$. The constant-curvature cosine law then propagates
along the pair. At the common endpoint the generalized sine of $L$
is nonzero, forcing the two directions to agree. Thus $u$ is isolated
and the other directions form a nonempty compact set.

[Place the square](../PhysicalMemory/RoundTest/Chord.lean) on the
unit sphere of directions at $p$, with $u,v$ at $x_1,x_2$. Its
center is $m=(u+v)/2$ and its radius is $a=|u-v|/2$. For the second
diagonal take a diameter perpendicular to both $m$ and $u-v$.
Its endpoints $w$ are closer to $u$ than $v$ is, so neither starts
a shortest route to $q$. For some $c>0$ and all small $t>0$,
$$
 d(\exp_p(tw),q)> L-t+2ct.
$$
To see the [uniform gap](../PhysicalMemory/RoundTest/Deficit.lean),
let the shortest route from $\exp_p(tw)$ to $q$ cross a fixed
small sphere of radius $h$ about $p$. Near $\exp_p(hw)$ the
remaining distance exceeds $L-h$ by a fixed amount. Away from
there the angle at $p$ is bounded below, so the cosine law gives
a first leg longer than $h-t$ by at least a fixed multiple of $t$.
In directions $u,v$ the distance to $q$ is exactly $L-t$.

Scale the flat construction by $a$ about its center and translate
the center to $m$. Each unperturbed local target $(s,z)$ now has
$|z|\le |m|+a|z_j|<1+s$. Reduce $c$ and choose the perturbation
so that all local targets still satisfy $|z|<1-c+s$ and each source
has absolute time plus distance from its corner less than $c$.

Finally send $(s,z)$ to $(ts,\exp_p(tz))$ and put the distant target
at $(L-t+ct,q)$. All strict local signs persist since
[distances divided by $t$](../PhysicalMemory/RoundTest/Zoom.lean)
tend to the flat distances. The source errors cost less than $ct$
for small $t$, giving the required diagonal signs. The bound on
$|z|$ and the triangle inequality keep every local target spacelike
to the distant one. This [finishes the placement](../PhysicalMemory/RoundTest/Routes.lean).

## One fixed question about read values

With freely moving threads and registers, [one program of 979
operations](../PhysicalMemory/RoundTest/Program.lean) has a specified
read outcome that is impossible exactly on the round sphere. If every
register follows its writer, **732 operations** suffice. All signals
arrive in both models. We observe just the read values.

Here is the count. We can force the whole labelled order by asking
for 119 arrivals and 247 misses between chains.

* All 133 comparisons go from a source to a target. Put each source
  on a chain with a distinct target it reaches. For $x_1,x_2,x_3$,
  append a plus to the label, pad to length three with minuses and
  take that $y_4$. For $x_4$ let $j$ be the position of its last plus
  and use the prefix of length $j$ as the label of $y_j$. These
  [14 pairs](../PhysicalMemory/RoundTest/Pattern.lean) leave 119 to test.
* For each ordered incomparable pair $(u,v)$, ask whether we can add
  $u<v$ **alone** and still have a strict order. This holds precisely
  when every predecessor of $u$ precedes $v$ and every successor of
  $v$ follows $u$. Require a miss from $u$ to $v$ for each such
  **critical pair**. There are 161 from sources to targets, 24 between
  sources and 62 between targets.
* This suffices for every finite order once the positive pairs hold.
  In any proper extension, choose a new comparison with a minimal
  left endpoint in the old order. For that endpoint choose a maximal
  right endpoint. Transitivity and the two choices make this pair
  critical, contradicting its miss.

The ordinary [translation](../PhysicalMemory/PatternProgram.lean)
uses a fresh register for each arrival. The sender writes 1 and the
receiver must read 1. For each miss a helper writes 1 to a fresh
register. The sender must read 1 and the receiver 0. This gives
$2\cdot119+3\cdot247=979$ operations. With [registers at their
writers](../PhysicalMemory/AtWriter.lean) the sender writes the 1
itself for each miss, saving 247 operations. In both translations the
fixed order of operations within a thread matters.

**Scope of optimality.** These counts are sharp for the two translations
among patterns that force this exact labelled order on the same events
by chain order, arrivals and misses alone. Each comparison can be
deleted by itself, so each must be tested or supplied by a chain.
Chains can supply at most 14 because each contains at most one source
and one target. Each critical pair needs its own miss, since adding
that comparison leaves every other pair unchanged. Lean checks
[the general argument](../PhysicalMemory/OrderConstraints.lean)
and the application to these programs. Shorter tests could use
geometry, a different order or a different translation. The minimum
among all programs is open.

## How small could the test be?

Require a nonvacuous negative answer. The order must be absent from
**some** smooth closed three-space, and present on every one of
nonconstant sectional curvature. The least size lies between **11 and
[34](ROUND-DIMENSIONS.md)**, inclusive. For the lower bound we use the computer-assisted
[Theorem 4 of Bayon, Lygeros and Sereni](https://lygeros.org/wp-content/uploads/2019/12/060209-3-1.pdf).
Every order through ten elements is an inclusion order of disks.
For internal tangencies increase the radii by sufficiently small
amounts increasing along a linear extension. This preserves all strict
noncontainments and makes all containments strict. Reading radius as
time gives a strict Minkowski placement, hence one in every smooth
three-space by shrinking it in a chart. We have not rerun that enumeration.

## Checks

[Lean](../papers/LEAN.md) checks the full 35-event equivalence
(`Notes.round_iff`), including the direct constructions above. It
also checks exclusion in Euclidean three-space and occurrence in
every neighborhood of a point with unequal sectional curvatures.
Together with [Schur's theorem](../PhysicalMemory/Geometry/Schur.lean)
this gives constant curvature from absence in any smooth connected
Riemannian space of dimension at least three. The 43-event variant
and the lower bound remain outside this certification. The result
has not been refereed.

Run `./check.sh round`. It builds the order with 133 comparable pairs,
checks the matching, and adds each possible new comparison in turn
to verify the critical pairs and both program sizes.
It computes the weighted sum exactly for both choices of $z$.
On $S^2\times S^1$ it checks the leading coefficient numerically as
the square shrinks, and tests both directions of every pair after
spreading. It also checks the
[torus comparison](RESOLUTION.md#one-complete-order-for-a-threshold)
at $p/q=1/2$ on two flat tori. Here all 10,585 pairs of the complete
146-event example are checked exactly by clearing denominators.
The torus examples do not check the limiting choice of a completion
for an entire parameter interval.
