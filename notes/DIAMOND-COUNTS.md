# How many diamond counts must be compared?

Four stationary laboratories form a known tetrahedron in Minkowski
space. Allow a smooth conformal change in a compact region away from
the labs. Count random events in a causal diamond, the region reachable
from a start event and able to reach an end event. Compare counts on **the same realization** of the
random events. Suppose we know the exact count statistics for every
choice of endpoint times.

* With both endpoints of each diamond at one lab, even all pairwise
  covariances can miss curvature. Third joint cumulants suffice.
* Allow the endpoints to be at different labs. **Covariances suffice.**
  It is enough to pair a diamond at one lab with a diamond running
  between two other labs, using all four choices of three labs.
  Individual volumes still fail. Even if each diamond must have
  distinct endpoints in space, one can pair a trip from lab 1 to
  lab 2 with a trip from lab 3 to lab 1. The intersection uses the
  same four endpoint functions as a diamond at lab 1 paired with
  a trip from lab 3 to lab 2.

The first result and the reflection argument below come from the
causal-diamond observers note in the sibling project
`fresh` (`observation/causal-diamond-observers/NOTES.md`, revision
`73fbb22`). Its question about mixed endpoints leads to the following
tradeoff. The obstruction when $2k<d+1$ also works for moving inertial labs.

## The detector

Work in $d\ge2$ spatial dimensions with Minkowski metric $\eta$ and
smooth positive density $\rho$. The metric
$g=\rho^{2/(d+1)}\eta$ has volume element $\rho\,dt\,dx$ and the same
causal order. Compare densities whose difference has compact support.
Use fixed coordinate times, or unchanged clocks where the densities
agree near the labs. Signals travel at unit speed. The new observation
is the count from a Poisson process with this volume intensity.
Read values alone give no such measurement.

For the counts in $D_1,\ldots,D_j$ the log moment generating function is
$$
 \int\left(\exp\left(\sum_i s_i 1_{D_i}\right)-1\right)\rho\,dt\,dx .
$$
This follows by partitioning the union by membership and using independent
Poisson counts on the parts. The derivative once in each variable at zero
is the volume of the intersection. Thus order one measures volume and
order two measures intersection volume by covariance. Independent samples
for different diamonds would erase the latter information.

**Theorem.** Fix $d+1$ affinely independent stationary sites. Allow all
joint cumulants through order $k\ge1$, with at most $b\ge0$ diamonds in
each tuple having distinct start and end sites. These data determine the
density exactly if and only if
$$
                   2k\ge d+1 \qquad\text{and}\qquad k+b\ge d .
$$
Thus the least order is $\max(\lceil(d+1)/2\rceil,d-b)$.
Below it a smooth perturbation can be hidden inside any open spacetime ball disjoint
from the lab worldlines. This is an identifiability result with exact statistics.
It gives no finite sample guarantee.

## Recovering the density

Write $r_i=|x-c_i|$ for the distance to site $i$. A diamond starting
at site $i$ at time $a$ and ending at site $j$ at time $z$ tests
$$
                      t-r_i\ge a,\qquad t+r_j\le z .
$$
A tuple thus measures all orthants of the joint list of its endpoint
functions, with the first coordinate of each pair negated if needed.
Unreachable endpoint pairs simply give empty regions. Orthants determine
the pushforward of the compact signed difference of the two volume
measures, by taking differences to get boxes. In particular the data
let us apply any function to the joint list and compare its distribution.

Choose any $d$ sites. If $k\ge d$, use $d$ single-site diamonds.
Otherwise put $m=d-k$. Use $m$ mixed diamonds on disjoint pairs and
$k-m$ single-site diamonds on the remaining sites. This is allowed
since $m\le b$ and $k-m=2k-d\ge1$. Even one single-site diamond gives
$t$ by averaging the two endpoint functions. Each other endpoint then
gives its distance. In three spatial dimensions the list is simply
$$
                (t-r_1,t+r_1,t-r_2,t+r_3).
$$

Knowing $t$ and the $d$ distances gives the event up to reflection
in the affine hyperplane of these sites. Subtract squared distances
to find the tangential projection, then use the first distance to
find the absolute normal displacement. On either closed half-space
this inversion is continuous on its image. Thus zero pushforward
means the density difference is odd under this reflection. Indeed
on the open half-space we see the sum of the two reflected densities,
and continuity handles the plane.

Use all $d+1$ choices of the omitted site. A nonzero time slice of
the difference would have nonempty compact support invariant under
all the face reflections. Its smallest enclosing ball has a unique
center, since two different centers would give a smaller radius at
their midpoint by the parallelogram law. The center would lie on
every face hyperplane, impossible for a simplex.

## Why fewer counts fail

A finite collection of smooth maps $F_i$ from an open ball in
$\mathbb R^n$ to spaces of dimensions $m_i<n$ always misses a common
nonzero smooth signed density of compact support in that ball. Here
"misses" means that the entire pushforward by each map is zero.

To see this, consider a differential operator
$L=\sum_{|\alpha|\le N}a_\alpha(x)\partial^\alpha$.
At each point the chain rule expresses $L(h\circ F_i)$ as a linear
combination of the derivatives of $h$ at $F_i(x)$ of orders up to $N$.
Setting every coefficient to zero for every map costs at most
$$
                \sum_i {N+m_i\choose m_i} < {N+n\choose n}
$$
linear equations in the coefficients of $L$ for sufficiently large $N$.
The right side counts the unknowns. On a smaller ball around a point
of maximum matrix rank, a nonzero maximal minor stays invertible
(or the matrix vanishes everywhere). Solve for the pivot variables,
setting one free variable to one and the others to zero. This gives
smooth coefficients of a nonzero operator annihilating every pullback.

Choose a smooth compactly supported $\phi$ there with $f=L^*\phi\ne0$,
where $L^*$ is the formal adjoint. For instance take a smooth test
function $u$ with $Lu$ nonzero at a point by prescribing its derivatives,
then take $\phi$ a nonnegative bump times $Lu$ near that point.
Now $\int fu=\int\phi Lu>0$, whereas $\int f(h\circ F_i)=0$ for every
smooth $h$. Smooth tests determine compactly supported signed measures,
proving the assertion.

Apply this with $n=d+1$, using one map per list of endpoint sites.
There are finitely many lists, regardless of the times. When $2k<d+1$
the list of endpoint functions itself has too few coordinates. When
$k+b<d$ use instead the time and one distance per distinct site,
at most $1+k+b<d+1$ coordinates. The functions are smooth away from
the labs. Every allowed intersection therefore misses the same $f$.
This also preserves all joint count laws on allowed tuples by
inclusion-exclusion on their subtuples.

The density $1+\epsilon f$ is positive for sufficiently small nonzero
$\epsilon$. The resulting metric is curved. In fact for
$u=(1+\epsilon f)^{-1/(d+1)}$ the conformal Ricci formula on a straight
null line with tangent $v$ gives
$\operatorname{Ric}_g(v,v)=(d-1)u''/u$ in Minkowski affine parameter.
A line through a changed point has $u=1$ at both ends and cannot
have zero second derivative throughout. No curvature sign or field
equation is imposed.

The $2k<d+1$ obstruction also holds for any finite set of complete
inertial laboratory lines, even with different velocities. In the rest
frame of each line the two endpoint functions are again time minus
and plus distance, smooth off the line. Each mixed diamond still uses
only two scalar functions. This includes individual volumes for
skew lines in $3+1$ dimensions. The upper bound assumed stationary sites.

## Checks

Run `./check.sh diamond_counts`. The [finite check](../checks/diamond_counts_check.py)
enumerates the endpoint arrangements in small dimensions and checks
the reconstruction up to reflection on a tetrahedron. The smooth
perturbation and the general theorem are written arguments. Claude
Opus 5.6 reviewed the proof and flagged the distinction between
stationary and moving labs. Independent review is pending.
