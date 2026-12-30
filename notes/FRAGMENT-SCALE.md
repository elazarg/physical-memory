# How many fragments determine the speeds?

Consider free flight from one event in a **given** number $d\ge2$ of
spatial dimensions. The velocities are distinct. As in
[FRAGMENTS](FRAGMENTS.md#setting), positions of the threads and registers
among the fragments and operation times are free. Signals always arrive.
For each program we know the **set** of possible read values. We have
no clocks, final values or landing orders. A common change of inertial
frame remains free.

**The least number giving uniqueness almost everywhere is $d+3$.**

* With $d+3$ or more, almost every configuration determines all
  pairwise relative speeds up to a permutation of the fragments.
  In three dimensions this takes six fragments.
* With $d+2$, a nonempty **open set** of configurations admits a
  second table of speeds. The difference need not be small. One can
  prescribe any ratio greater than one between the two tables of
  rapidities, or keep the ratio in any given open interval above one
  under small perturbations.
* In two dimensions **every** five velocities off a common line
  determine the speeds. All five need only fail to lie on a single
  geodesic in velocity space. In all dimensions $d+3$ velocities off
  a common line rule out a factor of exactly two.

Here “almost every” excludes a set of zero volume in the space of
velocity tuples. The statements also apply to bodies watched through
the common event, by [FRAGMENTS, Proposition 5](FRAGMENTS.md#statements).
These are written proofs. No claim of priority is intended.

## The last point removes the ambiguity

Rapidity $\rho$ is distance in the hyperbolic space $\mathbb H^d$ of
curvature $-1$. The relative speed is $\tanh\rho$ in units of the signal
speed. We know [all distances up to one common factor](FRAGMENTS.md#statements).
This also asks which negative curvatures can realize a given distance
matrix in a fixed dimension. For a statistical application assuming
uniqueness of the curvature see [Lubold, Chandrasekhar and McCormick,
Proposition 3.2](https://stanford.edu/~arungc/LCM.pdf).

We will use the following triangle fact. If all three lengths of a
nondegenerate hyperbolic triangle are multiplied by $\lambda>1$,
each angle strictly decreases. In polar coordinates the metric is
$dr^2+\sinh^2 r\,d\theta^2$ on the plane. Radial contraction by
$1/\lambda$ decreases the length of the opposite geodesic by a
factor strictly greater than $\lambda$ since
$\sinh(r/\lambda)<\sinh(r)/\lambda$. Thus keeping the angle in
the larger triangle would make the opposite side too long. The
hyperbolic cosine law gives strict increase of the opposite side
with angle. A factor below one reverses the conclusion.

Choose $d+1$ points $p_0,\ldots,p_d$ spanning the hyperboloid model.
They form a basis in the ambient Lorentz space with one positive sign,
and the unit directions at $p_0$ towards the others are independent.
Fix **any** $\lambda>0$ other than one. Suppose $q_0,\ldots,q_d$ in
$\mathbb H^d$ realize their scaled distances. Put
$$
 z_i(x)=\cosh(\lambda\,\rho(p_i,x)),\qquad
 G_{ij}=\langle q_i,q_j\rangle=\cosh(\lambda\,\rho(p_i,p_j)).
$$
Each $z_i$ is analytic, including at its center by its even series.
For almost every $x$ there is **no** point $y$ with
$\langle q_i,y\rangle=z_i(x)$ for all $i$. Here is the proof.

1. If $G$ is singular, a nontrivial linear dependence of the $q_i$
   requires the same dependence among the $z_i(x)$. It cannot be an
   identity. At $p_0$ the differentials of $z_i$ for $i>0$ are
   independent, while $dz_0=0$ and $z_0(p_0)=1$.
2. Otherwise the equations give a unique ambient vector $y=F(x)$,
   analytic in $x$. The remaining equation is
   $z(x)^t G^{-1}z(x)=1$. If it held identically, $F(p_0)=q_0$
   and near $p_0$ all distances to the chosen vertices would scale
   by $\lambda$. Distance to $p_0$ gives
   $\|dF_{p_0}v\|=\lambda\|v\|$ by taking the initial rate along
   each geodesic. Differentiating distance to $p_i$ for $i>0$ shows
   that the isometry $dF_{p_0}/\lambda$ sends each unit direction
   towards $p_i$ to the one towards $q_i$. In particular it preserves
   the angle between the first two such directions, contradicting
   the triangle fact.

In either case the possible $x$ lie in the zero set of a nontrivial
analytic function and so have [measure zero](https://arxiv.org/abs/1512.07276).
The test depends only on the scaled distance matrix. In particular
there is no union over an uncountable set of placements.

Now take almost any first $d+2$ velocities. The first $d+1$ span and
there are only finitely many possible scale factors by
[FRAGMENTS, Theorem 3](FRAGMENTS.md#statements). Apply the preceding
argument to each false factor. Almost any next velocity removes them
all. Fubini applies since existence of a false factor is measurable.
Restrict it first to a compact interval in $(0,\infty)$ avoiding one.
The allowed signature conditions are closed here by the diagonal of
ones, and projection off a compact interval preserves closedness.
Take a countable union. This proves almost-everywhere uniqueness.

## Why one fewer can fail in every dimension

Take a regular simplex of $d$ points in a hyperplane at radius $h$
from its center. Through the center draw a perpendicular axis. Add
two points on the axis at signed coordinates $p>q$. They can lie
on either side of the hyperplane. Write
$$
 k=2(d-1)/d,\qquad a=2\operatorname{arsinh}(\sinh h/\sqrt{k}),
 \qquad b(x)=\operatorname{arcosh}(\cosh h\cosh x).
$$
The simplex edges have length $a$ because their directions have
mutual inner product $-1/(d-1)$. Each vertex is at distance $b(x)$
from the axial point $x$.

Fix $\lambda>1$. If all distances scale by $\lambda$, the new simplex
has radius $h_\lambda$ and the new **unsigned** axial coordinates are
$f_\lambda(x)$, where
$$
 \sinh h_\lambda=\sqrt{k}\sinh(\lambda a/2),\qquad
 \cosh f_\lambda(x)=\frac{\cosh(\lambda b(x))}{\cosh h_\lambda}.
$$
Indeed $h_\lambda\le\lambda h$, since $\sinh(\lambda t)/\sinh t$
is increasing for $t>0$ and $a/2\le h$. The bound is strict for
$d>2$. All the formulas are therefore real. Choose $h$ large enough
that $\cosh h_\lambda>(\cosh h)^\lambda$. The ratio tends to
$(2/\sqrt{k})^{\lambda-1}>1$ as $h$ increases. Consequently
$$
 f_\lambda(p)-\lambda p\ \longrightarrow\
       \lambda\log\cosh h-\log\cosh h_\lambda<0
 \quad\text{as }p\to+\infty .
$$
Fix such a large $p$. Put the two new axial points on opposite sides.
Their last distance is correct precisely when
$$
 D(\lambda,q)=f_\lambda(p)+f_\lambda(q)-\lambda(p-q)=0.
$$
At $q=-p$ the difference is negative and at $q=p$ it is positive.
For $d=2$ start at $q=0$ instead, where it is still negative. There
is a root between the endpoints. This proves the assertion for each
prescribed ratio. The two velocity sets span their respective spaces.

**Why the ambiguity persists.** Work in any open interval of ratios
above one. Keep $h,p$ fixed as chosen for an interior ratio
$\lambda_0$. Choose $q_0$ at a sign-changing zero of
$D(\lambda_0,\cdot)$. These zeros are isolated by analyticity in the
interior. The function $D(\cdot,q_0)$ is analytic on $(1,\infty)$
and cannot vanish identically. Indeed as $s\to\infty$,
$$
 f_s(x)=s(b(x)-a/2)+\log(2/\sqrt{k})+o(1)
 \quad (x=p,q_0).
$$
Here $b(x)>a/2$ for both points. The two positive constant terms
preclude an identity even if the linear terms cancel.

Choose a nearby ratio $\lambda_1$ at which $D(\lambda_1,q_0)\ne0$.
Move $q$ slightly to the side making $D(\lambda_0,q)$ have the
opposite sign. Both signs are now strict.

For a perturbed source, use the $d$ simplex vertices and the point
$p$ as anchors. At each intermediate ratio their scaled Gram matrix
still has one positive and $d$ negative eigenvalues, by compactness
and spanning in the symmetric example. The remaining point $q$ is
determined up to reflection by its distances to the $d$ simplex
vertices. In the Lorentz model project it onto their span using the
inverse Gram matrix. The required perpendicular length is the square
root of the squared Lorentz norm of the projection minus one. In the
example it is $\sinh f_s(q)>0$ throughout the small closed interval.
The same holds under small perturbations. Choose the side opposite
$p$. The error in the last distance varies continuously and still
has opposite signs at the endpoints. Some intermediate ratio works.

With at most $d+1$ points, generic configurations already allow an
interval of factors around one by [FRAGMENTS](FRAGMENTS.md#statements).
This proves sharpness.

## Five in the plane

A triangle with all lengths scaled by $\lambda>1$ has its distances
from a vertex to interior points of the opposite edge **strictly less**
than the same multiples. Here is a direct argument. Let $X$ divide
$AC$ at a fixed fraction and split $ABC$ into $ABX$ and $CBX$.
If $BX$ were scaled too, the two angles at $X$ would sum to less
than $\pi$, by the triangle fact. More explicitly, the cosine law
for distances $u=AX,v=CX,w=BX$ gives
$$
 \cosh w =
 \frac{\sinh v\,\cosh AB+\sinh u\,\cosh CB}{\sinh(u+v)} .
$$
For a trial $w$ with the two angles adding to less than $\pi$,
the sum of their cosines is positive. Clearing denominators gives
$\cosh w$ strictly **greater** than the right hand side. Apply this
to the trial $\lambda w$ with the other lengths already scaled.

It follows that a convex quadrilateral cannot have all six lengths
scaled up, even if the new velocities live in a higher dimension.
Take the crossing $X$ of diagonals $AC$ and $BD$. At the same
fraction of the new $AC$, both distances to $B,D$ would be
strictly less than their multiples. This contradicts the triangle
inequality for the new $BD$. Three collinear points and one off
their line are impossible too, using the same triangle calculation
on the middle point.

In the Klein model geodesics are straight chords. Among five points
in a plane with no three collinear there is a convex quadrilateral
by [Esther Klein's observation](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/erdos-szekeres.pdf#page=2).
Thus five noncollinear points in $\mathbb H^2$ cannot scale up
together. If both representations are planar, exchange them to
exclude scaling down too. Collinearity is decided by equality in
triangle inequalities. The conclusion still holds with any number
of additional velocities.

## A factor of two

For arbitrary $d\ge2$, **no** $d+3$ distinct velocities in
$\mathbb H^d$ off a common line can have every distance doubled,
even into a higher dimension. This is a special case in which one
can dispense with the exceptional set. Work by induction, with the
plane already proved. Three collinear points are excluded by the
preceding argument.

Place one point at $(1,0)$ in the hyperboloid model. Write the other
$d+2$ as $(t_i,v_i)$ with $t_i^2=1+|v_i|^2$. Double all distances
and again center at the first point. The new spatial vectors would
have Gram matrix
$$
 B_{ij}=4t_it_j(v_i\cdot v_j)+2|v_i|^2|v_j|^2-2(v_i\cdot v_j)^2
$$
by $\cosh(2x)=2\cosh^2 x-1$. Choose a nonzero $c$ annihilating
the $d+1$ rows $(t_i v_i,|v_i|^2)$ in the sense that
$\sum c_i t_i v_i=0$ and $\sum c_i |v_i|^2=0$. Then
$$
   0\le c^t Bc=-2\left\|\sum c_i v_i v_i^t\right\|_F^2 .
$$
The positive and negative terms therefore give the same sum
of positive rank-one matrices. In particular the two sets of
vectors span the same $k$-plane, since each sum has that set's
span as its range. There are at least $2k$ nonzero coefficients.
Thus $k\le(d+2)/2<d$.

If $k=1$ there are three collinear points including the center.
If $k\ge2$ there are at least $2k+1\ge k+3$ points in a copy
of $\mathbb H^k$ including the center. They span it. The induction
hypothesis excludes their doubling. $\square$

## What is left

Does affine general position in the Klein model suffice at $d+3$
for every factor and every $d$? The argument about zero volume
allows exceptional configurations. For $d+2$ in dimensions at least
three it also remains to bound the number of distinct allowed
factors sharply.

Run `./check.sh fragment fragment_scale`. The
[extra check](../checks/fragment_scale_check.py) constructs ambiguous
pairs and checks their Gram matrices, the opposite signs used for
persistence, the comparison on a split triangle and the matrix
identity for doubling. These numerical examples are separate from
the general proofs.
