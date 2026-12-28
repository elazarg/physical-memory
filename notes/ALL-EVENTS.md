# Recovering space by changing the order isomorphism

An alternative proof of [CLOSED, Theorem 6](CLOSED.md#with-all-events-the-shape-is-determined)
and of Theorem 5.2 of the geometry paper. The theorem is
proved in Lean along these lines, as `thm_allevents` in
[PaperGeometry.lean](../PaperGeometry.lean). `./check.sh allevents` tests equations (1) and (2), the
bracket of §4 and the least mean on the round sphere $S^2$.

**Theorem.** Let $X,Y$ be connected closed smooth Riemannian manifolds of
the same dimension $d\ge2$. Order the events of each product by
$(t,x)\prec(u,y)$ if $d(x,y)<u-t$. If the two orders are isomorphic, there
are a bijection $f:X\to Y$ and a constant $c>0$ such that
$d_Y(f(x),f(y))=c\,d_X(x,y)$.

On a round sphere the given isomorphism need not preserve rest lines.
Vary the isomorphism and minimize the mean rate at which the other world's
time translations advance our clocks. At the minimum a sum of squares
vanishes. This argument treats the sphere and every other closed space
together. It does not classify the original isomorphism or prove the
subsequent remark in the paper about automorphisms.

## 1. The local facts about distance

Here is how to get the extra local calculus from the shortest paths in
[LocalMetric.lean](../PhysicalMemory/Geometry/LocalMetric.lean) and
[Riemannian.lean](../PhysicalMemory/Geometry/Riemannian.lean).
Work in a chart with metric $h$. Parametrize short minimizing segments on
$[0,1]$ with constant speed. The integral equation
`LocalMetric.equation` gives, for $p=\dot z$,
$$
  2(h_z(p,\cdot))'=Dh_z[\cdot](p,p).
$$
Now take the times $[-1,1]$, and give the position $m$ and the velocity $w$
at time $0$. Write $If(s)=\int_0^sf$. The equation for a continuous velocity
$p$ on $[-1,1]$ is
$$
  2h_z(p,\cdot)-2h_m(w,\cdot)=I\big(Dh_z[\cdot](p,p)\big),\qquad z=m+Ip.
$$
The difference of the two sides is a $C^1$ map between spaces of continuous maps
with the sup norm, since a $C^1$ function acts on continuous maps by a $C^1$
map (use the uniform first order remainder on a compact set). Its derivative
at $(m,w,p)=(o,0,0)$ is $(\mu,\omega,\varphi)\mapsto2h_o(\varphi-\omega,\cdot)$,
because the right side is quadratic in $p$. The implicit function theorem gives
a unique small solution $p(m,w)$ of class $C^1$, with derivative
$(\mu,\omega)\mapsto\omega$ at rest. The map from $(m,w)$ to the two ends
$z(-1),z(1)$ has the derivative $(\mu-\omega,\mu+\omega)$ there, so it has a
$C^1$ inverse close to $(o,o)$.

A shortest segment between nearby ends stays in the chart and has small
coordinate speed by the metric lower bound, so its middle data are the
solution with these ends. So every small solution is a shortest segment, and
a constant one on the diagonal. In particular the positions and velocities
are $C^1$ in the ends, and there are shortest segments through every point in
every direction, with the point in the middle. Positions are also jointly
$C^1$ in the fraction and the ends, by integration. The available lengths can
be chosen uniformly on a compact space by a finite cover.

Finally $d^2=4h_m(w,w)$ is $C^1$ in the ends. Moving a shortest segment by
$\varepsilon\psi v$ with a linear function $\psi$ of time bounds $d^2$ from above
up to $O(\varepsilon^2)$, and the two sides are equal at $\varepsilon=0$. So they
have the same derivative. With the equation this gives, for the velocities
$p$ on $[-1,1]$,
$$
  D(d^2)(\xi,\eta)=4h_y(p(1),\eta)-4h_x(p(-1),\xi).
$$
This is $C^1$ in the ends. Hence $d$ is $C^2$ for distinct nearby ends,
with endpoint derivatives given by the final and negative initial unit
velocities. This is all the distance regularity used below.

## 2. Reading coordinates from light rays

An order isomorphism $\Phi$ is a homeomorphism. Open chronological diamonds
form a basis, as seen by taking their ends just above and below the center
on a rest line. Taking closures of strict futures recovers the weak
inequality, hence also equality, called a null pair for distinct events.
Between close null ends the closed order interval is precisely the graph
of the unique unit speed shortest segment over time. This follows from
equality in the triangle inequality. Thus $\Phi$ takes short light rays to
light rays, up to increasing reparametrization.

At any event $P$ the map on incoming ray directions is a homeomorphism
of unit spheres. Indeed take one small common length in the source, small
enough that the images lie in a short segment neighborhood. Read the
direction from the image ends using §1. This is continuous and independent
of shortening. The inverse map gives the inverse on directions.

Write $n=d+1$. Pick $n+1$ incoming rays so any $n$ of their end covectors
$$
  dt-h(v,\cdot)
$$
are independent, both here and at $\Phi P$. Here $v$ is the final spatial
unit velocity. Choose successively, avoiding finitely many proper affine
subspaces in each sphere of directions. Their intersections with the sphere
are closed with empty interior since $d\ge2$, and the direction map is a
homeomorphism.

On each ray choose an event $Q$ just before $P$. Through $Q$ take a second
short light ray $L$, transverse to the first, with $Q$ interior. Use its
time $s$ as parameter, writing $L(s)=(s,z(s))$. At an event $(t,x)$ near
$P$ define $u$ as the solution near $Q$ of
$$
  t-u=d(x,z(u)).
$$
Its derivative in the unknown, for left minus right, is $-1+h(w,\dot z)$
at $Q$, where $w$ is the initial velocity toward $P$. This is nonzero.
The same holds in the target, since distinct ray germs stay distinct.
Thus $u$ is $C^2$ with differential proportional to the chosen covector.
Use the first $n$ functions as coordinates $r_i=u_i$ and write the last
as $H(r)$. In the target do the same with the image rays, parametrized by
target time, and call the last function $G$. All first partials of $H,G$
are nonzero after shrinking.

In these coordinates the isomorphism has components $\phi_i(r_i)$ and
$$
  G(\phi_1(r_1),\ldots,\phi_n(r_n))=\psi(H(r)).
$$
The $\phi_i$ and $\psi$ are increasing homeomorphisms of intervals, the
changes of time on the $n+1$ transverse rays. This equation makes the
components $C^2$. To see it, fix $i$ and choose $j\ne i$. Choose a value
$c$ arbitrarily close to $H(r^0)$ where $\psi$ is differentiable, using
one-variable monotone differentiability. Keep all coordinates except
$i,j$ at their central values. Solve $H(r)=c$ for $r_j$ as a $C^2$
function of $r_i$ near $r_i^0$. **At each such point hold $r_j$ fixed**
and invert $G$ in slot $i$ to obtain
$$
  \phi_i'(r_i)=\psi'(c)\,\frac{H_i(r)}{G_i(\phi(r))}.
$$
Evaluated along the chosen level this is continuous. Once all components
are $C^1$ on a smaller box, repeat the argument inside that box. The
right side is now $C^1$. Applying the argument to the inverse proves that
$\Phi$ is a $C^2$ diffeomorphism.

Its derivative takes future null directions to future null directions.
Consequently
$$
  \Phi^*(-dt_Y^2+h_Y)=\Omega^2(-dt^2+h)
$$
for a positive factor. Indeed the pulled back form vanishes on $(1,\pm v)$
for every unit $v$. Subtract to remove the mixed terms, then polarize.
The time axis maps inside the future cone by chronology and invertibility.

## 3. A finite-dimensional space with a time invariant norm

For each order isomorphism $\Phi$ from the first product to the second put
$$
  K_\Phi=(D\Phi)^{-1}\partial_{t_Y},\qquad
  \mathcal O=\{K_\Phi:\Phi\text{ an order isomorphism}\},\qquad
  V=\operatorname{span}_{\mathbb R}\mathcal O.
$$
These are $C^1$ fields on the first product. Every $K\in V$ is the
velocity at $s=0$ of a $C^2$ family $F_s$ of order automorphisms with
$F_0=\mathrm{id}$. For a generator use $\Phi^{-1}T_s\Phi$ with $T_s$ time
translation. Compose families and rescale their parameters for linear
combinations.

Write $K=(a,b)$ in time and space. On a short unit speed arc $\gamma$
starting at $(x,v)$ put $y=\gamma(r)$ and $v_r=\dot\gamma(r)$. Differentiating
the null relation under $F_s$ by the endpoint formula gives
$$
  a(t+r,y)-h(b(t+r,y),v_r)=a(t,x)-h(b(t,x),v).
  \tag{1}
$$
Sending light from $y$ to $x$ instead gives
$$
  a(t-r,y)+h(b(t-r,y),v_r)=a(t,x)+h(b(t,x),v).
$$
Adding these two identities and differentiating in $r$ at zero gives
$$
  d_xa(v)=h(b_t,v).
  \tag{2}
$$
Taking the supremum of the absolute value in (1) over the unit directions
at all points gives
$$
  \|K\|=\max_{x\in X}(|a(t,x)|+|b(t,x)|),
$$
independent of $t$. Every final direction is reached by starting a short
arc backwards. Use the uniform short length of §1 and iterate. In particular
this is a norm, and translating the argument in time acts isometrically.

**Why $V$ is finite dimensional.** Use the same coordinates as in §2
on the first product alone. Require $K$ to vanish at the two ends of
each transverse ray and require its value and first derivative to vanish
at the chart center. These are finitely many linear conditions.

The endpoint conditions force $K$ to be tangent to each transverse ray
throughout its interior. Indeed $F_s$ moves its ends with zero velocity.
The intervening segment at a fixed fraction then has zero velocity by
§1. Only the fraction of a given image point can vary to first order,
and that fraction is read from its time and the two endpoint times.
Write $K(L(u))=k(u)\dot L(u)$. Differentiating the null relation between
$L(u)$ and a nearby event $R$ under $F_s$ now gives $du_R(K)=k(u)$
by the same implicit equation as in §2.

Thus in a coordinate box centered at $r^0$ the components are $k_i(r_i)$
and the extra ray gives
$$
  \sum_i H_i(r) k_i(r_i)=k_*(H(r)).
$$
All the $k_i$ and their first derivatives vanish at the center coordinates.
On axis $i$, differentiate this identity separately in slots $i$ and
$j\ne i$ and eliminate $k_*'$. The result is
$$
  k_i'=\left(\frac{H_{ij}}{H_j}-\frac{H_{ii}}{H_i}\right)k_i.
$$
Zero initial value forces $k_i=0$ along the axis, hence its component
vanishes on the box. Finitely many boxes cover $\{0\}\times X$.
Their combined linear conditions force $\|K\|=0$, proving the claim.

## 4. Minimize the constant part of the time component

Time translations $S_sK(t,x)=K(t+s,x)$ preserve $\mathcal O$ and $V$.
Their derivative $D K=\partial_t K$ belongs to $V$. Indeed finitely many
point evaluations in local frames give linear coordinates on $V$, since
all such evaluations separate fields. In these coordinates differentiation
is ordinary finite-dimensional differentiation.

We have $V=\ker D\oplus DV$. If $DJ$ is time independent, boundedness
of $J$ forces $DJ=0$, and rank-nullity finishes the proof. By (2) the
time component of any field in $\ker D$ is a constant on connected $X$.
Let $m(K)$ be this constant for the projection of $K$ to $\ker D$.
Equivalently, at any fixed $x$,
$$
  a(t,x)=m(K)+\partial_t j(t,x)
$$
with $j$ the time component of some $J\in V$. In particular $m$ is the
long-time mean.

There are $s_l\to+\infty$ with $S_{s_l}\to I$. Take a converging
subsequence $S_{n_l}$ of $S_n$ in the finite-dimensional space of
operators, thinning it so $s_l=n_{l+1}-n_l\to\infty$. Isometry gives
$\|S_{s_l}-I\|=\|S_{n_{l+1}}-S_{n_l}\|$.
Consequently any monotone function of time formed by continuous evaluation
of translates of finitely many fields in $V$ is constant. Its values recur
at arbitrarily large positive shifts of each time.

On the closed cone $a\ge |b|$, $m(K)$ is strictly positive away from zero.
Indeed it is nonnegative by averaging. If it vanishes, $j$ above is
nondecreasing, hence constant at each $x$, forcing $a=b=0$. Compactness
of the unit sphere in $V$ gives $m(K)\ge c_0\|K\|$ on this cone for some
$c_0>0$. All the generators are future timelike. Thus every sublevel
of $m$ in $\overline{\mathcal O}$ is compact. Take a minimizer
$K=(a,b)$ there. We need no convergence of the isomorphisms themselves.

For every $H\in V$ take the family $F_s$ of §3 with velocity $H$.
Since $F_s^*K_\Phi=K_{\Phi\circ F_s}$, pullback preserves $\mathcal O$.
It therefore preserves $V$ and, by continuity in finite dimension,
$\overline{\mathcal O}$. Differentiate $m(F_s^*K)$ at zero, again
using finitely many evaluations. Differentiating
$(DF_s)^{-1}(K\circ F_s)$ at the identity gives
$$
  m([H,K])=0,\qquad [H,K]=dK(H)-dH(K).
$$
Take $H=DK$. With (2) the time component of the opposite bracket is
$$
\begin{aligned}
 [K,DK]^t
 &=a a_{tt}+h(b,b_{tt})-a_t^2-|b_t|^2\\
 &=\partial_t\big(a a_t+h(b,b_t)\big)-2(a_t^2+|b_t|^2).
\end{aligned}
$$
Here (2) applies also to $DK\in V$. Since the bracket has mean zero,
its time component is $\partial_t j$ for another $J\in V$. Thus
$a a_t+h(b,b_t)-j$ is nondecreasing at each $x$. Recurrence makes it
constant. Both squares vanish, so
$$
  K=(\alpha,B(x)),\qquad \alpha\ge0.
$$

## 5. Remove the spatial component and read off the distances

Take $K_{\Phi_l}=(a_l,b_l)\to K$ in the norm of §3. On the slice $t=0$
write $\Phi_l(0,x)=(\tau_l(x),f_l(x))$. Distinct simultaneous events
remain spacelike, so $\operatorname{osc}\tau_l\le\operatorname{diam}Y$.
Conformality paired with $K_{\Phi_l}$ gives
$$
  d\tau_l(v)=-\frac{h(b_l,v)}{a_l^2-|b_l|^2}.
$$
Also $d(|B|^2)(B)=0$. Indeed (1) says the projection of $B$ on a geodesic
velocity is constant along the arc. Start in the direction of $B$ at a
point where $B\ne0$. Then $|B|^2$ has a minimum there along that arc.

If $M=\max |B|^2>0$, fix $L$ with $LM/2>\operatorname{diam}Y$. At a
maximum of $\tau_l+L|B|^2$ we have $|B|^2>M/2$ and $d\tau_l(B)=0$.
This contradicts $h(b_l,B)>0$ there for large $l$. Hence $B=0$.

Put $\epsilon_l=\|K_{\Phi_l}-(\alpha,0)\|\to0$. For $x\ne y$ let
$$
  s=d_Y(f_l(x),f_l(y))+\tau_l(y)-\tau_l(x)>0.
$$
Then $\Phi_l^{-1}T_s\Phi_l(0,x)$ is future null from $(0,y)$. Its time
differs from $\alpha s$ by at most the integral of $|a_l-\alpha|$ along
the orbit, and its spatial distance from $x$ is at most the integral of
$|b_l|$. The triangle inequality gives $|d_X(x,y)-\alpha s|\le\epsilon_l s$.
Swap $x,y$ and average to cancel the clock offsets,
$$
  |d_X(x,y)-\alpha\,d_Y(f_l(x),f_l(y))|
  \le\epsilon_l\,d_Y(f_l(x),f_l(y)).
$$
Since $X$ has two distinct points and $Y$ is bounded, $\alpha>0$.
A pointwise convergent subnet exists by compactness of $Y^X$. Its limit
satisfies $d_Y(f(x),f(y))=d_X(x,y)/\alpha$. This continuous injection is
onto by [invariance of domain](../PhysicalMemory/Topology/Domain.lean)
and compactness. $\square$

## 6. Other spacetimes

§2 is local. It proves the theorem of Hawking, King, McCarthy and Malament for
order isomorphisms, and so covers the plane wave of [COLLAPSE](COLLAPSE.md) too.

**Proposition.** Let $M,N$ be strongly causal spacetimes of the same dimension
$n\ge3$. A bijection $\Phi:M\to N$ that preserves $\prec$ in both directions is a
smooth conformal isometry.

*Proof.* The sets $\{r:p\prec r\prec q\}$ form a basis of the topology, so $\Phi$ is a
homeomorphism. Every event has small neighborhoods, inside convex normal ones, such
that causal curves between two of their events stay in them. There $p\le q$ is the
closure of $\prec$, and two events with $p\le q$, $p\not\prec q$ are joined by one
null geodesic, which consists of the events between them. So $\Phi$ takes short light
rays to light rays, and the map on the directions at an event is a homeomorphism of
spheres of dimension $n-2\ge1$. Sections of such a sphere by a hyperplane have no
interior, so the $n+1$ rays of §2 exist.

Let $\sigma(p,q)=g(w,w)$ for the initial velocity $w$ of the geodesic from $p$ to $q$
on $[0,1]$, which is smooth across the null cone. The clock $u$ of a light ray
$L$ is the solution $s$ of $\sigma(p,L(s))=0$. If $k$ is the initial velocity of the
geodesic from $L(s)$ to $p$, the derivative in $s$ is $-2g(k,\dot L)$. It is not zero,
since null vectors that are not proportional are not orthogonal. The differential in
$p$ is $2g(k',\cdot)$, with the final velocity $k'$. So $u$ is smooth, with the
covector of the ray from $L(s)$ to $p$. Then §2 applies. The formula for $\phi_i'$ can be
repeated. If all isomorphisms are $C^k$, its right side is $C^k$, so they are
$C^{k+1}$. $\square$

The plane wave needs no normal neighborhoods. There the function
$S(P,P')=(u'-u)(v'-v)-m_{v,v'}[\zeta,\zeta']$ of the geometry paper, Section 7, takes
the place of $-\sigma$. It is smooth, also at $v=v'$, and vanishes at lightlike pairs.
[WaveMap.hkmm](../PhysicalMemory/Geometry/HKMM/Wave.lean) applies this observation
to smooth symmetric wave intervals. For the limit with only two derivatives in
the formalization of Section 8, [Magnified.conformal](../PhysicalMemory/Geometry/HKMM/Magnify.lean)
uses the separate $C^2$ regularity proof and the same metric comparison.

[HKMM.hkmm](../PhysicalMemory/Geometry/HKMM/Manifold.lean) proves the proposition
using the diamond basis and local signed intervals above.
[The upstream version](../upstream/README.md) derives these hypotheses for
smooth strongly causal Lorentzian manifolds. The Lean clocks use
curves cut out by $n-1$ auxiliary light cones. This lets the order determine the
curves without addressing the parametrization of null geodesics.
[hkmm_product](../PhysicalMemory/Geometry/HKMM/Product.lean) supplies the interval
from $d^2-\Delta t^2$ and also proves preservation of time orientation. The
smoothness argument works one finite order at a time, since the neighborhood
on which $d^2$ is $C^{k+1}$ may depend on $k$.

## Lean entry points

- §1 is proved. `Segments` in
  [Endpoints.lean](../PhysicalMemory/Geometry/Endpoints.lean) has the two
  coordinate systems for short segments, by the middle and by the ends.
  `Segments.hasFDerivAt_sq_dist` and `Segments.contDiffOn_sq_dist` in
  [Distance.lean](../PhysicalMemory/Geometry/Distance.lean) are the statements
  on $d^2$, and `exists_chart_segments` applies them to closed manifolds.
- §2 is `OrderMap.contMDiff` in [Family.lean](../PhysicalMemory/Geometry/Family.lean).
  `contDiffAt_separated` in [Separated.lean](../PhysicalMemory/Geometry/Separated.lean) is the
  argument on the functional equation, and `exists_general_position` in
  [Position.lean](../PhysicalMemory/Geometry/Position.lean) chooses the directions. The clocks are in
  [Clock.lean](../PhysicalMemory/Geometry/Clock.lean), the short rays in [Rays.lean](../PhysicalMemory/Geometry/Rays.lean),
  and [Regular.lean](../PhysicalMemory/Geometry/Regular.lean) applies them to an isomorphism.
- §3 is in [Transport.lean](../PhysicalMemory/Geometry/Transport.lean) for equations (1) and (2),
  [Size.lean](../PhysicalMemory/Geometry/Size.lean) for the norm, and
  [Finite.lean](../PhysicalMemory/Geometry/Finite.lean) for the dimension. A field is given at each
  event in the chart at its own place. Only velocities of families of
  isomorphisms occur, so no vector field has to be integrated.
- §4 is `FieldSpace.exists_limit_field` in
  [Minimum.lean](../PhysicalMemory/Geometry/Minimum.lean). The facts on groups of isometries of a
  space of finite dimension are in [Recurrence.lean](../PhysicalMemory/Geometry/Recurrence.lean), and
  the derivative of the pullback in [Pullback.lean](../PhysicalMemory/Geometry/Pullback.lean).
- §5 is in [Similar.lean](../PhysicalMemory/Geometry/Similar.lean). Two steps are shorter there. The
  spatial component $B$ is removed with $|B|$ in place of $|B|^2$. At a
  maximum of $\tau_l+L|B|$ follow the short geodesic in the direction of $B$.
  Along it $|B|$ is nowhere smaller than at its start, so $\tau_l$ has a
  local maximum there and $d\tau_l(B)=0$. The formula for $d\tau_l$ is not
  needed, only that the derivative of $\Phi_l$ takes null vectors to null
  vectors. The estimate for the distances has the factor $2\epsilon_l$, since
  the errors in time and in space are added.
