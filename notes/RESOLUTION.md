# How large must an experiment be to tell two spaces apart?

[Finite outcomes determine a smooth closed space up to scale](RECONSTRUCTION.md), and no
fixed size of experiment is enough for all pairs. Here is a family with one parameter in which
the size can be bounded from both sides. For $1\le r\le2$ let

$$
T_r=\mathbb R^3/(\mathbb Z\times r\mathbb Z\times r\mathbb Z),
$$

a circle of length one times a square torus of side $r$. Time is ordinary and all parts move freely.
Write $F_n(r)$ for the set of orders with at most $n$ events that occur over $T_r$, with no two
events on a common light ray. Let $W(\delta)$ be the least $n$ such that $F_n(r)\ne F_n(r')$ for all
$r,r'\in[1,2]$ with $|r-r'|\ge\delta$. Logarithms have base two.

**Theorem 1.** As $\delta\to0$,

$$
\Bigl(\frac13-o(1)\Bigr)\frac{\log(1/\delta)}{\log\log(1/\delta)}
\ \le\ W(\delta)\ \le\ 90\left\lceil\frac{27}{4\delta}\right\rceil .
$$

[Theorem 6](#one-complete-order-for-a-threshold) improves 90 to 74
and makes each rational comparison one complete order.
[Theorem 7](#the-cost-of-asking-several-questions) bounds the total
event cost of estimating an unknown parameter by adaptive questions.

The lower bound counts configurations. The upper bound is an explicit experiment that compares
$\sqrt{1+2r^2}$ with a rational number. The two are exponentially far apart, and we do not know
where the truth lies. The constants of the lower bound are poor. It says nothing useful for
$\delta$ of ordinary size.

## The lower bound

**Lemma 2.** The interval $[1,2]$ is a union of at most $2^{3n\log n+O(n)}$ points and intervals on
each of which $F_n$ is constant.

*Proof.* Describe $n$ events over $T_r$ by times $t_i$ and coordinates in
$(0,1)\times(0,r)\times(0,r)$. Together with $r$ these are $k=4n+1$ real variables. For a pair $i,j$ let
$v$ be the difference of the coordinate vectors. Each coordinate of $v$ is smaller than the
side in absolute value, so a nearest lift is found among the 27 translates by
$\ell=(a,br,cr)$ with $a,b,c\in\{-1,0,1\}$. Hence the signs of the 27 quadratic polynomials
$(t_i-t_j)^2-|v+\ell|^2$ and of $t_i-t_j$ tell whether $i$ is before $j$, after it, or
unrelated. Add the $6n$ polynomials that bound the coordinates. There are
$m=28\binom n2+6n\le14n^2$ polynomials for $n\ge1$ of degree at most two.

Warren's theorem ([1968](https://doi.org/10.1090/S0002-9947-1968-0226281-1), stated for components in [Alon, Theorem
5.2](https://web.math.princeton.edu/~nalon/PDFS/tools1.pdf#page=13)) bounds the number of
connected components of the set where none of $m\ge k$ polynomials of degree at most $D$ in $k$ variables
vanishes by $(4eDm/k)^k$. Here this is at most $(77n)^{4n+1}$. Permuting the events
permutes the components that satisfy the coordinate bounds, and no component is fixed by a
nontrivial permutation, since the order of the times is constant on it. All components in an orbit
give isomorphic orders and have the same projection to $r$. So up to permutation there are at most

$$
N=\frac{(77n)^{4n+1}}{n!}=2^{3n\log n+O(n)}
$$

components. Each projects to an interval that is relatively open in $\mathbb R$, and one order
occurs for every $r$ in it.

Conversely let an order with $n$ elements occur over $T_r$. Its placements over the fixed $T_r$ form an
open set. None of the polynomials vanishes identically for fixed $r$, so some placement avoids
all their zeros, with coordinates inside the open intervals. Thus the parameters for which the order occurs are a union of some of the $N$
intervals. The at most $2N$ endpoints cut $[1,2]$ into at most $4N+1$ points and intervals on which the
set of orders with exactly $n$ elements is constant. An order with fewer elements occurs exactly
when it occurs with a chain added after everything else, so $F_n$ is constant too. $\square$

*Proof of the lower bound.* Let $L=\log(1/\delta)$ and
$n=\lfloor(\frac13-\varepsilon)L/\log L\rfloor$. Then $3n\log n+O(n)\le(1-3\varepsilon+o(1))L$. For small
$\delta$ there are fewer cells than the $\lfloor1/\delta\rfloor+1$ points of $[1,2]$ spaced by
$\delta$. Two of them share a cell, so $W(\delta)>n$. $\square$

**Almost every torus.** *For almost every $r\in[1,2]$, every $\varepsilon>0$ and all large $b$, the
condition $|r-r'|\le2^{-b}$ implies $F_n(r)=F_n(r')$ for
$n\le(\frac13-\varepsilon)b/\log b$.* The points within $2^{-b}$ of a cell boundary have total
measure at most $2^{-b}\cdot2^{(1-3\varepsilon+o(1))b}$, for the largest $n$ allowed. Smaller $n$ follow. This is summable, so by the
Borel–Cantelli lemma almost every $r$ is near a boundary for finitely many $b$ only. Take
$\varepsilon$ along a sequence. So for a typical torus even the complete list $F_n(r)$ gives only
$O(n\log n)$ binary digits of $r$, however cleverly it is used.

## An order that takes half a turn

**The figure.** Take elements $y_1,y_2,y_3$, elements $x_{i,s}$ for $i=1,\dots,4$ and
lists $s$ of three signs, and elements $z_u$ for lists $u$ of three signs. These are $3+32+8=43$
elements. Require

- $x_{i,s}\ll y_j$ if $s_j=+$, and no relation between them if $s_j=-$,
- for $i\le3$, $x_{i,s}\ll z_u$ if $u_i=+$, and no relation between them if $u_i=-$,
- $x_{4,s}\ll z_u$ always.

Nothing is required of the other pairs. This is a variant of the
[43-event order of TIDES](TIDES.md#three-or-more-dimensions-of-space).

**Lemma 3.** The figure does not occur in Minkowski space with three space dimensions.

*Proof.* Use the vectors in $\mathbb R^6$ and [halving](TIDES.md#halving). For each $i$ a positive
combination $X_i$ of the $X_{i,s}$ is orthogonal to $Y_1,Y_2,Y_3$, and these three are
independent. So $X_1,\dots,X_4$ lie in a space of dimension three. For $i\le3$ the products $X_i\cdot Z_u$
have the signs $u_i$. So $X_1,X_2,X_3$ are independent and span this space, and a positive
combination $Z$ of the $Z_u$ is orthogonal to them. Then $Z\cdot X_4=0$. But all
$Z_u\cdot X_{4,s}$ are positive. $\square$

Add a bottom $a$ and a top $b$ with $a\ll w\ll b$ for all 43 elements $w$.

**Lemma 4.** Let $1\le r\le2$ and let $\lambda$ be the translation of length one.

1. If the figure with bottom and top occurs over $T_r$, then $t_b-t_a>\frac12$.
2. For every place $x$ and every $h>\frac12$ it occurs with $a=(0,x)$ and $b=(h,x+\frac12\lambda)$.

*Proof.* 1. Let $t_b-t_a\le\frac12$. Different lifts of a place are at distance at least one. Every
element $w$ has $d(x_a,x_w)<t_w-t_a<\frac12$, so exactly one lift of $x_w$ is at distance less than
$\frac12$ from a fixed lift of $x_a$. Use these lifts. If $v\ll w$, go from $x_a$ to $x_v$ and on to
$x_w$ by shortest paths. The path is shorter than $t_w-t_a<\frac12$, so its lift passes
through the chosen lifts of $x_v$ and $x_w$. Hence $v\ll w$ upstairs. Unrelated pairs stay unrelated, since
distances upstairs are not smaller. So the figure occurs in Minkowski space, against Lemma 3.

2. *An exact figure in space.* Choose an orthonormal basis $e_1,e_2,e_3$ of $\mathbb R^3$
with $\lambda=\cos\theta\,e_3+\sin\theta\,e_1$ for a small $\theta>0$. For small $\rho>0$ take

$$
x_i=(0,\ \rho(\cos\alpha_ie_1+\sin\alpha_ie_2)),\quad
y_j=(\rho\cosh\eta_j,\ \rho\sinh\eta_j\,e_3),\quad
z=(\rho\cosh\eta,\ \rho\sinh\eta\,e_3),
$$

with different $\eta_j$ and different points on the circle. Each $x_i$ is on a common light ray with each
$y_j$ and with $z$, because $\cosh^2=1+\sinh^2$. Choose the points so that $\cos\alpha_4$ is smaller than the other
three cosines, and choose $c$ strictly between. Fix $\eta$ by

$$
\rho\sinh\eta\cos\theta=\tfrac12+c\rho\sin\theta .
$$

*In the torus.* The place of $z$ is also reached the other way round, as $z-\lambda$. For any
place $x$ the second way is shorter exactly when $\lambda\cdot(z-x)>\frac12$. By the choice of $\eta$
this holds for $x_4$ and fails, with a strict gap, for $x_1,x_2,x_3$. As $\theta$ and $\rho$ tend to zero,
$z-x_i$ tends to $\frac12\lambda$, whose only nearest lattice points are $0$ and $\lambda$, so no other
way competes. All $y_j$ are close to the $x_i$, where the direct way is the only shortest one. So over
$T_r$ the light contacts are kept except the one between $x_4$ and $z$, and $x_4\ll z$.

*Spreading.* Near $z$ the three functions "elapsed time minus distance from $x_i$", $i\le3$, are
smooth. Their gradients for the Lorentzian metric are proportional to the null vectors $z-x_i$. These are independent, since the three
different points $x_i$ of a circle are affinely independent and $z$ is not in their plane. So there are
eight events $z_u$ close to $z$ where they have the signs $u_i$, and still $x_4\ll z_u$. In the same way
the three null vectors $y_j-x_i$ are independent for each $i$, as three points of one branch of a hyperbola
are not on a line and $x_i$ is not in their plane. So there are eight events $x_{i,s}$, much closer to $x_i$,
with the signs $s_j$ against $y_j$. The strict comparisons with the $z_u$ persist. All displacements are small compared
with the elapsed times, so a negative sign means that the two events are unrelated. This is the figure.

*Bottom and top.* As $\theta,\rho\to0$ the time of $z$ tends to $\frac12$ and its place to
$\frac12\lambda$, and the $x_i$ and $y_j$ tend to $(0,0)$. Move the figure to the place $x$ and later by a
time $\sigma$ with $0<\sigma<h-\frac12$. Then choose $\theta,\rho$, the displacements of the $z_u$ and those of the $x_{i,s}$, in
this order and each small enough. Every event is strictly
after $(0,x)$ and strictly before $(h,x+\frac12\lambda)$. $\square$

## A comparison with a rational number

The largest distance in $T_r$ is $D(r)=\frac12\sqrt{1+2r^2}$, between any $x$ and
$\bar x=x+(\frac12,\frac r2,\frac r2)$. Put $u(r)=1/(2D(r))=1/\sqrt{1+2r^2}$.

**The experiment $E_{p,q}$.** Let $0<p<q$ be integers. Take $2q$ copies of the figure with bottom and top, the
top of each being the bottom of the next. From the first bottom $w_0$ to the last top $w_{2p}$ take further
events $w_1,\dots,w_{2p-1}$ with $w_{k-1}$ and $w_k$ unrelated for every $k$. Nothing else is
required. There are $43\cdot2q+(2q+1)+(2p-1)=88q+2p$ events.

**Lemma 5.** $E_{p,q}$ occurs over $T_r$ if and only if $u(r)<p/q$.

*Proof.* Let $T$ be the time from $w_0$ to $w_{2p}$. By Lemma 4, $T>2q\cdot\frac12=q$. Unrelated events
differ in time by less than $D(r)$, so $T<2pD(r)$. Hence $q<2pD(r)$.

Conversely let $q<T<2pD(r)$. Place the copies one after the other, each of duration
$T/(2q)>\frac12$, alternately from $x$ to $x+\frac12\lambda$ and back. Translation by
$\frac12\lambda$ and by $-\frac12\lambda$ is the same in $T_r$. The last top is at $x$ again. Place the $w_k$ alternately at
$x$ and $\bar x$, at intervals $T/(2p)<D(r)$. The last one is at $x$ too, so the
two sequences have the same ends. Some events of the two sequences may coincide. All conditions are open, so a small
change makes the events distinct. $\square$

*Proof of the upper bound.* Let $r<r'$. The function $|u'(r)|=2r(1+2r^2)^{-3/2}$ is decreasing on
$[1,2]$ and equals $4/27$ at the end. So $u(r)-u(r')\ge\frac4{27}(r'-r)$. Let
$q=\lceil1/(u(r)-u(r'))\rceil$ and $p=\lfloor q\,u(r)\rfloor$. Then $u(r')<p/q\le u(r)<1$. The
experiment occurs over $T_{r'}$ and not over $T_r$. Perturb a placement over $T_{r'}$ so that no two events are
on a common light ray. Its order belongs to $F_n(r')$ for $n=88q+2p\le90q$, and not to $F_n(r)$, since it
satisfies all requirements of $E_{p,q}$. $\square$

## One complete order for a threshold

The experiment in Lemma 5 leaves pairs unspecified. Its success is
a disjunction over possible completions. For binary search with questions
of the form "does this one poset occur?" we need one completion valid
on the **whole** yes interval. We can do this and shorten the clock.

**Theorem 6.** For each $0<p<q$ there is one fully specified order on
$72q+2p$ events that occurs over $T_r$ exactly when
$u(r)<p/q$. Here $u$ is the injectivity radius divided by the diameter.

*Proof.* Replace the 43 internal events of each clock by the 35-event
order of [ROUND](ROUND.md#the-order). It fails in Minkowski space, so
the lift argument of Lemma 4 still gives duration greater than $1/2$.
The second route construction in [ROUND](ROUND.md#constant-curvature-with-a-second-route)
can be concentrated arbitrarily close to the two ends of a half turn,
with all but the last group near its start. Thus it gives the other
direction of Lemma 4 too. Explicitly, in the flat torus take the short
period for the direction of the lifted segment. Concentrate first, then
make the change of alignment, deformation and spreading arbitrarily
small. Translate in time so both endpoint inequalities are strict.
The number of events becomes $2q(35+1)+2p$.

For each $r$ on the yes side choose $0<s<r$ so close to $r$ that
$q<2pD(s)$. In the construction of Lemma 5 use the displacement
$(1/2,s/2,s/2)$ for the alternating distant sites and choose
$q<T<2pD(s)$. We only use $D(s)$ as the length of this displacement
in $T_r$. The clock events can stay so close to the short axis that
the **spread in each long coordinate is strictly less than $r/2$**
using representatives near zero for the clocks and $s/2$ for the
distant sites. Make a small generic perturbation preserving these
strict inequalities and all requirements. Now every pair has precisely
the same distance for every larger period $r'$. Neither long coordinate
needs a wrap. So this particular complete order persists for all $r'\ge r$.

Take a sequence of yes parameters tending down to the infimum of the
yes interval. Some fixed labelled completion recurs infinitely often
because the number of events is fixed. It works on the whole interval,
and cannot work at any no parameter by Lemma 5's duration inequalities.
If the interval includes $1$, just start there. If it is empty, build
a completion on a torus with $r>2$ large enough. The short loop and
the construction still work there. $\square$

The choice can in principle be made effectively. Enumerate completions
and test the threshold equivalence by quantifier elimination over the
reals using the finite list of lifts from Lemma 2. No claim of efficient
synthesis is needed for the event count. With the same choice of $p,q$
as in Theorem 1 this gives the improved bound
$W(\delta)\le74\lceil27/(4\delta)\rceil$.

## The cost of asking several questions

Let an unknown $r\in[1,2]$ be given by a yes or no oracle for occurrence
of **one finite order** at a time. It reports possibility, including a
reliable negative answer. This is stronger than running a program any
fixed number of times. A deterministic procedure may adapt its next
question to all preceding answers. It must return an interval of length
at most $2^{-b}$ containing $r$. Charge every question its number of
events, summing over the run. Let $C(b)$ be the least worst-case total.

**Theorem 7.** With binary logarithms,

$$
 \left(\frac16-o(1)\right)\frac{b^2}{\log b}
 \le C(b)\le O(2^b).
$$

The number of questions alone is between $b$ and $b+3$. No prior on
manifolds or on $r$ is assumed.

*Proof.* Use binary search on $u$ starting in $[0,1]$. Theorem 6
answers the $j$-th comparison with at most $74\cdot2^j$ events.
A negative answer includes equality. After $b+3$ steps the bound
$|u'|\ge4/27$ gives an interval for $r$ shorter than $2^{-b}$.
The sum of costs is geometric. At least $2^b$ leaves are needed to
cover the unit interval.

For the total lower bound take $2^{b-1}$ inputs at spacing $2^{1-b}$
so they require distinct answers. Average over these inputs only to
lower-bound the worst case. Fix $n\ge1$. Partition the grid according
to $F_n$ into at most $K_n=2^{3n\log n+O(n)}$ classes by Lemma 2.
Within each class give the procedure all answers to questions costing
at most $n$ for free. Prune those nodes from the tree, retaining the
unique possible child at each. A class of size $m$ still requires
average depth at least $\log m$ in questions costing **more** than
$n$, by the binary prefix bound. By convexity of $m\log m$, the
average number $A_n$ of such questions on the whole grid satisfies

$$
 A_n\ge b-1-\log K_n\ge b-1-3n\log n-O(n).
$$

Every question of size $k$ is counted once for each $0\le n<k$.
Consequently the same procedure's mean total cost is at least
$\sum_{n=1}^{N} A_n$ for $N=\lfloor b/(3\log b)\rfloor$.
Using $\log n\le\log b$, this is at least
$N(b-1)-\tfrac32 N(N+1)\log b-O(N^2)$, as claimed. $\square$

The same total lower bound holds if each question can ask about a
partial pattern, since $F_n$ determines all such answers on at most
$n$ events.
An $O(\log q)$ event threshold construction would give $O(b^2)$ total
cost by the same binary search. This leaves a logarithmic gap even
under that hypothesis. Distinguishing a *given pair*, asking one
*exact threshold* and estimating an *unknown parameter* have different
quantifiers.

## What the parameter means

Scale the tori to diameter one. For closed spaces let $d_{\rm Lip}(X,Y)$ be the infimum of
$\log\max(\operatorname{Lip}f,\operatorname{Lip}f^{-1})$ over bi-Lipschitz homeomorphisms $f$. Then

$$
d_{\rm Lip}(T_r,T_{r'})=|\log u(r)-\log u(r')| .
$$

The shortest loop that cannot be contracted has length $2u$ after scaling, and a homeomorphism takes loops that cannot be contracted
to loops that cannot be contracted. The image of a shortest one is at least as long as a shortest one in the other torus. So one of the two Lipschitz constants is at least the quotient of the two values of $u$. For
$r\le r'$ the diagonal linear map shrinks the short side by $u(r')/u(r)$ and stretches the others by
$r'u(r')/(ru(r))\ge1$. This is at most $u(r)/u(r')$, because $s/(1+2s^2)$ decreases for $s\ge1$.
So Theorem 1 holds with the same rates if the distance of the shapes replaces $|r-r'|$.

## Two space dimensions

For the rectangular tori $\mathbb R^2/(\mathbb Z\times r\mathbb Z)$ the same count has $3n+1$
variables and gives the factor $\frac12$ in place of $\frac13$. The figure is replaced by the 54-event order
of [STATIC](STATIC.md#the-two-figures) with the changed triangle, which can be placed near the light segment to the
opposite point of the short loop. The comparison has $110q+2p$ events and decides whether $1/\sqrt{1+r^2}<p/q$.
This gives $W(\delta)\le112\lceil5\sqrt5/(2\delta)\rceil$. The proof in three dimensions is
shorter because the tilt of the figure replaces the conformal maps used there.

## Programs

Let $W_{\rm prog}(\delta)$ be the least $m$ such that any two of the tori $T_r$ with
$|r-r'|\ge\delta$ are distinguished by the read values of a program with at most $m$ operations. Then

$$
\Bigl(\frac16-o(1)\Bigr)\frac{\log(1/\delta)}{\log\log(1/\delta)}\le W_{\rm prog}(\delta)\le O(1/\delta).
$$

By [PATTERNS, Lemmas 6 and 7](PATTERNS.md#proofs) an execution with $m$ operations can be given a strict schedule, and then it has a pattern with the $m$ operations and at most
$m-1$ separating events, and it can be produced wherever the pattern occurs. A small change of its events gives an order without contacts that contains the pattern, and
in another torus the chains of this order can be followed by paths slower than signals. So $F_{2m}(r)=F_{2m}(r')$ implies the
same outcomes for all programs with $m$ operations. For the upper bound use the [program of a
pattern](HORIZONS.md#statements) for $E_{p,q}$, with one thread per event and a helper for each miss. It has two operations for each required
relation and three for each required miss in one direction, and $E_{p,q}$ has $O(q)$ requirements.

## Open

With four timed operations [TICK-COST](TICK-COST.md) gives a
different measurement problem on round spheres. A similar component
count bounds total cost, but the optimum question count there is
exact, including one extra question forced by transcendence.

Are two of these tori at distance $2^{-b}$ always distinguished by an order of size polynomial in $b$?
The experiment above writes $q$ in unary, by repeating one figure. That small orders can
force [positions with exponentially many digits](HARDNESS.md) suggests that shorter experiments exist. Such
arithmetic would have to be tied to the length of the loop and the diameter, which we have not done.

## Scope and checks

The statements are for smooth flat tori with free motion. All proofs are on paper, and nobody has refereed
them. Counting sign patterns in this way is standard. We have not searched for earlier bounds of this kind.

Run `.venv/bin/python -B checks/resolution_check.py`. It builds the 43 events with bottom and top over three
tori and tests all required relations in floating point, with margins well above rounding. It also tests
the schedule and the arithmetic of the comparison for $q<40$, the constants on random pairs, and the
size of the cell count. It does not build a whole experiment $E_{p,q}$. The separate
`./check.sh round` checks a full order of Theorem 6 for $p/q=1/2$
at two parameters on the yes side, including all cross comparisons.
The impossibility in Lemmas 3 and 4 is proved and not computed.
