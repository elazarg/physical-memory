# How much of a GHZ state does one bit certify?

Each of $m\ge3$ fixed laboratories gets a number modulo four,
uniformly subject to an even total. Each sends one bit to a
reader, with both symbols available and no silence. All signals
arrive. There is no communication between laboratories. The
reader has no side information and uses any decoder to decide
whether the sum is zero or two. The laboratories may have a
joint finite-dimensional state $\rho$ and shared independent
classical coins. Write $b=1-2\Pr(\text{error})$ for the bias.
A hidden, uniform input mask of sum zero makes the law at the
reader depend only on the sum, with every proper subrecord
independent of the inputs. It costs no average success.

Let $\Xi(\rho)$ be the largest overlap with
$|G_m\rangle=(|0^m\rangle+|1^m\rangle)/\sqrt2$ obtainable by
local channels on $\rho$. Overlap means the expectation of
the rank-one projection. The channels may discard systems
but cannot communicate or postselect.

**Theorem.** The minimum $\Xi$ compatible with bias at least
$b\in[0,1]$ is
$$
           \max\{1/2,1-a_m(1-b)\}.                               \tag{1}
$$
This remains true if one specified laboratory can send an
arbitrary finite word. There is exactly one exceptional number of laboratories.
Put
$$
 u=1/\sqrt2,\quad \alpha=1+u,\quad
 x=(\sqrt{10}-1)/3,\quad \beta=x(2-x^2)/2 .
$$
Then
$$
 a_m=\begin{cases}
 \alpha& m=3\text{ or }m\ge5,\\
 (7/8+2\beta)/(1/2+4\beta(1-u))&m=4 .
 \end{cases}
$$
The slopes are about $1.707107$ and $1.726169$. Four
laboratories can reach bias $1-1/(2a_4)>1/\sqrt2$ with
extractable overlap only one half.

This is the binary part of the [robust group sum](ROBUST-SUMS.md)
with the best possible guarantee. In the independent-source
model the [voting problem](MAJORITY.md) asks for the best
score as the number of laboratories grows.

## Reduction to a Bell operator

In fact let $H=\{0,h\}$ be a subgroup of a finite abelian
input group $A$. The case where $H$ is a direct summand admits
an exact classical protocol. Otherwise $h=2a_0$ for some $a_0$,
since a nonzero image in $A/2A$ would give a binary functional
retracting onto $H$. In this case the bound in (1) applies
with the same constants. Attainment holds whenever $h\in2A\setminus4A$. Indeed in
$A/4A$ this element has a nonzero projection on a cyclic
factor of order four. The resulting surjection
$A\to\mathbb Z/4$ sends $h$ to two and maps the uniform
promise onto the uniform promise. Lift tuples by choosing
arbitrary preimages of the first $m-1$ inputs and prescribing
the sum in $H$, so every fiber has the same size.

For independent uniform local shifts $h_i$ in $H$, expand the
decoder sign in the Fourier basis on the binary words. In
correlation with the shifted answer sign every term missing
a sender vanishes. Its expectation does not depend on that
sender's shift, which flips the sign. The remaining coefficient
is in $[-1,1]$ and can be simulated by a random sign. Add
each shift bit to its local output and include the random
sign at one site. This gives an additive strategy of the
same bias. The argument also applies with $m-1$ binary
laboratories and one with arbitrary words by doing the
expansion at each fixed word of the last laboratory and
using the last laboratory for the random sign.

Use inputs $a_0 z_i$ for uniform even binary strings $z$. To
retain the original bias on average first add a shared uniform
tuple on the full promise and subtract its sum from one
local **output**.
Fix coins for at least that bias. Dilate the two resulting
sign observables at each site to reflections $A_i^0,A_i^1$
with fixed local ancillas. Put
$$
 T_i=(A_i^0+\mathrm i A_i^1)/2,\qquad
 W_\phi=e^{\mathrm i\phi}\bigotimes_i T_i+
                   e^{-\mathrm i\phi}\bigotimes_i T_i^* .
$$
The score $\langle W_0\rangle$ is exactly the bias on the
even strings. In the expansion they have weights
$2^{1-m}(-1)^{\sum z_i/2}$, and odd strings vanish.
Conversely for $A=\mathbb Z/4$ write each input as
$z_i+2w_i$ in bits. Include $w_i$ in the local output by
addition modulo two. Every strategy for $W_0$ is realized.

For three laboratories $4W_0$ is the Mermin operator up to
input and sign conventions.
The estimate in (1) follows from
[Kaniewski, Proposition 2](https://arxiv.org/abs/1604.08176).
For odd numbers of parties this is also the Mermin phase
of the Mermin--Ardehali--Belinskii--Klyshko (MABK) family.
[Kreindel and Zabokritskiy (Yohananov)](https://arxiv.org/abs/2610.08516)
give the sharp MABK tradeoff. We use that paper for
comparison. Our bound for $m\ge4$ is proved below. For even numbers of parties
the conventional MABK phase differs by $\pi/4$ up to signs
and input relabellings. Our proof below treats **every**
phase with the same bound for $m\ge4$. For $m\ge5$ it is
sharp at every phase. The exceptional slope at four is for
$\phi=0$ and its multiples-of-$\pi/2$ relabellings. At
other phases the optimal slope lies between $\alpha$ and $a_4$.

## The states forcing the bound

A product output of zero bits always gives overlap one half.
Use $T_i=|0\rangle\langle1|$ on a qubit, obtained from the
Pauli matrices $X,Y$. Add a one-dimensional orthogonal flag
$|*\rangle$ when needed. On this flag choose signs giving
$T_i=e^{\mathrm i\theta_i}/\sqrt2$ with
$\theta_i=\pm\pi/4$. The state
$(|0^m\rangle+e^{-\mathrm i\phi}|1^m\rangle)/\sqrt2$
has score one. With a flag at $i$ and the corresponding state
on the remaining qubits with phase $\phi+\theta_i$, the score
is $u$. This state is a product across one cut, so its
extractable overlap is at most one half by the two equal
Schmidt coefficients of the target. Mixing these states gives
sharpness for the slope $\alpha$ by convexity of $\Xi$.

For four laboratories take $\phi=0$ and choose two positive
and two negative flag phases. Form a mixture with the
following **unnormalized** weights.

| Component | Weight | Bias |
|---|---:|---:|
| Four qubits in the ideal state | $3/4$ | $1$ |
| Just one flag, the other three in the indicated state | $\beta$ at each of four sites | $u$ |
| All flags | $1$ | $1/2$ |

The last score uses $\sum_i\theta_i=0$. The total weight
is $7/4+4\beta$ and the normalized bias is $1-1/(2a_4)$.
We show that every choice of local channels gives overlap at
most one half on this mixture.

Write $F_0,F_i,F_*$ for the overlaps on the first component,
the single flag at $i$, and all flags. Let $f_i$ be the
probability of output zero from flag $i$ and
$y_i=2\sqrt{f_i(1-f_i)}$. The arithmetic and geometric mean
inequality applied to the two populations and the coherence
of the product flag output gives
$$
 F_*\le\tfrac14\sum_i g(y_i),\qquad g(y)=(2-y^2)^2/8 .
$$
Indeed bound each coherence by $\sqrt{f_i(1-f_i)}$ and use
$(f_i^4+(1-f_i)^4+2f_i^2(1-f_i)^2)/2=g(y_i)$.
The tangent to $g$ at $x$ passes through $(1,g(1))$ and lies
above $g$ throughout $[0,1]$. Its slope is $-\beta$ and
eight times the difference from $g(y)$ is
$(1-y)(y-x)^2(y+1+2x)$. Thus
$$
                   g(y)+\beta(1+y)\le1/8+2\beta .                \tag{2}
$$

Fix $i$ and choose any two other laboratories. Their input
marginal is the same equal mixture of $00,11$ on the first
and the single-flag component. Write $p,q$ for their joint
output probabilities of $00,11$ under the channels. Positivity
of the full output gives
$$
 F_0\le(\sqrt p+\sqrt q)^2/2,\qquad
 F_i\le(\sqrt{f_i p}+\sqrt{(1-f_i)q})^2/2.
$$
Up to exchanging bits, $(\sqrt{2p},\sqrt{2q})$ is bounded
coordinatewise by a point of the segment joining $(1,1)$
to $(\sqrt2,0)$. Indeed if $p,q\le1/2$ this is immediate.
If $p>1/2$, both zero marginals of the pair exceed one half,
say $(1+d)/2,(1+e)/2$. Given the common input bit, the
conditional zero probabilities are at most one and have
these means. Their deviations from the means are at most
$(1-d)/2,(1-e)/2$, respectively. Conditional independence
gives
$$
  2p\le1+de,\qquad 2q\le(1-d)(1-e)\le(1-\sqrt{de})^2 .
$$
Use convexity of $\sqrt{1+t^2}$ for $t=\sqrt{de}$.
The case $q>1/2$ follows by exchanging bits.

Both displayed bounds for the overlaps are increasing and
convex in the two square roots. At the balanced endpoint
$F_0\le1$ and $F_i\le(1+y_i)/4$. At the other endpoint
both are at most $1/2$. Thus (2) and $g\le1/2$ give
$$
 (3/4)F_0+4\beta F_i+g(y_i)\le(7/4+4\beta)/2
$$
throughout the segment. Average over $i$ to prove the claim.
Mixtures with the ideal state fill the line in (1).

## Extracting a qubit

We prove the matching lower bound for $m\ge4$. Decompose
each pair of reflections into blocks of dimension at most two.
Indeed the first interchanges the conjugate eigenvalues of
their product. On the real eigenspaces diagonalize the first.
Embed a one-dimensional block into a pair by adding an unused
eigenvector with both signs reversed. In a suitable basis
both reflections are off diagonal and
$$
 T=\begin{pmatrix}0&c\\s e^{\mathrm i\omega}&0\end{pmatrix},
 \qquad c\ge s\ge0,\qquad c^2+s^2=1 .
$$
The last identity follows from $T^*T+TT^*=I$. Local projection
onto the block labels preserves the score.

Use the following channel in the Heisenberg picture for one
block. Here $E_{ab}=|a\rangle\langle b|$.
$$
 E_{00}\mapsto\operatorname{diag}(1-d+z,d+z),\qquad
 E_{01}\mapsto U E_{01}+V e^{\mathrm i\omega}E_{10}.
$$
Extend by unitality and adjoints. It is completely positive if
$|z|\le\min(d,1-d)$ and
$U^2\le(1-d)^2-z^2,\ V^2\le d^2-z^2$, by the two blocks of
the Choi matrix. Take the target with relative phase
$e^{-\mathrm i\phi}$, removable by a local phase gate.

For $m\ge5$ set
$$
       d=\alpha(1-c),\qquad z=0,\qquad U=1-d,\qquad V=d .
$$
These are the local mixture probabilities in the
[Kreindel and Zabokritskiy (Yohananov) extraction](https://arxiv.org/abs/2610.08516),
expressed in terms of the larger matrix entry $c$.

Put $\lambda=\sqrt2-1$. For $m=4$ write $a=a_4$ and set
$$
 w=\lambda/2,\quad
 R=(1+w^2)/(4w^2),\quad \tau=\frac{4(1-u)(a-\alpha)}{1-x}.
$$
Here $0<\tau<1$ (about $0.080$). Set
$$
 r=\min(1/2,R(1-c)),\qquad
 d=\frac{a(1-c)-\tau(3-x)r/2}{1-\tau}.
$$
With probability $1-\tau$ all sites use the preceding
channel with this $d$, $z=0$, $U=1-d$, $V=d$. With probability
$\tau$ all use a common uniform sign and take
$$
 d_{\rm new}=r,\qquad z=\pm r\sqrt{1-x^2},\qquad
 U=1-(2-x)r,\qquad V=xr .
$$
The latter is admissible since
$(1-r)^2-z^2-U^2=2(1-x)r(1-2r)\ge0$.
The shared choices are just a proof device. Some fixed
choice gives at least the average overlap.

In both branches $0\le U\le c$ and $0\le V\le s$.
Indeed $1-c\le d\le\alpha(1-c)\le\min(s,1/2)$, using
$\alpha(1-c)\le r\le R(1-c)$ and
$a=\alpha(1+\tau(1-x)/2)$. For the lower bound on $d$,
$a-\tau(3-x)R/2>1-\tau$. Also $xr\le s$, since the ratio
$r/s$ peaks where $r$ reaches $1/2$, at $s=2w/(1+w^2)>x/2$.

## A scalar inequality on each complementary pair

Fix a pair of opposite binary strings. In their order choose
at each site either the first or the second entry from each
of the following pairs, using the same choice in every row.
$$
 (c,s),\qquad (1-d,d),\qquad (1-r,r),\qquad
                          (1-(2-x)r,xr).
$$
Call the vectors of selected entries $C,D,E,J$ respectively.
Write primes for the complementary choices. For any vector
$Z$ write $\pi Z=\prod_i Z_i$ and $[Z]=\pi Z+\pi Z'$.
In the four-party case also set
$$
 \mathcal D=\tfrac12\sum_{\pm}\big(
   \pi(E\pm r\sqrt{1-x^2})+\pi(E'\pm r\sqrt{1-x^2})\big)
$$
where $r$ in this formula denotes the vector of local $r_i$.
Then the needed inequality, with $a=a_m$, is
$$
 a-1-a[C]+
 \begin{cases}
 [D]&m\ge5,\\
 (1-\tau)[D]+\tau(\mathcal D+[J])/2&m=4
 \end{cases}
 \ \ge0.                                                         \tag{3}
$$

To see why this suffices, pull the target projection back
through the channels, averaging the shared choices. Call the
result $K$. Test $K+(a-1)I-aW_\phi$ on the chosen pair.
There are no entries between different pairs. The two diagonal
entries are equal. The contribution of $K$ to each is
$[D]/2$ for $m\ge5$ or
$((1-\tau)[D]+\tau\mathcal D)/2$ at four. In the off-diagonal
entry the two phases in $K$ are exactly those in $W_\phi$,
one for each orientation. In the first orientation the
moduli before subtraction are $\pi D/2$ and $a\pi C$
respectively, replacing $\pi D$ by
$(1-\tau)\pi D+\tau\pi J$ at four. The latter modulus
dominates since $a\pi C\ge\pi D/2$ and, at four,
$a\pi C\ge((1-\tau)\pi D+\tau\pi J)/2$, by $U\le c,V\le s$.
Likewise for the other
orientation. The triangle inequality therefore gives (3)
as a lower bound on the smaller eigenvalue. Taking expectations
proves (1). The channel mixture works for every state with
the same observables.

The constants at four come from equality on the three
types of components in the extremal mixture. For all
$c_i=1$ equality is immediate in the main orientation.
One flag gives $a=\alpha(1+\tau(1-x)/2)$. With four flags
$(\mathcal D+[J])/2=g(x)$, so the equation becomes
$a/2-7/8+\tau(g(x)-1/8)=0$. Using $g(x)-1/8=\beta(1-x)$
recovers $a_4$.

### Five or more laboratories

It suffices to prove (3) at five. Dropping a site can only
increase $a[C]-[D]$, since $\pi D\le\pi C$ on the remaining
sites and $1-D_i\le\alpha(1-C_i)$ in either orientation.
The latter is equality on choosing $c$, and follows from
$c+s\le\sqrt2$ on choosing $s$.

Set $\nu=1/\alpha=1-\lambda$ and write $q_i=1-D_i$.
Exchange the strings if necessary so
$\prod q_i\le\prod(1-q_i)$. Then $t=(\prod q_i)^{1/5}\le1/2$
by the arithmetic and geometric mean inequality. Locally
$$
     C_i\le1-\nu q_i,\qquad (C_i')^2\le2\nu q_i .
$$
For $C_i=c$ use $s^2\le2(1-c)$. For $C_i=s$ use
$c=\lambda+\nu q_i$ on $1/2\le q_i\le1$, where
$(\lambda+\nu q_i)^2\le q_i$ by convexity.

At fixed product of the $q_i$, the expression
$\nu\prod(1-q_i)-\prod(1-\nu q_i)$ is minimized at equal
entries. Indeed with the product of a pair fixed the
coefficient of their sum is
$\nu(\prod_{\rm rest}(1-\nu q_i)-\prod_{\rm rest}(1-q_i))\ge0$.
Repeatedly equalize the largest and smallest by geometric
means, or minimize the logarithmic spread among minimizers.
Zero entries follow by continuity. Thus it suffices that
$$
 \lambda+\nu(1-t)^5-(1-\nu t)^5
                      \ge (2\nu t)^{5/2}-\nu t^5 .
$$
Divide by $t^2$ for $t>0$. The left side is
$20\nu\int_\nu^1\int_0^1 v(1-zvt)^3\,dv\,dz$,
decreasing in $t$. The right side
$(2\nu)^{5/2}\sqrt t-\nu t^3$ is increasing through $1/2$
by differentiation. At $1/2$ the divided left side exceeds
one and the right side is less than one. This proves (3).

### Four laboratories

Here is a finite polynomial certificate for (3). Use
$t=s/(1+c)$, so $c=(1-t^2)/(1+t^2)$ and $s=2t/(1+t^2)$.
Split $[0,\lambda]$ at $w$. The expression $r$ is affine
in $c$ on each part. For an interval with endpoints $b,e$
write $t=(b+e y)/(1+y)$, $y\ge0$. Multiply (3) by the product
of the four positive denominators
$(1+y)^2+(b+e y)^2$. The resulting polynomial has degree
at most two in each variable.

To compute a coefficient use the following table. In each
coordinate use $(b,b),(b,e),(e,e)$ for exponents $0,1,2$
respectively. Label these pairs by digits $0,1,2$ on the
first interval and $2,3,4$ on the second. For each pair
$(v,z)$ evaluate
$$
 c=\frac{1-vz}{1+vz},\qquad s=\frac{v+z}{1+vz},\qquad
        \text{weight}=(1+vz)(1+\mathbf1_{v\ne z}).
$$
Evaluate the left side of (3) at these entries and multiply
by the four weights. This is the coefficient by separate
affinity on the chosen intervals. In particular the middle
pair of each interval uses the formula for $r$ on that
interval. It need not be a physical angle.

These are rational **lower bounds** for the coefficients,
in units of $1/1000$. Sort the four digits for the lookup.
Every other coefficient is nonnegative. For reproducibility
the calculation for each row is the minimum over $16$ choices
of orientation. There are only $\binom84=70$ rows before
discarding unused bounds. Odd powers of $\sqrt{1-x^2}$
cancel in $\mathcal D$.

| Digits | Bound | Digits | Bound |
|---|---:|---|---:|
| 1111 | $-51$ | 0022 | $32$ |
| 1112 | $-51$ | 0122 | $64$ |
| 1113 | $-225$ | 0123 | $147$ |
| 1114 | $-102$ | 0124 | $92$ |
| 3333 | $-143$ | 2244 | $107$ |
| 3334 | $-70$ | 2344 | $143$ |
| 3344 | $-13$ | 2444 | $101$ |

Each left column is paid for by the right in the same row
using the arithmetic and geometric mean inequality. More
explicitly, for 1111 and 3333 the six permutations on the
right have the left monomial as their geometric mean. For
1112 and 3334 keep the exceptional digit fixed and average
the six permutations of the other three digits on the right.
Each right monomial pays twice at most, and $3\cdot64>51$,
$3\cdot143>70$. For 1113 and 1114 the exceptional digit
belongs to the other interval. It is fixed and all six
permutations are available without reuse. Finally for
3344 replace the two middle digits by 2 and 4 in both
orders, so that each 2444 monomial is used three times
and $2\cdot101>3\cdot13$. These replacements are always
in the same intervals as the original monomial, including
when digit 2 can represent either endpoint. Endpoints at
infinity follow by continuity.

The [exact checker](../checks/binary_sums_check.py) evaluates
all $1120$ entries in $\mathbb Q(\sqrt2,\sqrt5)$ and verifies
the monomial bounds. The coefficient formula, the channel
construction and the reduction to (3) have written proofs.
Together they cover the entire continuous domain.
