# Voting with overlapping quantum sources

Each of $n\ge3$ laboratories receives shares of independent
quantum sources. Initially every source misses at least one
laboratory. A later extension includes some states on all of them.
Before any later inputs each laboratory can produce a qubit
by a local channel. There is no communication or postselection.
Shared classical randomness is free. Unused systems can be
discarded. For fixed laboratories and all signals arriving,
consider two tasks.

* Maximize the overlap $F=\langle G_n|\rho|G_n\rangle$ of
  the output qubits with one GHZ state
  $|G_n\rangle=(|0^n\rangle+|1^n\rangle)/\sqrt2$.
* Instead use all the systems directly to solve the
  [promised sum problem](SUBGROUP-SUMS.md) with one classical
  bit per laboratory, with silence disallowed. Each input is in $\mathbb Z/4$, the sum
  is even, and the reader must distinguish zero from two
  on the uniform promise. The words are sent simultaneously
  and the decoder is arbitrary. Maximize the bias
  $B=1-2\Pr(\text{error})$. A uniform sum-zero mask of the inputs,
  hidden from the reader, gives
  exact privacy for each proper subrecord and makes the full
  law depend only on the sum, at no cost in average error.

Give each laboratory all but one of $n$ independent GHZ states.
More precisely source $i$ serves all laboratories except $i$.
**The two optima have the same first-order loss.** With
$\kappa=\sqrt{2/\pi}$, both are
$$
                       1-\kappa/\sqrt n+o(n^{-1/2}).              \tag{1}
$$
Coherent majority voting attains this to first order using
one qubit per participant at each source. Hence the minimum
decoding error is asymptotic to $1/\sqrt{2\pi n}$. We do not
claim optimality of the construction at fixed $n$.

**Theorem.** The upper bounds in (1) hold for arbitrary finite
families of independent finite-dimensional sources of two kinds.

* On any proper subset $E$, a generalized GHZ state
  $\sum_x\sqrt{p_x}\bigotimes_{i\in E}|x\rangle_i$
  in orthonormal local families, with arbitrary probabilities.
* Any quantum state on at most $n-h_n$ laboratories, where
  $h_n/\sqrt n\to\infty$.

For fixed $(h_n)$ the estimates are uniform in the number
and dimensions of sources. Mixtures by shared coins and local
noise are allowed. Thus even arbitrary extra entangled sources
on half the laboratories cannot improve the leading constant.

The [stronger bound](#more-sources-at-no-leading-cost) below
allows every stabilizer state on a proper subset, with arbitrary
local systems and arbitrary local operations. One can also
supply any number of qubit Dicke states, including W states,
even on all $n$ laboratories.

More generally designate some large sources for replacement
by classical labels. For now take any selection of generalized
GHZ sources on more than $3n/4$ laboratories. All other
sources may be arbitrary. Choose $l\le n$ laboratories
such that every designated source misses at least one of
them. One can always take $l=n$. Let
$$
 \gamma=\max_{w_i\ge0,\ \sum_i w_i=1}
         \min_E\sum_{i\notin E}w_i
$$
where $E$ runs over the remaining source sets and all
singletons. The proof uses the true maximum, at least $1/n$.
One may substitute any lower bound in (2) by monotonicity. Thus $1/\gamma$ is the fractional covering number
of their complements by points. These incidence conditions
are imposed after fixing shared coins, uniformly if the
family can depend on them.

Let $N$ be standard normal and set
$K(b)=b\,\mathbb E\operatorname{sech}^2(bN)$ for $b>0$.
Then $K(b)\sim b$ at zero and $K(b)\to\kappa$ at infinity.
For either score $W=F,B$, as $l\to\infty$,
$$
          1-W\ge(1-o(1))\,K(\gamma\sqrt l)/\sqrt l .             \tag{2}
$$
In particular the leading constant is $\kappa$ when
$\gamma\sqrt l\to\infty$. This proves the assertion for
$h_n/\sqrt n\to\infty$ by uniform weights and $l=n$,
designating all large generalized GHZ sources. The small
ones miss at least $n/4$ laboratories. Thus
$\gamma\ge\min(h_n/n,1/4,1-1/n)$.
If $h_n/\sqrt n\to c\in(0,\infty)$ we obtain at least
$K(c)$ for the scaled loss. No sharpness is claimed in this
intermediate regime. Even without restrictions on any
source apart from missing a laboratory, this gives loss
at least $(1-o(1))/n$ by taking $l=n$ and designating none.

A partition into $l$ nonempty groups with a GHZ source missing
just each group attains the leading constant $\kappa$ at
scale $1/\sqrt l$. Indeed at most four of these sources
have size at most $3n/4$ and uniform weights suffice for
the remaining-source bound. As another example, allow extra
arbitrary states that each miss one of $r=o(\sqrt n)$
specified laboratories. Use half uniform weight and half
uniform on those $r$ laboratories. With $l=n$ they cannot
improve (1), even together with the other allowed sources.
This includes adding any $o(\sqrt n)$ arbitrary proper sources.
Whether unrestricted states at all $n$ sources of size $n-1$
can improve (1) is open here.

## Coherent voting

Take $n$ even. Source $i$ is a GHZ state indexed by a sign
$g_i$. Laboratory $j$ sees all signs other than $g_j$. In the
computational basis apply locally
$$
 |g_{-j}\rangle\longmapsto
              |b_j\rangle\,|b_j g_{-j}\rangle,\qquad
 b_j=\operatorname{sign}\sum_{i\ne j}g_i .
$$
There are no ties locally. This is injective on basis states,
and so defines an isometry. When the global sum is nonzero
it has magnitude at least two. Every vote then agrees. The
opposite string $-g$ gives the opposite votes and exactly
the same remaining registers. These two branches thus have a
common GHZ factor. At a tie the votes disagree and have zero
projection onto that factor. The exact overlap is
$$
                       1-2^{-n}\binom{n}{n/2}.
$$
For odd $n$, omit one source. Its missing laboratory sees
all the remaining signs, votes by their majority and breaks a
tie by the first sign. Use the same local isometry there.
The other laboratories vote as in the even case with $n-1$
sources. The exact overlap for both parities, with $m=2\lfloor n/2\rfloor$, is
$$
                     1-2^{-m}\binom{m}{m/2}.
$$
The same construction works for $l$ groups by giving each
member the vote of its group and replacing $n$ by $l$ in
$m$. Stirling's formula gives the asserted asymptotics.

## Two products control both scores

In fact take any finite abelian input group $A$ with promised
subgroup $H=\{0,h\}$ of order two which is not a direct summand.
This means $h\in 2A$. Otherwise a binary functional on $A/2A$
nonzero on $h$ gives a retraction, and conversely every such
retraction kills $2A$. Choose $a\in A$ with $2a=h$.

**Lower bound for the bias.** Extend the nontrivial character
of $H$ to a circle character $\lambda$ of $A$. On the extracted
qubits each laboratory applies the phase $\lambda(x_i)$ on
$|1\rangle$ and measures in the sign basis. Use parity as
decoder. On the uniform promise the signed product observable,
averaged with the correct answer sign, is
$$
                 |0^n\rangle\langle 1^n|+|1^n\rangle\langle 0^n|. \tag{3}
$$
Indeed a matrix entry between opposite strings averages a
product of $\lambda$ and $\bar\lambda$ against the answer sign.
Mixed orientations give zero by character orthogonality,
testing a pair of inputs $a,-a$ since $\lambda(a)^2=-1$.
Both constant strings give coefficient one. Thus the GHZ
part contributes its full weight. At ties there is no component
on either constant string, giving exactly the same bias as
the overlap above.

**Upper bound for the bias.** Averaging over independent local
shifts in $H$ converts any binary decoder into an additive
strategy of the same bias, as in the
[binary reduction](BINARY-SUMS.md#reduction-to-a-bell-operator).
Concretely, expand the decoder sign in the Fourier basis of
the bits. In correlation with the shifted answer sign every
term missing a sender vanishes by no signalling, since that
sender's uniform shift is hidden. The full parity coefficient
in $[-1,1]$ is simulated by a random sign. Include each local
shift bit in the answer by addition modulo two.

Restrict the additive strategy to $x_i=a z_i$ for binary
$z_i$ with $\sum z_i$ even. To keep its original average bias,
first add a shared uniform tuple from the full promise and
subtract its known answer from one local output. Fix all coins for at
least this bias. Write $A_i^0,A_i^1$ for the two local sign
observables, dilated to reflections using private ancillas.
Put $T_i=(A_i^0+\mathrm i A_i^1)/2$. Expansion gives bias
$2\operatorname{Re}\langle\bigotimes T_i\rangle$ since the
even strings have target sign $(-1)^{\sum z_i/2}$.
With $L_i=|T_i|$, $R_i=|T_i^*|$, we have
$$
 L_i^2+R_i^2=I,\qquad
 B\le 2\sqrt{p_0q_0},\quad
 p_0=\langle\bigotimes L_i\rangle,\qquad
 q_0=\langle\bigotimes R_i\rangle.                                \tag{4}
$$
The inequality is Cauchy--Schwarz for the polar decomposition
of $\bigotimes T_i$ on a purification.

For overlap use the projections onto the two output bits as
$L_i,R_i$, again after dilation. Then
$F\le(\sqrt{p_0}+\sqrt{q_0})^2/2$ by positivity. In both
tasks the local positive contractions commute because
$R_i=\sqrt{I-L_i^2}$. On their joint eigenvalues $u_i,v_i$
let $P=\prod_i u_i$, $Q=\prod_i v_i$. Pointwise $P+Q\le1$
by Cauchy--Schwarz on two sites. Thus $W\le p_0+q_0\le1$,
and $W\to1$ forces $p_0,q_0\to1/2$. This is the only form of
the two scores used below.

## A variance inequality

For any family of independent quantum sources choose
nonnegative weights $w_i$ on the laboratories summing to one.
Include private ancillas as singleton sources. Suppose each
source misses weight at least $\gamma$. For local binary
measurement results $X_i$, put $Y=\sum_i w_i X_i$,
$\mu=\mathbb E Y$. At fixed classical coins,
$$
                    \operatorname{Var}Y\le(1-\gamma)\mu(1-\mu).   \tag{5}
$$
Purify each source separately and dilate each measurement
to a local projection, denoted by the same symbol. Let
$\psi$ be the product of the pure sources. The centered
vectors $(X_i-\mathbb EX_i)\psi$ are orthogonal to $\psi$.
Decompose the full space by the sets of factors perpendicular
to their initial lines. On every nonempty component, only
laboratories that receive all changed factors can contribute.
Their total weight is at most $1-\gamma$. Apply weighted
Cauchy--Schwarz on each component of the weighted sum of the
centered vectors and add. This gives
$\operatorname{Var}Y\le(1-\gamma)\sum_i w_i\operatorname{Var}X_i$.
Concavity gives (5). Thus
$$
 \gamma\mu(1-\mu)\le\mathbb E[Y(1-Y)]
                      \le\tfrac14\Pr(\text{votes disagree}).      \tag{6}
$$
In particular perfect extraction is impossible at every
finite $n$. Uniform weights give $\gamma\ge1/n$ for proper
sources, forbidding zero disagreement with $\mu=1/2$.
The [source bound](ROBUST-SUMS.md#a-bound-from-which-laboratories-a-source-can-reach)
gives $F\le1-1/n$.

## A separator with a starting profile

Take a product of $l$ finite probability spaces. Let
$p,q\in[0,1]$ be functions on this product with $p+q\le1$.
For each coordinate $i$, suppose there are lower approximations
$p_i\le p$, $q_i\le q$ with values in $[0,1]$ such that
$$
               p_i(z)+q_i(z')\le1
$$
whenever $z,z'$ agree outside $i$. Put $d_i=p-p_i+q-q_i$.
For indicators and $d_i=0$, this says the sets have Hamming
distance at least two. We allow both fractional values and
small errors in separation.

For $b>0$ let $G(t,y)$ be the distribution function in $y$
of the sum of two independent variables, one with logistic
distribution function $(1+e^{-4b y})^{-1}$ and one normal
with mean zero and variance $t/4$, $0\le t\le1$. Define the
density at the quantile by
$$
 J(t,v)=G_y(t,G^{-1}(t,v)),\qquad J(t,0)=J(t,1)=0 .
$$
Here the inverse is in the second argument. The profile
evolves by
$$
 J(0,v)=4bv(1-v),\qquad J_t=J^2 J_{vv}/8.                         \tag{7}
$$
Indeed $G_t=G_{yy}/8$ by the Gaussian heat equation.
Differentiate at a fixed quantile, using
$J_v=G_{yy}/G_y$ at its location. This gives (7).

The derivatives used below are bounded and continuous on
the closed rectangle for fixed $b$. For example near the
left endpoint write $r=e^{4by}$ and
$G(t,y)=\mathbb E[rZ/(1+rZ)]$, with
$Z=\exp(-2b\sqrt t\,N)$ for standard normal $N$.
All derivatives in $r$ extend continuously to $r=0$ by
the uniform moment bounds, and $G_r$ there is
$\mathbb E Z>0$. In these coordinates $G_y=4br G_r$.
This gives the endpoint regularity in $v$, uniformly in $t$.
Reflect for the other endpoint. Equation (7) gives the
continuous time derivative, including at $t=0$ by the
right derivative of the Gaussian convolution.

**Lemma.** Suppose
$$
  1-p-q\ge J(0,p)/\sqrt l-\epsilon
$$
pointwise for a nonnegative error function $\epsilon$. Then
$$
  1-\mathbb E(p+q)\ \ge\
  \frac{J(1,\mathbb E p)-O_b(1)\sum_i\mathbb E d_i-o_b(1)}{\sqrt l}
                  -\mathbb E\epsilon .                                   \tag{8}
$$
Fix $b$ before letting $l$ grow. The small term tends to zero uniformly over the product and
functions as $l$ grows.

Average out one coordinate at a time. After $j$ steps use
the profile $f=J(t,\cdot)/\sqrt l$ with $t=j/l$. At fixed
values of the other unaveraged coordinates, write $x,y$
for the current conditional averages of $p,q$, and $e$
for that of $d_i$ at the next coordinate. Write $u$ for
the largest conditional average of $p_i$ across values of
that coordinate. Independence allows the same averaging at
every value. Thus
$$
 x\le u+e,\qquad 1-x-y\ge u-x-e,\qquad 1-x-y\ge f(x)-E,
$$
where $E$ is the error so far. The first two inequalities
use the lower approximations and their separation.

Let $L=\sup|J_v|$. For large $l$, $L/\sqrt l\le1/2$.
Solve $s+f(s)=u$ uniquely, and take the line $g$ through
the chord of $f$ on $[s,u]$, using the tangent in case of
equality. The profile is concave in $v$. Indeed the logistic
density is log-concave and Gaussian convolution preserves
log-concavity, so $J_v$, the logarithmic derivative of that
density after convolution, is decreasing. For a direct
verification at $t>0$, write the convolved density as
$\int h(y-z)k(z)\,dz$ with logistic density $h$ and Gaussian
density $k$. Its logarithmic second derivative is the
covariance of $(\log h)'(y-z)$ and $(\log k)'(z)$ under
the normalized integrand, by integration by parts. These are
oppositely monotone in $z$.

We have
$$
              1-x-y\ge g(x)-E-4Le/\sqrt l .
$$
On the chord this uses concavity. For $x>u$ the difference
$g-f$ is at most $2Le/\sqrt l$ by the slope bounds. For
$x<s$ either $u-x-e\ge g(x)$ or
$e>(1+g')(s-x)\ge(s-x)/2$. In the latter case use the
same slope bounds at $s$.

Averaging over the next coordinate gives $g(v)$ for
$v=\mathbb E_i x$. Outside the chord interval $g(v)\ge f(v)$
and $J$ decreases in time by (7). Inside, the shortfall
from $f(v)$ is at most
$$
 \frac{\sup_{[s,u]} |J_{vv}(t,\cdot)|}{8\sqrt l}(u-s)^2
     =\frac{-J_{vv}(t,v)J(t,v)^2+o_b(1)}{8l^{3/2}} .
$$
This is the linear interpolation bound, using $u-s=f(s)$
and uniform continuity. Thus (7) gives
$g(v)\ge J(t+1/l,v)/\sqrt l-o_b(l^{-3/2})$ uniformly.
The old errors are simply averaged. Summing the new errors
over all $l$ coordinates proves (8).

At a balanced mean the final profile has value
$$
               J(1,1/2)=b\,\mathbb E\operatorname{sech}^2(bN)=K(b).
$$
As $b\to\infty$, the logistic distribution concentrates at
zero. The quantile densities converge at every interior
$v$ to $2\phi(\Phi^{-1}(v))$, where $\phi,\Phi$ are the
standard normal density and distribution function. This
follows by convolution with the fixed Gaussian, convergence
of quantiles and the bounded derivative of the Gaussian
density. In particular $K(b)\to\kappa$.
For disjoint indicators of sets at Hamming distance at least
two the starting profile is zero at both possible values.
Thus if $\Pr(A)\to v\in(0,1)$ then
$$
   \liminf\sqrt l\,(1-\Pr(A)-\Pr(B))\ge2\phi(\Phi^{-1}(v)).
$$
The same leading constant holds if the expected number of
marked coordinates $\sum_i\mathbb E d_i$ tends to zero.

## Why the product scores cannot do better

Fix classical coins for the score under study. Pass to a
subsequence with $\sqrt l(1-W)$ bounded, as any subsequence
violating (2) would have this property.

**Dephase the large generalized GHZ states.** Replace the label
of each designated state by a
classical variable of law $p_x$. Denote the resulting state
by $\sigma$. All marginals through $\lfloor3n/4\rfloor$
laboratories are unchanged since tracing even one share of a
generalized GHZ state removes its off-diagonal terms. For a
product of positive contractions, use
$L_i=(I+(2L_i-I))/2$ and expand over subsets. Each signed
factor has norm at most one, so the change in either product
mean is at most
$$
                  2^{1-n}\sum_{j>3n/4}\binom nj=\exp(-\Omega(n)).
$$
Assign each dephased label to a laboratory it misses among
the $l$ specified ones. Bundle all labels assigned to the same
laboratory into one variable. The resulting $z_1,\ldots,z_l$
are independent, with empty bundles constant. Conditional on
$z$, the remaining sources obey the weighted omission bound
since dephased factors become local ancillas.

Sample $z$ as an external mixture label, then measure the
commuting pairs on the corresponding conditional state.
The tests need not commute with the label basis. Write
$$
 p(z)=\mathbb E[P\mid z],\quad q(z)=\mathbb E[Q\mid z],\quad
 \delta=1-\mathbb E(p+q)\le1-W+\exp(-\Omega(n)).
$$
Then $\mathbb E p,\mathbb E q\to1/2$.

**Account for each omitted laboratory.** Write
$u_i,v_i$ for the eigenvalues in (4) and set
$$
 p_i(z)=\min(p(z),\mathbb E[u_i^2\mid z]),\qquad
 q_i(z)=\min(q(z),\mathbb E[v_i^2\mid z])
$$
for the $l$ specified laboratories. These functions obey
the separation assumption since the local conditional
expectations are unchanged by varying $z_i$ alone. The
total expected correction is small,
$$
 \sum_i\mathbb E d_i
 \le\sum_i\mathbb E[P(1-u_i)+Q(1-v_i)]
 \le\mathbb E[-P\log P-Q\log Q]=o(1).
$$
Indeed $P u_i\le u_i^2$ and similarly for $Q$. Use
$1-u\le-\log u$ with the continuous convention at zero.
Finally $PQ\le2^{-n}$ while $P+Q\to1$ in probability, so
the bounded expression on the right tends to zero in mean.

**Start the profile.** Pass to a subsequence where
$\gamma\sqrt l\to c\in[0,\infty]$. First take $c>0$ and
fix $0<b<b'<c$. For large $l$ there are weights such that
every remaining source, including singletons, misses weight at least
$\eta=b'/\sqrt l$, and each laboratory has weight at most
$\eta+1/n$. Indeed start with maximizing weights, truncate
each at $\eta$ and distribute the surplus uniformly. An
omitted set containing a truncated weight still has enough
on that point alone.

Given the eigenvalues let each laboratory vote one with
probability $v_i^2$, using independent local coins. Write
$Y$ for the weighted fraction of ones and
$\mu(z)=\mathbb E[Y\mid z]$. Put $w=\sum_i w_i v_i^2$ and
$M=1/(2\max_i w_i)$. Weighted arithmetic and geometric means
give $Q\le w^M$ and $P\le(1-w)^M$. Thus
$q(z)\le\mu(z)\le1-p(z)$. For $M\ge8$,
$$
       P+Q\le (1-2w)^2+2(3/4)^M.
$$
The middle half of the interval is immediate. For $w\le1/4$
use $(1-w)^4\le1-2w$ by convexity, and reflect for $w\ge3/4$.
By (6) and conditional concavity,
$$
 4\eta\mu(z)(1-\mu(z))\le4\mathbb E[Y(1-Y)\mid z]
                \le1-p(z)-q(z)+2(3/4)^M .
$$
Since $1-p(z)-\mu(z)\le1-p(z)-q(z)$ and the quadratic has
Lipschitz constant one, this implies pointwise
$$
 1-p-q\ge\frac{4\eta}{1+4\eta}p(1-p)-2(3/4)^M
          \ge\frac{4b}{\sqrt l}p(1-p)-o(l^{-1/2}) .
$$
Here $M$ grows at least as a constant times $\sqrt l$.
Apply (8) with the logistic parameter $b$. Since
$\mathbb E p\to1/2$, this gives
$\liminf\sqrt l(1-W)\ge K(b)$. Let $b$ increase to $c$.
The function is increasing by the change of variable
$s=bN$ under the integral, and continuous for positive $b$.

For $c=0$ suppose $1-W=O(\gamma)$ along the subsequence
under study. Use the same truncation at $\eta=\gamma$.
Then $M\ge1/(4\gamma)$ since $\gamma\ge1/n$. The pointwise
bound gives $1-p-q\ge4\gamma p(1-p)/(1+4\gamma)-o(\gamma)$.
In (8)
take the initial error to be $4b p(1-p)/\sqrt l$ for any
fixed $b>0$. Since $\sqrt l\,\delta\to0$, this gives
$4b\,\mathbb E[p(1-p)]\ge K(b)-o(1)$. Let $b\downarrow0$
to get $\mathbb E[p(1-p)]\to1/4$. Averaging the pointwise
bound yields $1-W\ge(1-o(1))\gamma$. The exponentially small
dephasing error is negligible even here. This finishes (2).

## How few marginals suffice?

The replacement argument allows more than dephasing. Replace
selected sources independently by finite classical mixtures of
products of quantum sources within their original participants.
Every replaced source must miss at least one of the $l$
specified laboratories. Calculate $\gamma$ with all possible
conditional source sets and the unreplaced sources. Use
the true maximum, including singletons. If the original and
replacement resource states $\rho,\sigma$ have **equal marginals
on every $d$ laboratories** where $d/\sqrt n\to\infty$, the
same bound (2) holds. Here and below marginals are compared
at fixed shared coins.

For example, a superposition of branches, each factoring into
smaller sources, may have orthogonal local supports for the
different branches at more than $d$ laboratories. Delete the
coherence. The same replacement works simultaneously for
any number of such sources. Another example is a source with
every $d$-laboratory marginal maximally mixed. Replace it by
independent local noise.

Here is a proof using the Chebyshev polynomial for approximating
a conjunction. The important point is to control its error
relative to the loss $1-P-Q$, which can itself be small.
With $j=\lfloor(d-2)/2\rfloor$ put
$$
 H(k)=\frac{(n-k)(n-k-1)}{n(n-1)}
 \left(\frac{T_j(1+2(1-k)/(n-1))}{T_j(1+2/(n-1))}\right)^2 .
$$
Here $T_j(\cos t)=\cos(jt)$ and $T_j(\cosh t)=\cosh(jt)$.
Thus $H(0)=1$. For $1\le k\le n$ integral it lies between
zero and the prefactor times
$\eta=T_j(1+2/(n-1))^{-2}=o(1)$ since $j/\sqrt n\to\infty$.

For fixed eigenvalues, make independent Bernoulli trials
with success probabilities $u_i$. Let $\widetilde P$ be
the conditional expectation of $H(k)$ where $k$ counts
failures. It is a polynomial in the $u_i$ with each monomial
using at most $d$ sites, by expanding moments of the indicators.
Therefore its expectation is identical on $\rho$ and $\sigma$.
Moreover
$$
 0\le\widetilde P-P
   \le\eta\min\left(1-P,\frac{\sum_{i\ne j}u_i u_j}{n(n-1)}\right)
   \le\eta(1-P-Q+2^{-n/2}).
$$
The prefactor is the fraction of distinct pairs with two
successes. Its expectation is at most $\sum_i u_i^2/n\le1-Q$,
and $\min(P,Q)\le2^{-n/2}$. Repeat for $Q$. Consequently
$$
 (1-2\eta)\mathbb E_\sigma(1-P-Q)
    \le \mathbb E_\rho(1-P-Q)+2\eta\,2^{-n/2}.
$$
Both individual means still tend to one half along a
sequence of high scores. The proof from the independent
mixture labels applies without changing the leading bound.

For approximate agreement, still with $d\le n$ and
$d/\sqrt n\to\infty$, it suffices that for $U$ a uniform
set of $d$ laboratories,
$$
  11^d\mathbb E_U\|\rho_U-\sigma_U\|_1=o(\min(\gamma,l^{-1/2})).
$$
Indeed in powers of $k/n$ the sum of absolute coefficients of
$H$ is at most $11^d$. The prefactor has coefficient sum
at most five for $n\ge3$, the affine Chebyshev argument at
most five, and the recursion $T_{j+1}=2tT_j-T_{j-1}$ then
gives $11^j$ for the composed polynomial before squaring.
The $r$th moment of $k/n$ is the probability of failure at
all of $r$ uniform draws with replacement, reusing the same
result on repeated draws. Conditional on the number of distinct
sites they form a uniform subset. For $r\le d$ average trace
distance on that subset is bounded by the average on $U$
by partial trace. Alternatively the earlier product expansion
works with no exponential factor for a subset formed by
independent fair bits at all sites.

## More sources at no leading cost

The weighted bound (2) survives two useful additions. In this
section take the same $l$ and compute $\gamma$ **before** adding
the new sources. The first kind includes every graph state
on a proper subset when $l=n$, with no degree or local
dimension constraint. The second includes qubit Dicke states
and allows a source even on all $n$ laboratories.

**Theorem.** Add any finite number of independent sources
of the following kinds, in any combination.

* Stabilizer states over finite abelian groups, or generalized
  GHZ states, each missing at least one of the $l$ specified
  laboratories.
* States whose mean squared pair correlation satisfies

$$
       1-\frac1{n^2}\sum_{i,j=1}^n c_{ij}^2\ge\zeta,\qquad
                            \zeta\sqrt l\to\infty .               \tag{9}
$$

Here $c_{ij}=0$ unless both $i,j$ participate. Among
participants take $c_{ii}=1$ and for $i\ne j$ take the
geometric mean maximal correlation of the two shares,
defined below. Use one lower bound $\zeta$ for all sources
of this kind.

Then (2) holds unchanged. The local strategies are arbitrary
quantum channels or measurements, including operations joint
across sources at a laboratory. There is no postselection.
Classical mixtures of allowed preparations are permitted.
All bounds are uniform in the coins. The asymptotic error
can depend on the rate in (9), and is uniform in the number
and dimensions of the sources.

### Orthogonal components in the variance bound

In (5), a pure source factor can be split into its initial
line and any orthogonal decomposition of the perpendicular
space. Give each new component the set of laboratories that
can reach it by applying a local operator to the initial
vector. In (5) one can use these sets instead of the whole
source set. Indeed expand a local operator as a sum of products
over the incident sources. On each joint orthogonal component
a contributing laboratory must belong to every set for a
changed factor. The same weighted Cauchy--Schwarz applies.

### Removing widely shared stabilizer labels

Use the [finite abelian stabilizer formalism](https://arxiv.org/abs/1210.3637).
See also [Bravyi, Fattal and Gottesman](https://arxiv.org/abs/quant-ph/0504208)
for exact extraction from qubit stabilizer states. Here the
aim is to replace a source by a mixture with the same small
marginals. Its conditional states can still be entangled.

At laboratory $i$ index the local basis by a finite abelian
group $A_i$, allowing several systems to be grouped together.
The Weyl operators
$$
             W_{a,\chi}|x\rangle=\chi(x)|x+a\rangle
$$
form a matrix basis by character orthogonality, with labels
$V_i=A_i\oplus\widehat A_i$. Products add labels up to phase.
On $V=\bigoplus_i V_i$ write
$W_v W_w=\omega(v,w)W_w W_v$. The pairing is alternating and
nondegenerate, since on one factor it is
$\chi(b)/\eta(a)$ for $v=(a,\chi)$ and $w=(b,\eta)$.
A pure stabilizer state $\psi$ is a joint eigenvector
for the labels of a subgroup $L=L^\perp$. A normalized
stabilizer code projector is a mixture of these states.
Indeed extend any isotropic subgroup one commuting label at
a time to a maximal one, necessarily equal to its orthogonal
complement. Diagonalize on the given eigenspace. A mixture
can always be fixed for the upper bound.

The vectors $W_v\psi$ up to phase form an orthonormal basis
indexed by $V/L$. Two labels in distinct cosets give different
eigenvalues for some $W_a$ with $a\in L$, and
$|V/L|=|V|^{1/2}=\prod_i |A_i|$ by finite duality.
For $c\ne0$ in $V/L$ put
$$
                     E(c)=\{i:c\cap V_i\ne\varnothing\}.
$$
These are precisely the sets for the orthogonal components
in the variance bound.

**Lemma.** For any integer $d\ge1$ there is a finite mixture
of pure stabilizer states with the same marginals on at most
$d$ laboratories as $\psi$. The states have a common final
label group, with $|E(c)|\le d$ for every nonzero final coset.

If $|E(c)|>d$, choose a local representative $r$ at $i\in E(c)$
and put $P=W_r$. At every $j\in E(c)$ there is a rephased
local representative $P_j$ with $P_j\psi=P\psi$. Since
different sites commute, $P_j^k\psi=P^k\psi$ for every
nonnegative $k$. By polynomial interpolation on the union
of the spectra, the spectral projections for each eigenvalue
give identical vectors on $\psi$ at all these sites.
Remove the coherence between eigenvalues. Every marginal
on at most $d$ laboratories is unchanged, since it traces out
some $j\in E(c)$ with orthogonal supports for those branches.

All nonzero branches have the same new stabilizer label group
$$
                   L'=(L\cap r^\perp)+\langle r\rangle .
$$
Indeed it is isotropic and its operators have the branches
as eigenvectors. If $m$ is the order of $r+L$, then
$\omega(\cdot,r)$ on $L$ has order $m$ since $L=L^\perp$.
Taking its kernel divides the size by $m$, and adjoining
$r$ multiplies it by $m$ as every multiple of $r$ is
orthogonal to $r$. Hence $L'=L'^\perp$, also for composite
local dimensions.

Every old local stabilizer label stays in $L'$. To check
commutation with $r$ at any one site, use a representative of
the same coset at a different site. Moreover $L'\cap V_i$
has acquired $r\notin L$. Thus $\prod_j|L\cap V_j|$ grows
strictly. The process stops after finitely many steps.
The sequence of coset choices can be fixed independently of
the outcomes. Linearity preserves all the claimed marginals
throughout, proving the lemma.

Use $d=\lfloor3n/4\rfloor$. Assign the entire sequence of
outcomes from a source to a laboratory missed by the original
source among the $l$ specified ones. These labels are
independent across sources. Conditional on them use the
final sets $E(c)$, each missing at least a quarter of the
uniform weight. For generalized GHZ sources of size above
$d$ dephase as before. The smaller ones already miss this
much weight. In every case the two product expectations
change by at most the exponentially small error of the
subset expansion, independent of the number of sources.

### A bound from pair correlations

For this part use the geometric mean maximal correlation of
[George and Tomamichel](https://arxiv.org/abs/2505.15281).
On the support of a local state $\tau$ use the real inner
product on Hermitian matrices
$$
       (A,B)_\tau=\operatorname{tr}(\sqrt\tau A\sqrt\tau B).
$$
For a bipartite state $\nu$ with marginals $\tau,\sigma$,
$c_{ij}$ is the supremum of
$|\operatorname{tr}\nu(A\otimes B)|$ over centered Hermitian
operators of unit norm for these inner products. Centered
means orthogonal to the identity. Use zero if either centered
space is zero.

For completeness $c_{ij}\le1$. In the trace above replace
$A$ by $\tau^z A\tau^{-z}$ and $B$ by $\sigma^{-z}B\sigma^z$.
On $\operatorname{Re}z=-1/4$ write the new operators as $X,Y$.
Cauchy--Schwarz gives a squared bound
$\operatorname{tr}(\tau XX^*)\operatorname{tr}(\sigma Y^*Y)=1$.
On the opposite boundary use $X^*X,YY^*$ instead. The
three-lines theorem for the bounded analytic function gives
the assertion at zero.

For a source on $E$ put
$$
              \theta_E(w)=\left(\sum_{i,j} w_i w_j c_{ij}^2\right)^{1/2}.
$$
In the variance estimate one may replace the weight of $E$
by $\theta_E(w)$ for any number of independent sources.
Here each source uses its own coefficients.

To prove this, expand any centered local Hermitian operator in a
tensor product of orthonormal Hermitian bases beginning with
the identity for each local marginal. Compress to the marginal
supports first. Index a term by the nonempty set $U$ of factors
with a nonidentity basis element. Let $a_{i,U}$ be the Euclidean
norm of its coefficient array, zero if laboratory $i$ lacks a
factor in $U$. We have
$$
                   \sum_U a_{i,U}^2\le\operatorname{Var}X_i
$$
because $(A,A)_\tau\le\operatorname{tr}(\tau A^2)$ by the
arithmetic and geometric mean inequality in an eigenbasis.
Compression only decreases this second moment. For $i\ne j$
different sets $U$ have zero cross expectation. At a common
$U$ the cross expectation is bounded in modulus by
$$
       a_{i,U}a_{j,U}\prod_{f\in U} c_{ij}^{(f)},
$$
since the matrix of the bilinear form is a tensor product
of real matrices of norms $c_{ij}^{(f)}$. The coefficient
arrays are real since the bases are Hermitian.

Choose any $f\in U$ and bound the other coefficients by one.
Including the diagonal terms $w_i^2a_{i,U}^2$ we obtain at
most
$$
  \sum_{i,j\in E_f} w_i w_j c_{ij}^{(f)} a_{i,U}a_{j,U}
       \le\theta_{E_f}(w)\sum_i w_i a_{i,U}^2
$$
by Cauchy--Schwarz on pairs. Indeed split the summand
into $\sqrt{w_i w_j}c_{ij}^{(f)}$ and
$\sqrt{w_i w_j}a_{i,U}a_{j,U}$. The unused diagonal variance is charged
at rate $\max_i w_i$ since singletons are included. This
proves (5) with $1-\gamma$ replaced by the maximum of the
bounds $\theta_E(w)$ and singleton weights. Ordinary sources can use
$c_{ij}=1$ within the source.

The two refinements combine. Let $\psi_0$ be the product
of the stabilizer vectors, $(\psi_K)$ the product coset
basis and $\rho$ the remaining state. Put
$$
       M_{i,K}=\langle\psi_K|(X_i-\mathbb E X_i)|\psi_0\rangle,
       \qquad \sum_K\operatorname{tr}(\rho M_{i,K}^*M_{i,K})
                                      =\operatorname{Var}X_i .
$$
Each $M_{i,K}$ acts locally on the remaining factors.
For $K\ne0$ use weighted Cauchy--Schwarz on the contributing
laboratories as above. For $K=0$ the operators are Hermitian
and centered, so the pair estimate applies. Orthogonality
adds the second moments.

For example let a source give one qubit to each of $r$
laboratories in the equal superposition of the strings of
weight $k$, $0<k<r$. These are the Dicke states, including
the W states at $k=1$. For $i\ne j$ within the source,
$$
                    c_{ij}=\frac{\sqrt{k(r-k)}}{r-1}.
$$
Indeed the one-site probabilities are $1-k/r,k/r$. The
centered diagonal direction has correlation $-1/(r-1)$ by
the constant total. The only off-diagonal pair entries are
between $01,10$, both $k(r-k)/(r(r-1))$. Thus the Pauli
$X,Y$ directions have zero cross term and equal correlations
$2k(r-k)/(r(r-1))$ before normalization. Their squared local
norms are $2\sqrt{k(r-k)}/r$. The three directions are
orthogonal and give the formula since $\sqrt{k(r-k)}\ge1$.
For $r\ge4$ the coefficient is at most
$2/3$. Smaller sources miss all but three laboratories, so
(9) holds uniformly as $n$ grows. Any number of these states
can be supplied even on all $n$ laboratories.

### Keeping the leading constant

Put $\zeta_0=\min(1/4,\zeta)$, using $1/4$ alone when there
are no sources of the second kind. Then
$\zeta_0\sqrt l\to\infty$. In the proof of (2), choose weights
for the original sources as before, including the truncation
at $\eta$. Mix in a fraction
$\lambda=(\zeta_0\sqrt l)^{-1/4}$ of uniform weights. All
original omissions are still at least $(1-\lambda)\eta$.
All new coset sets and small generalized GHZ sources miss
at least $\lambda/4$. For a source satisfying (9), the
new weights $w_i\ge\lambda/n$ give
$$
   1-\theta_E(w)\ge\tfrac12(1-\theta_E(w)^2)
      =\tfrac12\sum_{i,j}w_iw_j(1-c_{ij}^2)
      \ge\tfrac12\lambda^2\zeta .
$$
Both new gaps times $\sqrt l$ tend to infinity.
The largest individual weight does not increase. Thus (6) holds with
$(1-\lambda)\eta$ in place of $\eta$. In the case $c>0$
the strict margin $b<b'$ absorbs this change. For $c=0$
the final bound loses just a factor tending to one. This
proves the theorem.

The marginal comparison above also applies with stabilizer
factors inside the conditional products. Compute $\gamma$
omitting the allowed additional factors in every branch. Then
use the original comparison first and then the subset
expansion with threshold $\lfloor3n/4\rfloor$ on its output.
Bundle every new label with its original mixture label and
assign it to a laboratory missed by that whole original source.
This allows the new outcome law to depend on the original label.

## Preparation circuits and random states

The variance argument uses only which initial factors can
affect a laboratory's output. A source can itself be prepared
by a circuit from independent factors. In calculating $\gamma$
we may replace that source set by the sets of laboratories in
the forward cones of those factors. It suffices that pulling
a local observable back through the circuit gives identity
on every initial factor outside its backward cone. The proof
of (5) then applies verbatim to these pulled-back projections
on a unitary dilation. No use of the preparation circuit is
allowed after the inputs arrive.

For instance, a depth-$D$ circuit of disjoint two-system gates
in each layer starting from single systems gives sets of size
at most $2^D$. For a graph state prepared from $|+\rangle$
by controlled sign gates, the closed neighborhoods suffice.
The gates commute, so in pulling back an observable on a
vertex one can first cancel every gate avoiding it. Thus
adding any number of bounded-degree graph states cannot improve
(1), even if they reach all $n$ laboratories. If a laboratory
holds several vertices, cancel the gates missing that entire
set. Each vertex can still reach only the laboratories of
its closed neighborhood.

At the other extreme, even polynomially many independent
Haar-random pure states on $n-1$ qubits cannot improve (1),
with probability tending to one over their choice. Take
$d=\lfloor n^{2/3}\rfloor$ and replace these states by local
noise. For a Haar state on dimensions $a,b$ with reduced
state $\omega$ on the first factor,
$$
 \mathbb E\operatorname{tr}\omega^2=\frac{a+b}{ab+1},\qquad
 \mathbb E\|\omega-I/a\|_1\le\sqrt{a/b}.
$$
Indeed the two-copy mean is the normalized symmetric projection
by unitary invariance. Taking the trace against the swap on
the first factor gives the formula, then use Cauchy--Schwarz.
Here $a\le2^d$ and $b\ge2^{n-1-d}$. Trace distances add as
an upper bound on the error of tensor products. Averaging
and using Markov's inequality gives the approximate condition
above with exponentially small error. This permits the local
strategies to be chosen after seeing the states.

In fact **on these random states alone** one has
$F\le1/2+\exp(-\Omega(n))$ and $B\le\exp(-\Omega(n))$
with probability tending to one. Take one fixed subset of
$\lfloor n/4\rfloor$ laboratories, where the joint marginal
is exponentially close to a product by the same argument.
For $F$ restrict to a pair in that subset. The all-zero
and all-one probabilities are at most the corresponding
product probabilities there up to exponentially small error.
The sum of the square roots of those two product probabilities
is at most one by Cauchy--Schwarz. For $B$ bound each product
in (4) by its restriction to the whole subset. On a product
input each site contributes at most $1/\sqrt2$ to the
geometric mean of the two expectations since $L_i^2+R_i^2=I$.
This proves the claim.

## Other targets

For other targets use (8) at an unbalanced mean. Suppose
$F$ tests a superposition of $|0^n\rangle$ and $|1^n\rangle$
with fixed squared weights $v,1-v$. In the regime
$\gamma\sqrt l\to\infty$ and bounded scaled loss, the
consensus means tend to $v,1-v$ by Cauchy--Schwarz and
$F\to1$. Thus letting $b\to\infty$ gives
$\liminf\sqrt l(1-F)\ge2\phi(\Phi^{-1}(v))$. Grouping the
levels of a $d$-level GHZ target into two classes gives
this bound for $v=\lfloor d/2\rfloor/d$. These are converse
bounds only.

## Evidence

[Finite tests](../checks/majority_check.py) retain the entire
residual label in the voting construction through twelve
laboratories. They also test (3) on every promised input
through six laboratories, evaluate the Gaussian equation by
numerical integration and compare the Chebyshev bounds at
all integral arguments for five choices of the parameters.
The [source tests](../checks/voting_sources_check.py) check
the dephasing argument on all graphs on three to five vertices,
two copies grouped by laboratory and several examples at
composite dimensions. They compare the Dicke coefficients
through thirteen qubits with direct calculation and optimize
variance ratios for fifteen finite networks. The asymptotic
estimates have written proofs.