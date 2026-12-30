# Exact gates with countable messages and the cost of precision

Two laboratories receive a qubit each. They have to apply a joint
unitary and return a qubit each. They may share an arbitrary state
prepared before the inputs arrive. Both send their classical messages
before either receives. The causal restriction stays fixed throughout.

Three different resources matter.

* The **shared size** is the number of qubits to hold one share of a
  pure resource after local compression. This is the ceiling of
  the base-two logarithm of its Schmidt rank.
* The **entropy of entanglement** is the entropy of one reduced
  state. It can be finite even at infinite rank.
* The **message length** can be charged in the worst case or on
  average, using prefix codes.

With [all resources finite](ALGEBRAIC.md), the controlled phase
$C_z=\operatorname{diag}(1,1,1,z)$, $|z|=1$, works exactly when $z$
is algebraic. The necessity is due to
[Folkertsma, Grinko, Muuss and Speelman](https://arxiv.org/abs/2609.40228).
It is natural to ask what happens when the laboratory can use as
many levels as it needs, or the gate may have a small error.

**Results.** Use diamond norm for error without the factor $1/2$.
Let $D_\epsilon(U)$ be the minimum shared Schmidt rank for error at
most $\epsilon$ with a classical exchange.

* With countable labels and a shared unit vector on separable
  Hilbert spaces, every two-qubit gate has an **exact** protocol
  with entropy at most 24 bits and expected length at most 24 bits
  in each direction. This bounds the state initially distributed.
  The individual messages can be arbitrarily long.
* With finite resources, every two-qubit gate has a protocol using
  at most $3\log_2\log_2(1/\epsilon)+O(1)$ shared qubits per
  laboratory and as many bits per message in the worst case.
  The same entropy and expected length bounds hold. For $C_z$
  the three can be replaced by one.
* For Haar-almost every fixed two-qubit gate and for arc-almost
  every $C_z$, even unrestricted countable classical messages
  require
  $$
          \log_2 D_\epsilon(U)
          \ \ge\ \tfrac14\log_2\log_2(1/\epsilon)-O(1).
  $$
  Thus the order is sharp. The constants in the leading term
  are bounds. The lower bound works in all fixed local dimensions
  greater than one with equal local input and output dimensions.

The lower bound also accounts for simultaneous **quantum and classical**
messages. If $q$ qubits hold each share and each side sends at most
$v$ qubits and $s$ bits in the worst case, almost every gate requires
$$
       2q+2v+\min(s,2q)\ge\log_2\log_2(1/\epsilon)-O(1).
$$
Thus the same order holds for shared size plus the larger quantum
message length, even with free classical side messages. We obtain
no shared-size lower bound with free unlimited quantum messages.

For comparison [Gonzales and Chitambar](https://arxiv.org/abs/1810.00994)
give an $O(\log(1/\epsilon))$ Bell-pair protocol for two qubits.
We use a general pure state. [Clark, Connor, Jaksch and Popescu](https://arxiv.org/abs/1004.0865)
study instantaneous measurements with finite average consumption
from an initially infinite supply.

## One rotation and one fair correction bit

Use $m\ge2$ laboratories and $P=\bigotimes_j P_j$, a product of
Hermitian unitaries. Each laboratory broadcasts its label once.
We want $e^{\mathrm i\theta P}$. Up to an overall phase and changing
the sign of one $P_j$, take the angle acute. Put
$c=\cos\theta$, $s=\sin\theta$ and $\lambda=c^2$.

Suppose a binary function $M$ on tuples of labels and a product
law $p=\prod p_j$ have the following property. On **every line**,
varying just label $a_j$ with distribution $p_j$ and fixing all
others, $M$ has mean $\lambda$. Put
$$
       X(a)=\sqrt{p(a)},\qquad
       Y(a)=(M(a)-\lambda)X(a)/(cs).
$$
Both arrays are real unit vectors, using the variance
$\lambda(1-\lambda)$ for the second. The first is a product of
$x_j=\sqrt{p_j}$. Contracting $Y$ with any one $x_j$ gives zero,
so $Y$ lies in the tensor product of their orthogonal complements.

Share $(X+\mathrm iY)/\sqrt2$. Locally apply $P_j$ to the data
conditional on the resource being in $x_j^\perp$. Measure the
labels in the coordinate bases. The branch operator is
$$
 \frac{X(a)I+\mathrm iY(a)P}{\sqrt2}=
 \begin{cases}
   X(a)e^{\mathrm i\theta P}/(\sqrt2 c)& M(a)=1,\\
   -\mathrm i X(a)P e^{\mathrm i\theta P}/(\sqrt2 s)& M(a)=0 .
 \end{cases}
$$
This specifies the correction after broadcast. Under the **actual**
label law, $p(a)$ is multiplied by $1/(2\lambda)$ at ones and
$1/(2(1-\lambda))$ at zeros. Summing over one coordinate gives
half the remaining product law from each case separately. Thus the
correction bit is fair and **every proper subset of the laboratories
is ignorant of it**, even after pooling their records. This holds
on arbitrary inputs and also with an outside reference.

Each local state has diagonal $p_j$. Its entropy is at most that of
$p_j$ by concavity of $-x\log_2 x$ applied to its eigenvalues. The
argument works for countable labels in $\ell^2$, with sums of
nonnegative terms.

## A table with exact line averages

For $\lambda=1/2$ take one fair bit per party and use even parity.
For every angle we can first subtract $\pi/4$ if necessary, since
at least one of $|\cos 2\theta|$ and $|\sin 2\theta|$ is at most
$1/\sqrt2$. The removed rotation uses the parity protocol and
commutes with all corrections here. The remaining squared cosine
lies within $1/(2\sqrt2)$ of $1/2$, strictly inside $[1/7,6/7]$.

Use the following labels for any $\lambda\in[1/7,6/7]$. Choose
$L\ge4$ or $L=\infty$. At finite $L$ require $2^{L-1}H\lambda$
integral, where $H=25$ for $m=2$ and $H=4\cdot3^m$ for $m>2$.
Each label consists of two independent parts.

1. The index $i$ has mass $2^{-i}$ for $1\le i<L$. If $L$ is
   finite put the remaining mass $2^{1-L}$ at $L$.
2. A residue $u$ is uniform modulo $H$.

For each index tuple find an integer $N$ between zero and $H$,
with index-weighted average $H\lambda$ on every line.
Then set $M=1$ when $(\sum_j u_j\bmod H)<N$. Averaging over one
residue first gives $N/H$ as required.

On sequences indexed by $1\le i<L$ take the map
$$
      (Af)_i=f_i-2 f_{i-1}\quad(i<L),\qquad
      (Af)_L=-f_{L-1}\quad(L<\infty)
$$
with $f_0=0$. For bounded $f$ the weighted sum vanishes. The partial
sum through $k<L$ is $2^{-k} f_k$, tending to zero or cancelled by
the last term. Set
$$
              N=H\lambda\mathbf1 + A^{\otimes m} C .
$$
The second term has zero average on every line. For indices strictly
below $L$, choose $C_{\boldsymbol i}\in[-1/2,1/2]$ in increasing
order of the sum of indices to make each entry of $N$ integral.
Its coefficient is one, and all other terms have already been fixed.
Equivalently set $C=\operatorname{round}(B)-B$ for
$B_{\boldsymbol i}=H\lambda\prod_j (2^{i_j}-1)$, since
$(2^i-1)-2(2^{i-1}-1)=1$. With $L$ finite, on a line ending at
$L$ we have
$$
               N_L=2^{L-1}H\lambda-\sum_{i<L}2^{L-1-i}N_i .
$$
Induct on the number of coordinates at the last index. Every entry
is an integer. The absolute row sums of $A$ are at most three,
so $|N-H\lambda|\le 3^m/2$. For two sites this places the integers
strictly between $-1$ and $H+1$. For more sites the real bounds
already give $[0,H]$. If $\lambda$ is given by approximations,
an integer within $1/2+1/256$ of $B$ still works, avoiding the
need to decide ties exactly.

**Any rational probability.** Even if the grid condition fails
there is a finite table for $\lambda=a/b$ of size
$O_m(1+\log b)$ per party. Use the column $v$ and short relations
from [balanced binary matrices](ALGEBRAIC.md#balanced-binary-matrices)
and put those relations in the columns of $B$. Thus $B$ spans
$v^\perp$ and has absolute row sums at most four. With
$x=\mathbf1-be_0$, $H'=4\cdot4^m$, the tensor
$$
        H'\lambda(\mathbf1^{\otimes m}-x^{\otimes m})
$$
is integral by reduction modulo $b$. Write the missing term
$H'\lambda x^{\otimes m}$ in the tensor basis given by $B$,
and round its coefficients to the nearest integers. Adding the
rounded term preserves the mean $H'\lambda$ under $v/b$ on each
line. Entries stay within $4^m/2$ of $H'\lambda$. Use the same
residue test.

## The three costs

At finite $L$ round the central squared cosine to the nearest
grid value. It stays in $[1/7,6/7]$ since the change is at most
$2^{-L}/H$. The derivative of $\arccos\sqrt\lambda$ has magnitude
at most two there. The diamond error is at most $4\cdot2^{-L}/H$
since changing the angle by $t$ changes the unitary by at most
$|t|$ in operator norm and its channel by at most twice that.
Each local resource has dimension at most $2HL$, including the
optional extra rotation. The rounded gate itself works exactly.

Here are coding details for two qubits. The geometric index has
entropy two before collecting the tail and unary code length two
on average. A uniform residue modulo 25 admits seven words of
length four and eighteen of length five, of mean 4.72. With the
optional extra bit the entropy and expected length are both below
eight for one rotation.

For finite $L$ give the first two indices the words `0` and `10`.
Use `11` for the remaining quarter of cases. Conditional on that
tail, $i-2$ has the same geometric law with its tail collected.
Use one further bit to choose the shorter of unary length $i-2$
and fixed length $\lceil\log_2(L-2)\rceil$. The whole index now
has mean length at most $1/2+2/4+(2+3)/4=2.25$, still giving less
than eight bits per rotation including $4.72+1$. The maximum is
$\log_2 L+O(1)$.

By the [canonical decomposition](https://arxiv.org/pdf/quant-ph/0011050)
three commuting rotations about $XX,YY,ZZ$ in Pauli notation
suffice for an arbitrary two-qubit gate up to local unitaries.
All corrections can wait until after the exchange and before the
final local gates. For $C_z$ only the $ZZ$ rotation is needed.
Take $L=\lceil\log_2(3/\epsilon)\rceil+1$, add the errors and
multiply the dimensions. This proves the claimed upper bounds.

The same reasoning covers $r$ commuting rotations on $m$ parties
with local unitaries before and after. The exact protocol has
entropy and expected broadcast length $O(rm)$ per party. The finite
one needs $O(r(m+\log\log(r/\epsilon)))$ shared qubits and worst-case
bits. All diagonal gates on any fixed number of qubits are included
by expanding a list of phases in products of diagonal Pauli signs.

## Moving an approximate solution

Fix local dimensions $a,b$ at least two, and put $n=ab$. A
**local orbit** permits independent changes of input and output
bases in each laboratory. Use minimum Frobenius distance between
orbits, a metric by compactness.

Bound the initial Schmidt rank by $D$, the quantum message
dimension by $d$ and the number of classical letters by $M$ in
both directions. Charge the worst case including all values of
shared randomness. For countable classical alphabets use $M=\infty$.
Put
$$
        B(D,d,M)=D^2d^2\min(M,D^2)
$$
and let $B_\epsilon(U)$ be its minimum among successful protocols.
This includes $d=1$ and the classical problem, so
$B_\epsilon(U)\le D_\epsilon(U)^4$.

**Covering theorem.** For $0<\epsilon\le1/(2n)$ the gates with
$B_\epsilon(U)\le R$ lie within $\epsilon^{1/4}\exp(CR)$ of
at most $\exp(CR)$ local orbits, with $C$ depending only on the
fixed local dimensions. In particular this bounds the number of
exact orbits at fixed cost by letting $\epsilon$ tend to zero.
A larger finite set would have positive minimum separation.

The starting point is [local rigidity for exact solutions](https://arxiv.org/abs/2609.40228).
For approximate solutions there is a difficulty. A function that
is uniformly small along a path can have a large derivative.
We first remove the decoding variables, then control the derivative
term by integration by parts.

### Letters and tests

Restrict a pure resource to its Schmidt supports, padding to $D$.
Extend each local instrument on the padding by one fixed letter
with an orthogonal environment record. Purify each instrument
locally, retaining its environment. A letter $\ell$ on Alice's
side is now a map $L_\ell$ from dimension $aD$ to a retained
memory and a transmitted register of dimension $d$. Expand the
images of the input basis vectors in the transmitted basis. The
resulting at most $aDd$ vectors span all the retained memory needed
on this letter. Its decoder knows the letter. We have $\sum L_\ell^*L_\ell=I$. Use maps $L'_r$
on Bob's side with retained memory of dimension $bDd$.

For finite alphabets, attach to each $\ell$ the pair of its effect
$L_\ell^*L_\ell$ and the Choi matrix of the total contribution
to the decoded channel at that letter. If there are more than
$(aD)^2+n^4$ nonzero pairs, take a real dependence with coefficients
$c_\ell$. Multiply the maps by $\sqrt{1+t c_\ell}$, varying $t$
up to a first vanishing multiplier. This preserves both sums.
Reduce on both sides. For countable alphabets first merge all
but finitely many letters on each side into an overflow letter.
On overflow send a fixed quantum state instead, and if either
party overflows discard both outputs for a fixed product state. The Choi matrices
converge as the overflow probability tends to zero on the
maximally entangled test input. The reduced space of states,
maps and decoding channels is compact, so the limit has a finite
realization at the same rank. Thus even countable messages cannot
implement a transcendental controlled phase at finite shared rank.

Let $S$ append the shared vector, and write
$$
     J_{\ell r}=W_0(L_\ell\otimes L'_r)SU^*,\qquad
     \mathcal J=\bigoplus_{\ell,r}J_{\ell r}=W_0 G S U^* ,
$$
where $G$ is a product of isometries and coherently records
the letters. The fixed permutation $W_0$ exchanges the quantum
registers. The memories now include the received registers. With $J=J_{\ell r}$ and Hermitian bases $P,Q$ of
contractions, consisting of identity and traceless matrices,
use both lists of tests
$$
   r^A_{\ell r}(P,Q)=\operatorname{tr}_A J(P\otimes Q)J^*
        \quad(P\ne I),\qquad
   r^B_{\ell r}(P,Q)=\operatorname{tr}_B J(P\otimes Q)J^*
        \quad(Q\ne I).
$$
Each partial trace removes the indicated memory. Write $r_{\rm all}$
for both lists combined.

The overlap of the normalized Choi matrix with the ideal pure one
is at least $1-\epsilon$. This is affine, so even for mixtures
of resources of rank at most $D$ and free shared randomness we
can use one pure component for this test. Trace norm limits of
mixtures work by compactness. Dilate the local decoders on each
pair of letters to isometries, giving decoded branch maps
$\widehat J_{\ell r}$. Projecting the purification of the Choi
matrix after precomposition by $U^*$ onto the pure Choi vector of
identity gives an environment vector of norm $\sqrt F$, where
$F$ is the overlap. Aligning a unit vector $(w_{\ell r})$ with it
gives
$$
   \sum_{\ell,r}\|\widehat J_{\ell r}-I\otimes w_{\ell r}\|_F^2
       =2n(1-\sqrt F)\le\delta^2,\qquad \delta=\sqrt{2n\epsilon}.
$$
A partial trace test on $I\otimes w_{\ell r}$ vanishes.
One decoding isometry disappears in the partial trace and the
other preserves norms by conjugation. Expanding the difference
and using $\|XY^*\|_1\le\|X\|_F\|Y\|_F$ bounds each test by
$2\sqrt n\,\|\widehat J-I\otimes w\|_F$. Thus the Euclidean
norm of the combined list is at most $C_0\delta$.

Now impose just normalization, completeness, unitarity and
$\|r_{\rm all}\|^2+t^2=C_0^2\delta^2$ with one real slack
variable. All successful gates occur. A converse is unnecessary.
The sum of squares of equation residuals is one polynomial of
degree at most 32, in $O(B(D,d,M))$ variables. There are
$O(D^2d^2)$ entries per letter and $O(\min(M,D^2))$ letters
on each side. Its zero set lies in a ball of radius polynomial in
$D$. By [Milnor's component bound](https://www.math.uchicago.edu/~shmuel/QuantCourse%20/Milnor%2C%20betti%20numbers%20of%20real%20varieties.pdf)
and the [intrinsic diameter bound of D'Acunto and Kurdyka](https://doi.org/10.1112/S0024609306018911)
the number of components and the length needed to join any two
points of one component are at most $\exp(O(B(D,d,M)))$.

### A regularized observable

Parametrize the connecting path by arc length. Derivatives are taken
almost everywhere. Below $O_D$ allows polynomial factors in $D,d$.
In particular $\dot{\mathcal J}=O_D(1)$.

For an output observable $T=I\otimes T_B$ with $T_B$ a Hermitian
contraction, construct contractions $B_{\ell r}$ on Bob's memory
so that with $\gamma=\sqrt\delta$,
$$
          (I\otimes B_{\ell r}) J_{\ell r}
               = J_{\ell r}T+O_D(\gamma),\qquad
          \dot B_{\ell r}=O_D(1/\gamma).
$$
For a fixed branch write $J|ij\rangle=\sum_s|s\rangle\otimes u_{ijs}$
using a basis of Alice's memory. Lay out the $u_{ijs}$ as columns
of $W$ indexed in order $(j,i,s)$. The tests $r^B$ say
$W^*W=I_b\otimes G_0+O_D(\delta)$ where $G_0$ is the average
of the diagonal blocks. Indeed these tests contract the Gram
entries with $P_{ii'}Q_{jj'}$ for all $P$ and traceless $Q$.
Only the identity component on $j$ remains uncontrolled.

Thus $S_W=\sqrt{W^*W}$ is within $O_D(\gamma)$ of
$S_0=I_b\otimes\sqrt{G_0}$. To see the square root estimate take
eigenbases of the two inputs separately, multiply
$(\sqrt x-\sqrt y)^2\le |x-y|$ by squared overlaps, sum and
use Cauchy–Schwarz. With $M=T_B\otimes I$ on the column indices put
$$
        V=W(W^*W+\gamma^2 I)^{-1/2},\qquad B=VMV^* .
$$
Singular values give $V S_W=W+O_D(\gamma)$ and
$V^*W=S_W+O_D(\gamma)$. Since $M$ commutes with $S_0$, we get
$BW=VM S_0+O_D(\gamma)=WM+O_D(\gamma)$ as wanted. For the
derivative apply $x/\sqrt{x^2+\gamma^2}$ to the Hermitian block
matrix with upper right block $W$, lower left $W^*$ and zero
diagonal. The new upper right block is $V$. The same two-eigenbasis
expansion gives the scalar Lipschitz bound $1/\gamma$ also in
Frobenius norm. This proves the derivative estimate through
changes of rank.

### Keeping only local motion

Let $K=\mathcal J^*\dot{\mathcal J}$, which is skew-Hermitian.
Take $R=P\otimes Q$ with $P$ traceless. The other tests, $r^A$,
give by the product rule
$$
 \begin{aligned}
   \sum_{\ell,r}\operatorname{tr}(B_{\ell r}\dot r^A_{\ell r}(P,Q))
     &=\operatorname{tr}(KRT+K^*TR)+O_D(\gamma)\\
     &=\operatorname{tr}(K[R,T])+O_D(\gamma).
 \end{aligned}
$$
Here we used $(I\otimes B)J=JT+O_D(\gamma)$ on the undifferentiated
factor in each term. Move the derivative outside the trace on the
left. The extra term costs $O_D(\delta/\gamma)=O_D(\gamma)$.
The quantities under that derivative are $O_D(\delta)$.
The commutators $P\otimes[Q,T_B]$ span the space orthogonal to
local skew-Hermitian generators, since Hermitian commutators span
the traceless skew-Hermitians. Thus for the local and nonlocal
parts $K_0,K_1$ of $K$ we have
$$
         K_1=\dot X+O_D(\gamma),\qquad X=O_D(\delta)
$$
by the fixed dual basis of tests. The matrix $X$ is Lipschitz.

From $\mathcal J=W_0 G S U^*$ the exchange cancels by
$W_0^* W_0=I$, giving
$$
       \dot U=U L-KU,\qquad L=S^*G^*\dot G S+S^*\dot S .
$$
Here $L$ is local since $G$ is a product and appending a shared
vector and compressing a local term averages it against its
own marginal. Put $A=(I+X)U$. The $\dot X$ term cancels,
giving $\dot A=A L-K_0 A+O_D(\gamma)$. Solve $\dot g=-K_0g$,
$\dot h=hL$ starting from identities. They remain local unitaries.
Thus $g^{-1}A h^{-1}$ has derivative $O_D(\gamma)$ and $A$
differs from $U$ by $O_D(\delta)$ at each endpoint. The length
bound within a component proves the covering theorem by taking
one orbit per component. Only polynomially many triples
$(D,d,\min(M,D^2))$ cost at most $R$. At $M\ge D^2$ the same
reduction handles all alphabets.

## Typical gates and exceptions

A radius-$\rho$ neighborhood of one orbit has Haar measure
$O(\rho^k)$ for $k=a^2b^2-2(a^2+b^2-2)-1\ge3$. Indeed the
orbit is parametrized by two copies of
$\mathrm{SU}(a)\times\mathrm{SU}(b)$ and a phase, a total of
$g=2(a^2+b^2-2)+1$ dimensions. Cover this compact parameter
space by $O(\rho^{-g})$ balls. The parametrization is uniformly
Lipschitz and a ball of radius $2\rho$ in the group has volume
$O(\rho^{a^2b^2})$ by smooth coordinates.

On the phase circle use $k=1$. For $z=e^{\mathrm i t}$,
$0\le t\le\pi$, the smaller of the first two operator Schmidt
coefficients is $2\sin(t/4)$. It is invariant under local basis
changes and 1-Lipschitz in Frobenius norm by singular value
perturbation after rearranging entries. Its derivative along this
semicircle is at least $1/(2\sqrt2)$. Thus each orbit neighborhood
covers at most $O(\rho)$ in arc length on each semicircle.

The event $B_\epsilon(U)\le R$ has measure at most
$\epsilon^{k/4}\exp(C'R)$. Set $\epsilon_R=\exp(-cR)$ for $c$
sufficiently large. These bounds sum over the positive integers
$R$, so almost every gate fails at cost $R$ and error $\epsilon_R$
for all sufficiently large $R$. For general error take
$R=\lfloor c^{-1}\log(1/\epsilon)\rfloor$. Thus
$B_\epsilon(U)\ge c^{-1}\log(1/\epsilon)$. Use
$D\le2^q$, $d\le2^v$ and $M<2^{s+1}$ for bounded-length
messages. This proves the joint tradeoff, and
$B_\epsilon(U)\le D_\epsilon(U)^4$ gives the claimed lower
bound for classical exchange.

**The exceptional set.** Let $E$ be the gates for which
$B_\epsilon(U)/\log(1/\epsilon)$ has liminf zero. Its
image in the local orbit space has Hausdorff dimension zero.
Indeed for **every** sufficiently large $c$ it is covered infinitely
often by $\exp(CR)$ balls of radii $\exp(-(c/4-C)R)$, since
otherwise the liminf is positive. For any positive power, taking
$c$ large enough makes the sum of that power of the radii finite,
and the tails suffice to cover. This also works on the phase
circle by the arc estimate. Upstairs in the unitary group the
bound is $g$, by covering each orbit at the same scale.

The dimension $g$ is attained, in particular 13 for two qubits.
Suppose $a\le b$. In traceless Hermitian matrices take a full
orthonormal basis $A_j$ at $a$ and an orthonormal list $B_j$ of
the same length at $b$ with scalar commutant. Include a simple
diagonal and a matrix with zeros on the diagonal and ones elsewhere,
normalizing each and extending the pair. Set
$H=\sum_{j=1}^{a^2-1} j A_j\otimes B_j$. On traceless local skew
generators the map $L\mapsto[\mathrm i H,L]$ has values in the
nonlocal directions. Its kernel is zero. A commuting local flow
fixes each real singular line by distinct coefficients and thus
each $A_j,B_j$ by continuity. Both local generators must be scalar.
Hence the nonlocal projection of conjugation by $e^{\mathrm i tH}$
is injective on these generators for small nonzero $t$, by dividing
by $t$ and taking a limit. The left and right local directions and
the phase have combined dimension $g$ on a neighborhood. Exact
finite-resource gates are dense there by [the algebraic criterion](ALGEBRAIC.md)
and Gram–Schmidt applied to algebraic approximations to columns.
The full orbit of any such gate in the neighborhood lies in $E$.

On **every connected real analytic family** that moves between
local orbits the exceptional parameters have Hausdorff dimension
at most the number of parameters minus one. Take an invariant
polynomial distinguishing two orbits. It exists by approximating
distance to one orbit by a polynomial on the compact group and
averaging over the local groups. Its values on $E$ have dimension
zero by Lipschitz continuity on the quotient. On the family use
that nonconstant analytic function as a coordinate at regular
points, giving the desired bound by taking a product with intervals.
The critical set lies locally in a proper analytic zero set. At
each zero some derivative of lowest nonvanishing order is nonzero,
so the zero belongs to a smooth hypersurface given by a derivative
of one lower order. A countable cover suffices.

Despite this, in the phase circle and in every such unitary group the
exceptional set contains a dense $G_\delta$. Indeed for **any**
$\phi(\epsilon)\to\infty$ and any positive integer $j$, take the
union over $0<\epsilon<1/j$ of the open diamond balls of radius
$\epsilon$ about gates exact at cost $B(D,d,M)\le\phi(\epsilon)$.
This open set contains all gates exact at finite rank, a dense set.
Intersect over $j$ and use Baire's theorem. Choose $\phi$ growing
more slowly than $\log(1/\epsilon)$.

[Finite checks](../checks/precision_check.py) cover integral
tables, exact partial sums for $\lambda=\sqrt2-1$ and prefix
lengths. They also test the commutator and derivative estimates
numerically through a change of rank and verify the cancellation
of a quantum exchange with both instruments varying. Claude Opus 5.6 reviewed
the arguments and suggested the last row of the finite difference
map, the tradeoff and results about exceptional sets. Independent
review remains pending.
