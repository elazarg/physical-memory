# The same possibilities or the same probabilities?

A sender chooses a classical message. Seven laboratories each
receive one carrier. Together they must read the message without
error. Any five of them can join their records. How many messages
can the sender use if each such group must stay ignorant?

| Requirement for every five | Seven bits | Seven qubits |
|---|---:|---:|
| Every message stays possible after every possible outcome | **3** | **16** |
| The probability of every outcome stays the same across messages | **2** | **8** |

All four numbers are exact. These are **numbers of messages**.
With the same locations, timing and causal order we get four
different answers. After explaining the model we give the
general results and [return to the seven labs](#seven-laboratories).

## What goes to each lab

One stationary sender at a known site has the entire message
and private randomness. Use fixed direct links to stationary
labs, one carrier per lab. Every carrier arrives, with ties
included. Each test gives a specified set of labs access to a
joint measurement. For example put the labs on a unit circle
about the sender, receive at time one and take whichever carriers
are to be measured back to the centre by time two. The receiver
has no other record, even of the sender's private choices.
A coalition test and the final read are **alternative experiments**
on the same preparation rule. No carrier has to be copied,
and nobody learns a distant record before it has arrived.

This changes the [multiple-sender comparison](KNOWLEDGE-COST.md).
There the words in flight are classical. Here there is just
one sender and the carriers themselves can be quantum.

Write $c$ for the number of bits, $q$ for the number of qubits
and $n=c+q\ge1$. Each of the $M$ messages $x$ specifies a density
matrix $\rho_x$ on $n$ binary systems, block diagonal on the
first $c$ in the computational basis. Mixed states and arbitrary
correlations are allowed. Global recovery means orthogonal
supports, and is equivalent to a joint measurement that always
returns the message. Fix a family $\mathcal F$ of tested sets
of labs. Add the empty set.

* **Possibilities.** The states reduced to $F\in\mathcal F$
  have the same support for every $x$. This says exactly that
  no possible measurement outcome rules out any message. A
  positive effect has probability zero exactly when its kernel
  contains the support. A projection onto a line distinguishes
  differing kernels by impossibility.
* **Probabilities.** The reduced states are identical across $x$,
  equivalently every effect has the same probability.
* **Approximation.** For $0<\epsilon\le1/2$ require the reduced
  states to lie between $(1-\epsilon)I/2^{|F|}$ and
  $(1+\epsilon)I/2^{|F|}$ in positive semidefinite order.
  This controls every outcome relative to its probability on
  the maximally mixed state, even if it is rare. This version
  imposes full support. Exact equality across messages need
  not impose it.

The first is knowledge about a classical input in the sense
of possible alternatives. The experiment specifies no joint
truth values for the outcomes of incompatible measurements.

## The number of possibilities

For each $F$ missing $a$ bits and $b$ qubits put
$$
  k_F=a+\min(q,2b), \qquad k=\min_{F\in\mathcal F} k_F.
$$

**Rank bound.** Under the possibility requirement $M\le 2^k$.
Equality holds whenever $k\le q$, in particular for all-quantum
systems. For $n$ qubits with every $t$-set tested the exact
answer is $2^{\min(n,2(n-t))}$.

For the bound fix $F$ and any observed classical string that
occurs. It occurs for every message. Keep just the blocks with
this observed string. The kept states still have orthogonal
supports, since the block projection commutes with every state.
Their common observed quantum support has some rank $r\ge1$.
Every kept state has rank at least $r/2^b$. Indeed within each
classical block taking the partial trace can multiply rank by
at most $2^b$, and the ranks of the input blocks add. All these
states live in a space of dimension at most $2^{a+b}r$, by
positivity and the common observed support. This gives
$M\le 2^{a+2b}$. The available dimension $2^{a+q}$ gives the
other bound.

For attainment when $k\le q$, take an independent random
orthonormal basis of the $q$ qubits for each full classical
string. In each basis give each message $2^{q-k}$ vectors.
Use the uniform mixture of all its labelled vectors over all
classical strings. At a fixed observed classical string, the
observed quantum support for a fixed message almost surely
has rank
$$
                   \min(2^{q-b}, 2^{a+q-k+b}).
$$
For this one test, in each full classical block the span is
distributed as that of $2^{q-k}$ independent Gaussian vectors.
Write each as a $2^{q-b}$ by $2^b$ matrix. The column span of
all these matrices is the observed support, of full possible
rank almost surely. By $k\le k_F$ the first number is smaller
or equal. There are finitely many tests.

For bits alone one must colour the used vertices of the
binary cube so that every tested face meeting a used vertex
contains every colour. For **fixed** $d$ hidden bits, testing
all sets of size $n-d$, the answer is $d+1$ for all sufficiently
large $n$. Colour by weight modulo $d+1$. For the converse
translate one used vertex to zero. Colour subsets by message or
absence. At most $2^d$ messages are possible. Ramsey's theorem
successively at sizes $1,\ldots,d$ gives a $d$-set with one
colour per layer. This face contains zero and hence all messages.
This is the [Alon–Krech–Szabó argument, Theorem 7](https://web.math.princeton.edu/~nalon/PDFS/aszabo12.pdf#page=3)
including the option to leave vertices unused.

## Almost equal probabilities

For an absolute constant $K$, every positive integer
$$
                M\le \frac{\epsilon^2 2^k}{K n}
$$
is attainable with the approximation above and zero error in the
joint read. Thus $\log_2 M$ is within
$O(\log(n+1)+\log(1/\epsilon))$ of the rank bound, using one
message when necessary. With $\log(1/\epsilon)=o(n)$ this gives
the full first-order answer even for arbitrary tested families.

Here is a proof. On the qubit side choose an orthonormal basis
such that across **every** split of dimensions $R,D$ each
basis vector has reduced operator norm at most
$512/\min(R,D)$. To see existence, take a Haar basis. A single
column reshaped is distributed as $G/\|G\|_F$ for an $R$ by $D$
standard complex Gaussian matrix. Its entries have mean square
one. With $N=RD$, the chance that $\|G\|_F^2<N/2$ is at most
$(\sqrt e/2)^N$ by the exponential moment. Take $1/4$-nets
on the two unit spheres of sizes at most $9^{2R},9^{2D}$ by
the disjoint ball estimate. The operator norm is at most twice
the largest absolute pairing on these nets. The chance it exceeds
$16\sqrt{\max(R,D)}$ is at most
$9^{2(R+D)}\exp(-64\max(R,D))$ by the complex Gaussian tail.
When $\min(R,D)>512$ these failures sum to less than one even
over the $N^2$ vector and split choices, since $\max(R,D)\ge\sqrt N$.
For the smaller splits the desired norm bound is automatic.

Use the same basis in every classical block. Colour the $2^n$
labelled vectors independently and uniformly with $M$ colours.
At a fixed observed classical string of $F$, sum the reduced
projectors having one colour. With $D=2^b,\ R=2^{q-b}$,
the summands are independent, bounded by $512/\min(R,D)$
and the mean of the sum is $\mu I$, $\mu=2^{a+b}/M$.
By [matrix Chernoff, Corollary 5.2](https://arxiv.org/pdf/1004.4389#page=20)
the chance of missing a relative $\delta=\epsilon/4$ bound
on either side is at most
$$
        2R\exp\left(-\frac{\delta^2 2^{k_F}}{3\cdot512 M}\right).
$$
Take $K=2^{18}$. The sum over at most $2^{3n}$ tests, strings
and colours is less than one. The empty test bounds the size
of every colour class within the same relative error of $2^n/M$.
Normalize each colour sum by its class size. The ratio
$(1+\delta)/(1-\delta)$ is at most $1+\epsilon$ and its
reciprocal at least $1-\epsilon$.

## Equal probabilities

For any number of types, group some carriers into labs that can
be tested only as units. A lab with $u$ bits and $v$ qubits has
$$
          L=2^{u+2v},\qquad p=1-1/L .
$$
Assume $u+v>0$. A single bit gives $p=1/2$, a single qubit
$p=3/4$. First we give a finite inequality, allowing arbitrary
test families and arbitrary mixed states. There is no assumption
that the mean state is maximally mixed.

### From identical local states to a nonnegative Fourier transform

Take tensor products $P_\alpha$ of $I,Z$ on each bit and of
$I,X,Y,Z$ on each qubit. The labels form a binary vector space
$G$ with one bit per bit, two bits per qubit, ignoring phases
in multiplication. The support of a label is the set of labs
where it is nonidentity. Write $D=2^n$, $\sigma=M^{-1}\sum_x\rho_x$
and $g_x=\rho_x-\sigma$. Put
$$
 A_0=1,\qquad
 A_\alpha=\frac{\sum_x|\operatorname{tr}(P_\alpha g_x)|^2}
                  {M D\operatorname{tr}(\sigma^2)}
                    \quad(\alpha\ne0).
$$
Then
$$
 \sum_\alpha A_\alpha=M,\qquad
 \sum_\alpha A_\alpha\chi(\alpha)\ge0
                         \quad\text{for every character }\chi.
$$
All entries are nonnegative and $A_\alpha=0$ if $\alpha\ne0$
is supported inside any tested set.

Indeed the $P_\alpha/\sqrt D$ form an orthonormal basis of
the block diagonal matrix space. Orthogonality across messages
gives $\sum_x\operatorname{tr}(\rho_x^2)=M^2\operatorname{tr}(\sigma^2)$.
Expand the centered squares. Equality of local states gives
the zeros directly.

For each character choose $U$ with
$UP_\alpha U^*=\chi(\alpha)P_\alpha$. Use flips on the classical
factors and Pauli matrices on the others. The sum against the
character is
$$
   1+\frac{M^{-1}\sum_x\operatorname{tr}(\rho_x U\rho_x U^*)
                   -\operatorname{tr}(\sigma U\sigma U^*)}
               {\operatorname{tr}(\sigma^2)} .
$$
The first trace terms are nonnegative by positivity, and the
last is bounded by Cauchy–Schwarz. Centering before putting
back the unit mass at zero matters for nonuniform means.

This gives the constraints of Delsarte's linear program on the
product group, without constructing a set of codewords. Compare
[Bierbrauer, Gopalakrishnan and Stinson](https://doi.org/10.1137/S0895480194270950)
for uniform classical cubes and [Ning, Shi, Luo and Zhang](https://arxiv.org/abs/2503.02222)
for quantum enumerator bounds.

### The odd case

There is a second set of inequalities. Multiply each character
in the Fourier test by $(-1)^{\#Y}$, where $\#Y$ counts Pauli
$Y$ factors. The same proof applies with
$U\rho^{\mathsf T}U^*$ in place of $U\rho U^*$. Transposition
preserves positivity and the Hilbert–Schmidt norm. This is the
shadow sign in [Rains](https://arxiv.org/abs/quant-ph/9611001).
In particular one test uses $(-1)^{\mathrm{weight}}$, with one
carrier per lab. Transposition changes the sign of $Y$, and
conjugation by $Y$ changes the signs of $X,Z$. On a bit use
a flip.

When $n$ is odd and all proper sets are tested, only zero and
weight $n$ can occur. The inequality gives $1-(M-1)\ge0$.
Two messages work by parity. With all qubits and even $n$,
four work by taking the joint signs of $X^{\otimes n}$ and
$Z^{\otimes n}$, attaining the rank bound. With any bit at all
a test missing just that bit gives $M\le2$ for either parity.

### The threshold for all groups of a given size

Under the law $\nu(\alpha)=A_\alpha/M$, each lab has probability
at least $1/L$ of a zero label. Average all characters on that
lab, keeping the trivial character. If all $t$-sets are tested,
every nonzero label occurring has weight at least $t+1$. Thus
$$
            (t+1)(M-1)\le M\sum_j p_j .
$$
At equality every nontrivial single-lab character sum vanishes.
Equality in Cauchy–Schwarz forces $U\sigma U^*=\sigma$ for
every corresponding conjugation. Hence $\sigma=I/D$ by its
basis expansion. Each state is a normalized projector of rank
$D/M$, so $M$ is a power of two.

For one carrier per lab, if $q/n\to\gamma$ and $t/n\to\tau$,
the possibility of sending a **positive rate** of classical bits
with identical local states is exactly
$$
                    \tau<\frac12+\frac{\gamma}{4}.
$$
Here positive rate means $\liminf (\log_2 M)/n>0$. Above the
boundary even $M$ is bounded. At the boundary the rate goes
to zero, including for approach from below.

For the boundary use **shortening**. Keep only labels zero
on a chosen set of $s$ labs, then delete those coordinates.
The total mass in $A$ is still at least $M/\prod_{j\ {\rm deleted}}L_j$.
Indeed the indicator of the restriction is an average of
characters. Their products with any other character are again
characters, so all Fourier inequalities persist. The unit mass
at zero and the minimum nonzero weight are unchanged, or
only zero remains. For $t+1=\sum p_j+o(n)$ choose $s=o(n)$
so the new sum is at most $t$. The same inequality now bounds
the remaining mass by $t+1$. This proves the assertion. The
existence proof follows in greater generality below.

### Overlapping groups and budgets

Use the individual carriers as coordinates. Write $L_i=2$ for
a bit and $L_i=4$ for a qubit. Draw a **uniform label** from $G$
and let $U$ be its support. Include $i$ independently with
probability $p_i=1-1/L_i$. For any bundle $B$ put
$$
                 p_B=1-\prod_{i\in B}1/L_i .
$$
For a set $T$ of slots charge
$$
            g(T)=\sum_B w_B\,{\bf1}_{T\cap B\ne\varnothing},
                     \qquad w_B\ge0 .
$$
This is a coverage function. The bundles may overlap. If every
$T$ with $g(T)<d$ lies in some tested set, then
$$
                d(M-1)\le M\sum_B w_B p_B .
$$
Indeed under $\nu$ the chance of avoiding $B$ is at least
$1-p_B$ by shortening. Take expectations, using the unit mass
of $A$ at zero. This includes the single-lab bounds.

## When is a positive rate possible?

Let $\mathcal D$ contain all subsets of the tested sets. Put
$$
         P=\Pr(U\in\mathcal D),\qquad H=-\log_2 P.
$$
Thus $H$ measures how rare it is for the random support to fit
in one test. The next result needs no symmetry among the slots.

* For **any** family, $2^{\lceil H/2\rceil}$ messages are possible
  with identical local states. With bits alone the exponent can
  be increased to $\lceil H\rceil$.
* Suppose $\mathcal D$ is the union of $J$ families, each given
  by at most $r\ge1$ simultaneous budgets $g_j(T)\le b_j$ as above,
  possibly different in each family. Assume $b_j\ge0$, each
  bundle has size at most a constant $K$ and
  $\log J+r\log(2r)=o(n)$. A positive rate is possible **if and
  only if** $\liminf H/n>0$. In fact every scheme satisfies
  $$
        \log_2 M = O_K\!\left(\sqrt{n(H+\log_2 J+r\log(2r))}\right).
  $$
  This also proves vanishing rate when $H=o(n)$. The budgets
  are bounds on which groups are tested. The preparation rule
  is unrestricted.

For a single budget on single slots, one can decide the question by
comparing the budget with the mean cost of a uniform label after
deleting a few slots. The same rule works for the unions
in the second assertion. Minimize the number of slots $|S|$ over
all components and all $S$ such that **every** budget of that
component satisfies $\mathbb E g_j(U\setminus S)\le b_j$.
Positive rate is equivalent to the minimum divided by $n$
having positive lower limit. We prove both formulations below.

### The construction

Two labels commute if their Pauli operators do. Commuting with
one specified label imposes at most one linear equation over
$\mathbb F_2$. Let $D$ consist of the labels supported in
$\mathcal D$. Take a maximal subspace $W$ of pairwise commuting
labels with $W\cap D=\{0\}$. If $s=\dim W$, at least $|G|/2^s$
labels commute with $W$. They must all lie in $W+D$. Otherwise
one could adjoin another generator. Hence
$$
                    |G|/2^s\le2^s |D| .
$$
For bits alone all $|G|$ labels commute. This proves the
dimension estimates. The factor $1/2$ is best possible, by
taking only the empty test on $n$ qubits.

Choose Hermitian Pauli representatives of generators of $W$.
The $2^s$ simultaneous sign assignments have orthogonal
projectors of trace $2^{n-s}$. Expand the product of the
$(I\pm P_j)/2$. Only the identity has nonzero trace. Every
other term vanishes on tracing down to a tested set, so the
normalized projectors have maximally mixed reductions there.
Compare the homogeneous construction of
[Matsumoto, finite Theorem 15](https://arxiv.org/pdf/1904.11114#page=8).
For qubits take reconstruction distance one and the other distance
$t+1$. The remaining volume divided by $4^n$ is
$\Pr\{\mathrm{Bin}(n,3/4)\le t\}$, small enough to take $n-s$ linear
in $n$ whenever the visible fraction stays strictly below $3/4$
by a fixed margin. This avoids the extra half-distance restriction
in the asymptotic Theorem 16.

### Few tests and repeated placements

Let $J$ count the maximal tests. With $k$ as in the rank bound,
identical reductions allow
$$
          \log_2 M\ \ge\ k-\log_2 J-2 .
$$
If each slot is replaced by $d$ slots of the same kind at the
same site and tested together, then **exactly** $dk$ bits can
be sent as soon as $2^d>2J+1$. Here is one proof of both claims.

Work over $\mathbb F_L$ with $L=2^d$. Each classical label is
one field element, each quantum label a pair. Use the Pauli
representation on the basis indexed by the field, with shifts
$x\mapsto x+a$ and signs $(-1)^{\operatorname{Tr}(bx)}$ from the
field trace. The commutation exponent is the trace of the
ordinary symplectic pairing. Thus an isotropic subspace of
dimension $s$ over the field gives $ds$ binary generators. The
projection onto any tested collection of sites vanishes for all
nonconstant terms provided the restriction to its complement
is injective on the subspace.

Take a uniformly random isotropic frame of $h=\min(s,q)$
independent vectors on the quantum coordinates. Pad with zero
quantum parts up to $s$ rows and add independent uniform
classical entries everywhere. A nonzero row combination, up to
a common nonzero scalar, with a nonzero coefficient among the
first $h$ has a uniform nonzero quantum part. This follows by
extending any nonzero vector to a symplectic basis. Its chance
of vanishing on $a$ hidden classical and $b$ hidden quantum
sites is at most $L^{-a-2b}$. For the other combinations it is
$L^{-a}$. Count lines rather than individual vectors. For one
test the union bound is at most
$$
        \frac{(L^s-L^{s-h})L^{-a-2b}+(L^{s-h}-1)L^{-a}}{L-1}
          < \frac{2 L^{s-k}}{L-1}.
$$
The second term is absent unless $h=q$. Sum over the maximal
tests and use $s=k$ for $L>2J+1$. For $L=2$ take
$s=\max(0,\lfloor k-\log_2 J\rfloor-1)$, treating zero separately.

For instance, each stationary lab at $x_i\in\mathbb R^m$ can
forward its carrier once at time $r_i$ to the chosen stationary
receiver at $y$, with common deadline $T$. All signals arrive.
The receiver gets the sites with $r_i\le T$ and
$$
    \|y\|^2-2x_i\cdot y\le (T-r_i)^2-\|x_i\|^2 .
$$
The full read at a late deadline is a separate experiment.
In the $m+1$ variables $(y,\|y\|^2)$ these are half spaces.
A small decrease of the last coordinate resolves ties in favour
of receipt. There are at most $\sum_{j=0}^{m+1}\binom nj$
patterns, by adding one hyperplane at a time and counting regions
on it by induction. Hence the gap to the rank bound is $O_m(\log n)$.
The [circular arrangement](CIRCULAR-STATES.md) often has zero gap
even with single carriers.

### One construction for all tests with enough hidden sites

For $k\le q$, $L=2^d\ge c+2q$ already suffices independently
of $J$. Over the field of size $L$, choose distinct pairs
$(z_j,z_j+1)$ for qubits and use distinct remaining points
for bits. Put $u_j=z_j(z_j+1)$, distinct for distinct pairs, and
$w_j=1/\prod_{\ell\ne j}(u_j-u_\ell)$. For each polynomial
$f$ of degree below $k$, take classical labels $f(x_i)$ and
quantum labels $(f(z_j),w_j f(z_j+1))$. At least $k$ distinct
evaluations are hidden in each test. Thus only the zero
polynomial can vanish on those sites.

To check commutation consider two such polynomials $f,g$.
The polynomial
$$
       f(z)g(z+1)+f(z+1)g(z)
$$
is unchanged by adding one to $z$. Its leading terms cancel,
so the degree is at most $2k-3$ for $k\ge2$. It is a polynomial
in $z(z+1)$ of degree at most $k-2$. Indeed write it uniquely
as $A(z(z+1))+zB(z(z+1))$ by division into even and odd
leading degrees. Invariance forces $B=0$. Its weighted sum
at the $u_j$ vanishes by the coefficient of degree $q-1$ in
Lagrange interpolation. This is the symplectic pairing. For
$k=1$ the pairing is zero directly. The dimension $k=0$ is
trivial. This construction covers every split satisfying
$a+2b\ge k$ at once. With bits only, ordinary interpolation
at $c$ distinct points works whenever $L\ge c$.

### The joint estimate

For each nonempty bundle $B$ the function of a label with support $T$
$$
          1-{\bf1}_{T\cap B\ne\varnothing}/p_B
$$
is the average of the nontrivial characters on $B$. Hence for
any positive mean cost $\mu_j=\mathbb E g_j(U)$ the variables
$X_j=1-g_j(T)/\mu_j$ take values in $[-1,1]$ and **all mixed
moments under $\nu$ are nonnegative**, including repetitions.
Expand in characters with nonnegative coefficients. This works
also after shortening, using the remaining slots and their
uniform means.

**Lemma.** For any law with that moment property and
$0<\eta_j\le1$, $m_j$ nonnegative integers,
$$
 2^{\sum_jm_j}\Pr(\forall j,\ X_j\ge-\eta_j)
                 \ge 1-\sum_j(1-\eta_j)^{m_j}.
$$
Weight the law by $\prod_j(1+X_j)^{m_j}$. Its total mass is
at least one, and omitting any factor can only decrease the
total, by expansion. On $X_j<-\eta_j$ the omitted factor is
at most $(1-\eta_j)^{m_j}$. The union bound therefore leaves
at least the stated fraction of the weighted mass on the good
event, where the weight is at most $2^{\sum m_j}$.

In particular, if all $r$ budgets allow $(1+\eta)\mu_j$,
only the zero label in the support of $A$ can meet them all.
This bounds the total mass of $A$ by
$2^{1+r\lceil\ln(2r)/\eta\rceil}$. Costs with zero mean are
identically zero and can be ignored.

### From typical supports to simultaneous slack

Here are details of the converse, including the losses at
the boundary. Pick a component of probability at least $P/J$
under the uniform label law. Write $V$ for $U$ conditioned on this
component. There is a coupling such that, for
$e_i=\Pr({\bf1}_{i\in V}\ne{\bf1}_{i\in U})$,
$$
          \sum_i e_i\le\sqrt{n(H+\log_2 J)(\ln 2)/2}.
$$
Indeed expose $V$ one slot at a time. Use the same independent
uniform random number for its conditional inclusion probability
and the corresponding fixed $p_i$ for $U$. The chain rule
expands the relative entropy as the sum of the expected
binary relative entropies. Each dominates twice the squared
difference of the two probabilities, since the second derivative
in the first argument is at least four. Apply Cauchy–Schwarz.
The entropy in natural units is the negative logarithm of the
component probability.

Fix $0\le\lambda\le1$, put $a=4^{-K}$, and give each slot a
fractional deletion $x_i=\min(1,\lambda+e_i/a)$. Delete all
slots with $x_i=1$ and denote the remainder by $R$. Round the
remaining fractions up or down to $y_i\in\{0,1\}$ so that
$$
   \sum_{i\in R}y_i\le\sum_{i\in R}x_i+r,\qquad
   \sum_B w_{jB}\sum_{i\in B\cap R}y_i
         \ge\sum_B w_{jB}\sum_{i\in B\cap R}x_i \quad(1\le j\le r).
$$
Minimize the sum in the unit cube subject to these $r$ lower
bounds. At a vertex at most $r$ coordinates are fractional.
Round those up. Let $S$ contain all the deletions. Then
$$
             |S|\le\lambda n+a^{-1}\sum_i e_i+r .
$$

For each bundle write $B'=B\cap R$. By the coupling,
$\Pr(V\cap B\ne\varnothing)\ge p_{B'}-\sum_{i\in B'}e_i$.
Removing one more slot from a nonempty bundle lowers its uniform
hit probability by at least $a$. Consequently, writing
$\mu'_j=\mathbb E g_j(U\setminus S)$ and using the rounding
inequalities,
$$
 \begin{aligned}
 \mu'_j
 &\le\sum_B w_{jB}\left(p_{B'}-a\sum_{i\in B'}x_i\right)\\
 &\le b_j-a\lambda\sum_B w_{jB}|B'|
 \le b_j-a\lambda\mu'_j .
 \end{aligned}
$$
Shorten the array on $S$. Its mass is at least $M/4^{|S|}$,
and the remaining budgets have relative slack $a\lambda$.
For $0<\lambda\le1$ the joint estimate gives
$$
       \log_2 M\le2|S|+1+r\left\lceil\frac{\ln(2r)}{a\lambda}\right\rceil .
$$
Take $\lambda=\sqrt{r\ln(2r)/n}$ when at most one. Otherwise
use $M\le2^n$. This proves the claimed bound.

For the equivalent deletion rule, $\lambda=0$ gives a feasible
deletion with the displayed size bound. Conversely, given any
feasible deletion, apply the rounding argument on the remaining
slots with $e_i=0$ and the now feasible uniform means. This
costs at most $\lambda n+r$ further deletions, after which the
same joint estimate applies.

### Several kinds of laboratories

Divide the labs into $r$ classes with $r\log(2r)=o(n)$. Within
each class $h$ the $n_h$ labs have identical contents, between
one and a bounded number of carriers. Tests are invariant under
permutations within classes. If $f_h$ counts the labs of each
class in a test $F$, put
$$
           \Delta=\min_{F\in\mathcal F}
                       \sum_h (p_h n_h-f_h)_+ ,
$$
where $p_h$ is the uniform hit probability of one such lab.
Positive rate is equivalent to $\liminf\Delta/n>0$.

Indeed each count profile gives $r$ budgets, charging one per
lab hit in its class. There are at most $(n+1)^r$ profiles,
whose logarithm is $o(n)$ under the hypothesis. One deletion
saves at most one unit, so at least $\Delta$ deletions are
needed. Deleting all slots of
$\lceil(p_h n_h-f_h)_+/p_h\rceil$ labs in each class suffices,
at most $K(2\Delta+r)$ slots for labs of size at most $K$.
For all $t$-sets, $\Delta$ differs from $(\sum_h p_h n_h-t)_+$
by at most $r$ by rounding. This proves the claimed threshold
for bits and qubits.

### Why restrict the family?

With arbitrary tests the converse fails even for bits.
Take $\lfloor n/4\rfloor$ independent uniform random binary
rows. For an independent uniform subset $U$, each specified
nonempty row sum has support contained in $U$ with probability
$(3/4)^n$. Thus there is a choice of rows for which the chance
that **any** such sum fits tends to zero. The rows must be
linearly independent for large $n$. Test all sets that contain
no such support. Then $P\to1$ but the commuting construction
on those rows still sends $\lfloor n/4\rfloor$ bits.
Every proper downwards closed family can be specified with
one budget if bundle sizes are unrestricted. Charge one for
hitting the complement of each maximal member, and allow all
but one of those charges.

## Seven laboratories

Here are the four exact numbers from the start, and an infinite
family of examples attaining the inequality for equal local states.

* With seven bits and five visible, Hamming weight modulo three
  gives three possibilities. Four would require each occupied
  square face to contain four different messages. At a used
  vertex all seven neighbours would have to be used, different
  from it and pairwise different, since any two lie with it
  on one square. This is impossible with four messages.
* With equal distributions, $6(M-1)\le 7M/2$ gives $M\le2$.
  Uniform choices of a prescribed parity attain two.
* With seven qubits, possibility gives $2^{2(7-5)}=16$. A
  rational example is described below.
* With equal reduced states, $6(M-1)\le21M/4$ gives $M\le8$.
  Use the following construction with $m=3$ and one quantum block.

**Equality for mixtures.** For $m\ge3$ use $M=2^m$ messages.
Make blocks of $M-1$ labs, one for each nonzero $u\in\mathbb F_2^m$.
Each block consists of bits or of qubits, one carrier per lab.
Choose a linear map $T$ with $T$ and $I+T$ invertible. For
example take the companion matrix of $X^m+X+1$. Give each
$x\in\mathbb F_2^m$ the following label at position $u$.
$$
 \begin{array}{c|c}
 \text{bit} & Z^{u\cdot x}\\
 \text{qubit} & X^{u\cdot T x} Z^{u\cdot x}\quad\text{up to phase}
 \end{array}
$$
For $x\ne0$ these have weights $M/2$ and $3M/4$ per block,
respectively. The two linear forms in $u$ are independent.
The operators commute. Their commutation sign exponent is the
sum over $u$ of a polynomial with no constant term of degree at
most two. This sum vanishes modulo two since $m\ge3$. Choose
Hermitian generators at a basis of $x$'s. If the common nonzero
weight is $d$, the simultaneous sign projectors attain equality
for $t=d-1$. For bits this is the binary simplex construction.

The [checker](../checks/local_states_check.py) verifies the group
and its projectors for seven qubits, as well as larger examples.
For the 16-message support example form a $128$ by $128$
skew matrix with entries
$$
          A_{ij}=\operatorname{sgn}(i-j)\,(ij\bmod131)
                     \quad (1\le i,j\le128).
$$
Split the columns of the orthogonal matrix
$(I-A)^{-1}(I+A)$ into consecutive groups of eight. Use the
normalized projector on each group. For each of 21 five-lab
choices and each of 16 groups, flatten the eight columns into
one $32$ by $32$ matrix, with the visible bits indexing rows.
Its product with its transpose divided by eight is the reduced
state. All 336 determinants are nonzero as checked modulo
$1\,000\,003$, including a check that $I-A$ is invertible
there. This is a finite certificate in addition to the general
existence argument.

## What remains open

The threshold concerns **positive rate**. Below it, determining
the best rate with identical local states is a different problem.
The rank bound can be strict already for bits. Can one tell
exactly from the family when equality is possible? For classical
bits and [omitted pairs](OMITTED-PAIRS.md), equality for either
requirement means the omission graph is three-colorable. How few
hypotheses suffice for the random support criterion? See also
the question about [classical sources and
classical words](KNOWLEDGE-COST.md).

The manuscript is `local-states.tex`. Run `./check.sh local_states`
for the finite tests. They include the weight colouring, mixed
families, all character sums and restrictions for two nonuniform
small examples, and both seven-qubit constructions. The checks also
cover all 835 choices of a downwards closed family containing the
empty set and a qubit count on four sites with the qubits first,
and the interpolation calculation through field size 64. The
[Lean audit](../papers/LEAN.md) checks the spectrum, shortening,
the finite upper bounds from the spectrum and the joint estimate. The
asymptotic conclusions have written proofs. We make no priority
claim.
