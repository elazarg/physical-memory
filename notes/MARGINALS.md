# Which marginals can be maximally mixed?

Let a finite set $I$ of laboratories share one pure state.
Lab $i$ holds $w_i$ systems of a common dimension $D$, with
$w_i$ positive integers. The weights are fixed. We may choose
$D\ge2$. For $S\subseteq I$ write $w(S)=\sum_{i\in S}w_i$,
$W=w(I)$ and $\rho_S$ for the reduced density matrix. Call
$S$ **uniform** if $\rho_S=I_S/D^{w(S)}$.

**Theorem 1.** A family is exactly the family of uniform
sets of a pure state if and only if

1. it contains the empty set and is closed under taking subsets,
2. it includes no set of weight greater than $W/2$,
3. for $w(S)=W/2$, it contains $S$ exactly when it contains $S^c$.

Moreover any feasible family occurs for **all sufficiently large
powers of any fixed base** $D_0\ge2$, so $D$ may be a power of
two. In that case each original system is a block of qubits.
The state can be an equal superposition of binary linear
codewords. This conclusion allows the block length to grow.

Necessity follows by partial trace and the equality of nonzero
spectra across a pure bipartition. In particular, on an even
number of equally sized sites, specify any list of balanced
bipartitions. A pure state can be maximally entangled across
exactly the listed balanced cuts, even while all smaller sets
are uniform. On five equally sized sites one may specify **any
graph** as the list of uniform pairs, with all singles uniform.

There is more information in each reduction than whether it
is uniform. One can ask, for each site inside it, whether
the site is maximally mixed and independent of all the others
in that set. We give a simultaneous test, then apply it to the
[erasure problem](CIRCULAR-STATES.md#what-equality-means-for-quantum-erasures).
The test also explains why one must distinguish erasures of
different sizes.

## A linear test at and below half

For $w(S)\le W/2$ and $Y\subseteq S$ ask whether
$$
     \rho_S=\frac{I_{S\setminus Y}}{D^{w(S\setminus Y)}}\otimes\rho_Y.       \tag{1}
$$
All tensor factors are put back in their original order.
Taking $Y=\varnothing$ tests uniformity. Taking $Y=S\setminus\{i\}$
tests whether one site splits off as a uniform factor.
One may specify any list of answers, including failures.

**Theorem 2.** Introduce a nonnegative variable $a_T$ for each
nonempty set of weight at most $W/2$ and write
$e(S)=\sum_{\varnothing\ne T\subseteq S}a_T$. Impose
$$
 \begin{array}{ll}
 e(S)=e(S^c) & (w(S)=W/2),\\
 e(S)-e(Y)=0 & \text{for each requested yes},\\
 e(S)-e(Y)\ge1 & \text{for each requested no}.
 \end{array}                                                       \tag{2}
$$
Then feasibility is equivalent to realizability of the
specified answers by a pure state, with the same choices of
dimension as in Theorem 1. The lower bound one just sets a scale.
All these tests concern the state once prepared. If the labs
are fixed and receive their shares by direct links, a joint
test is performed after collection in a separate run, allowing
all signals time to arrive.

### Why the equations are necessary

Use a tensor product basis of unitary shift and phase operators
on the sites, orthogonal for normalized trace and with identity
as the only element of nonzero trace. Put
$$
             a_T=\sum_{\operatorname{supp} P=T}
                            |\operatorname{tr}(\rho P)|^2.
$$
Expansion in this basis gives
$$
          1+e(S)=D^{w(S)}\operatorname{tr}(\rho_S^2).
$$
At a balanced cut the two purities agree. Equation (1) says
precisely that all coefficients supported in $S$ and involving
any site of $S\setminus Y$ vanish. A common rescaling makes all required positive
differences at least one.

### A pair of linear codes

We prove a construction that will also be useful when the
weights do not balance. For now let site $i$ have $N_i$
coordinates over $\mathbb F_q$, with $\sum_i N_i=2m$. Write
$N(S)=\sum_{i\in S} N_i$ and $V_S$ for the coordinate subspace
on $S$. Take a multiset of $r\le m$ nonempty subsets of the
sites. Write $e(S)$ for the number contained in $S$, including
multiplicities. Suppose $N_i$ is at least twice the number
of occurrences containing $i$ for each $i$.

**Lemma.** For $q>2^{|I|+1}+1$ a linear code $C$ of dimension
$m$ exists with
$$
   \dim(C\cap V_S)=\dim(C^\perp\cap V_S)
    =\max\{e(S),\,N(S)-m+e(S^c)\}=:h(S)                         \tag{3}
$$
simultaneously for every set $S$. Here $\perp$ is for the
ordinary dot product.

For each occurrence of $T$, choose one coordinate at each site
in $T$ and take the vector with ones there and zero elsewhere.
Give every occurrence its own coordinates. Let $E$ be the span
and $E'$ a second copy on disjoint coordinates. Then
$E\perp E'$, both have dimension $r$, and each intersects
$V_S$ in dimension $e(S)$. Choose an $m$-space $C$ uniformly
between $E$ and $(E')^\perp$. In the quotient $(E')^\perp/E$
this is a uniform $(m-r)$-space in dimension $2(m-r)$.

The image of $(E')^\perp\cap V_S$ in that quotient has
dimension
$$
                N(S)-r+e(S^c)-e(S).
$$
Indeed the rank of the restrictions of $E'$ to $S$ is
$r-e(S^c)$ and the kernel of the quotient there is $E\cap V_S$.
If $N(S)-m+e(S^c)\le e(S)$, the image has dimension at most
$m-r$. Except with probability at most $1/(q-1)$ the random
space avoids its nonzero vectors. Count lines in the image,
at most $(q^{m-r}-1)/(q-1)$, each included with probability
$1/(q^{m-r}+1)$ when $m>r$. If $m=r$ there is nothing to avoid.
On success $C\cap V_S=E\cap V_S$. The same argument applies
to $C^\perp$ with $E,E'$ exchanged. A union bound gives
simultaneous success.

For the opposite inequality use success on the complement and
$$
   \dim(C\cap V_S)=N(S)-m+\dim(C^\perp\cap V_{S^c}).
$$
This follows by projecting $C$ on $S^c$. It proves (3) on
both sides.

More generally (3) holds given **any** two orthogonal
$r$-spaces $E,E'$ whose intersections with $V_S$ both have
the specified dimensions $e(S)$ for every $S$. The coordinate
budget per occurrence only served to construct one such pair.
[Matroid erasures](MATROID-ERASURES.md) uses this version.

### From the codes to a state

Use
$$
        |C\rangle=|C|^{-1/2}\sum_{x\in C}|x\rangle .
$$
The shifts indexed by $C$ and phases indexed by $C^\perp$
stabilize this state. For a field of characteristic $p$, use
phases $\exp(2\pi\mathrm i\operatorname{Tr}_{q/p}(v\cdot x)/p)$.
The rank-one projection is the average of the products of
these shifts and phases. Indeed the phase sum first restricts
to $C$, by nondegeneracy of the trace pairing. On tracing
down to $S$ only products supported inside $S$ remain. These
give a normalized projection of rank $q^{N(S)-2h(S)}$ since
there are $q^{2h(S)}$ such products and only the identity
has nonzero trace. Thus the entropy in base $q$ is
$$
                        N(S)-2h(S).                             \tag{4}
$$
Equation (1) holds just when $h(S)=h(Y)$, by inclusion of
the supported subspaces.

### Sufficiency and the three rules

The linear system (2) has rational data. Take a rational solution
and clear denominators. Regard its nonnegative integers as
multiplicities and set $N_i=2Lw_i$ with $L\ge\max(1,r)$.
For $w(S)<W/2$ the shortfall $m-N(S)$ is at least $L$ and
so $h(S)=e(S)$. At equality use the balance in (2). This
proves Theorem 2 for $D=q^{2L}$. In fact the construction
turns the prescribed rational vector $e$ into a proportional
vector of **entropy deficits** $N(S)-S_q(\rho_S)$ simultaneously
on all small sets. Here $S_q$ denotes von Neumann entropy in
base $q$. The necessity proof used purity instead of entropy.

To get Theorem 1, put one occurrence on each minimal
nonuniform set of weight at most half. On every balanced
cut the two counts are both zero or both positive by rule 3.
Raise the smaller count to the larger by adding copies of
the half with the smaller count. This changes no other balanced
cut and no smaller set. Thus $e(S)=0$ exactly at the desired
uniform sets up to half, and (2) balances.

One can take $q$ to be a power of any prime $p$. For any
larger exponent of $p$ leaving at least $W$ available field
elements in the extra factor, tensor with a state on that
factor uniform on every set of weight at most half. Such a
state is the uniform superposition of evaluations at $W$
distinct points of polynomials of degree below
$\lfloor W/2\rfloor$, grouped according to the $w_i$. Each
small set is uniform by interpolation, with off-diagonal
terms killed because the complement determines the polynomial.
The remaining answers do not change. For a composite base
use this construction at each prime separately and tensor.
All linear codes over extension fields expand to linear codes
over the prime fields. In particular, for any base and fixed
profile one can take **every sufficiently large block length**.

### A simultaneous witness for nonimplications

There is a single linear-code state satisfying any feasible
list of required splittings and failing every other split that
they do not imply. For each nonimplication take a solution
of (2) with the offending difference positive, then sum these
solutions. The equations are homogeneous and no nonnegative
difference decreases. If the list of failures is empty, take
zero. Thus if the positive requirements force a disjunction
of splittings, they force one of them.

## Erasure patterns

Let each of $n$ sites have dimension $D$. Any quantum code
subspace of dimension $K$ can be described by the pure state
$$
        \frac1{\sqrt K}\sum_{x=1}^{K} |x\rangle_R |v_x\rangle,
$$
where the $v_x$ are orthonormal code vectors and $R$ has
dimension $K$. Conversely a pure state with uniform $R$ gives this
description in any fixed reference basis. A known erasure of $B$
is exactly correctable if and only if
$$
                     \rho_{RB}=\rho_R\otimes\rho_B .              \tag{5}
$$
Indeed a decoding isometry recovers a pure pair independent
of $B$. Conversely, diagonalize $\rho_B$. Expand each $v_x$
in that eigenbasis. Equation (5) says the coefficient vectors,
divided by their positive Schmidt coefficients, are orthonormal
over both the input and eigenvector indices. Decoding on $B^c$
sends them isometrically to the corresponding pairs of indices
and discards the eigenvector index.

Now let $1\le b<n/2$ and $K=D^{n-2b}$, so the reference
has weight $n-2b$. Theorem 2 reproduces **every** joint pattern of
correctability of erasures of size at most $b$, together with
uniformity of all physical marginals of the normalized code
projection. Indeed $RB$ has weight at most half when $|B|\le b$,
and a physical set of more than $n-b$ sites cannot be uniform.
In particular one can test whether recovery at this dimension
forces uniformity on a specified lost group. Use $R$ as one
site. Add $e(A)\ge1$ to require a nonuniform marginal
on $A$ and test for infeasibility. The enlarged alphabet construction can use binary
linear codes after grouping qubits, even if the initial code
had no stabilizer description.

For a family $\mathcal E$ of required $b$-sets and $|A|\le b$
one can use only variables $a_T\ge0$ on physical sets of size
one through $b$. Uniformity of $A$ is forced in all dimensions
if and only if the following system has **no** solution.
$$
           e(A)\ge1,\qquad e(B)\ge e(B^c)\quad(B\in\mathcal E),
$$
where $e$ sums these variables on subsets and $B^c$ is the
physical complement. Indeed in a witness to nonuniformity
the full sums of (2) on $B$, $RB$ and $B^c$ agree.
Discarding reference variables and sets of size above $b$
only reduces the last of these physical sums. Conversely
raise the smaller count on each balanced pair by adding a
variable on that half itself. For $B\in\mathcal E$ this only
raises $e(B^c)$, so preserves (5). The reference stays uniform.

### Any selection of erasures at the boundary

**Theorem 3.** Let $\mathcal A$ be any nonempty family of
physical sets of size at most $b$, closed under taking
subsets. At dimension $D^{n-2b}$ a code exists with
**exactly** $\mathcal A$ as its correctable sets, for
all sufficiently large powers of any fixed base.
All physical sets of size less than $n-b$ are uniform.
A physical $(n-b)$-set is uniform precisely when its
complement belongs to $\mathcal A$.

Apply Theorem 1 prescribing the following uniform sets.

* Every physical set of size below $n-b$.
* $RB$ for $B\in\mathcal A$.
* $B^c$ for members of $\mathcal A$ of size $b$.

These satisfy all three rules. Every balanced cut has one
side $RB$ for a $b$-set $B$. Thus $R$ is uniform, and (5)
holds at sizes through $b$ exactly on the specified members.
In the construction with $D=q^{2L}$, a set of size
$b+1\le n-b$ has entropy deficit at most $2r\le2L$ in base
$q$, with $r$ the number of occurrences after balancing.
Independence from $R$ would require joint entropy at least
$2L(n-b+1)-2L$. The remaining $n-b-1$ sites have capacity
$2L(n-b-1)$. This excludes all erasures of size $b+1$
and larger by inclusion. Tensoring to increase the exponent
preserves failures by tracing out the other factor. It
preserves successes by (5).

The proof also shows that any feasible specification at
sizes through $b$, with arbitrary feasible instructions on
uniformity of physical sets, can be realized with every
larger erasure failing. Another realization could correct
larger erasures.

### When can one store strictly more?

**Theorem 4.** Let $\mathcal E$ be a nonempty family of
$b$-sets. A code correcting every member can have dimension
strictly above $D^{n-2b}$ for some $D$ exactly when the
family is pairwise intersecting. For an intersecting family
write $e(S)$ for the number of members contained in $S$
and $\Delta$ for the maximum through a site. Put
$$
 L=\max\{2,\Delta, 1+\max_{|B|=b-1}e(B^c),\ \max_{|B|=b+1}e(B)\}.
$$
For all sufficiently large prime powers $q$ and $D=q^L$ one
can attain rate $\log_D K=n-2b+2/L$ with exactly the
correctable sets of size below $b$ and the members of
$\mathcal E$. This gives a gain at least $2/(|\mathcal E|+1)$.

Two disjoint allowed losses give the
[entropy upper bound](CIRCULAR-STATES.md#optimality-for-known-missing-arcs).
Every correctable $b$-set above that rate must have a
**nonuniform** marginal. Otherwise
$\log_D K+b=S_D(RB)=S_D(B^c)\le n-b$.

Conversely, use $N_i=L$ at each physical site,
$N_R=(n-2b)L+2$ at the reference and $m=(n-b)L+1$.
At each site reserve one coordinate per member through it.
Give $E$ one row per member with ones on its assigned
coordinates. Use the very same coordinates for $E'$ with
nonzero entries summing to zero, possible over a sufficiently
large field for $b\ge2$. For $b=1$ there is a single member.
Use two separate coordinates, one per copy. The spaces are
orthogonal with supported dimensions $e(B)$ on $B$ and $RB$.

Counting members meeting and missing any $(b-1)$-set gives
$|\mathcal E|\le (b-1)\Delta+L-1\le bL-1$, so (3) gives
$h(R)=0$. The first term of both maxima for $h(B),h(RB)$
is $e(B)$ and the second terms differ by $N_R>0$. Therefore
(5) holds just when
$$
            e(B)\ge (|B|-b)L+1+e(B^c).
$$
For $|B|=b-1$ the right side is nonpositive. At size $b$ the
selected sets have $e(B)=1$ and $e(B^c)=0$ and all others
fail. At size $b+1$ the left side is at most $L$, the right
side at least $L+1$. Use inclusion for the remaining sizes.
For the [seven lines of the Fano plane](MATROID-ERASURES.md#the-seven-fano-lines)
this gives the sharp gain $2/3$.

For any family in Theorem 3 of maximum size $b$, tensor one
code realizing that exact family with arbitrarily many copies
of any code correcting the members. The correctable families
intersect by (5). Thus the supremum is unchanged by imposing
all the failures. In particular a strict improvement with
those failures is possible exactly when the members of size
$b$ intersect pairwise. The supremum can fail to be attained.
See [matroid erasures](MATROID-ERASURES.md#attaining-the-upper-limit-with-prescribed-failures).

### A test using just the disjointness graph

Join two allowed $b$-sets by an edge if they are disjoint.
Suppose this graph is connected and has an edge. At the
upper bound the following are equivalent.

* For every $D$ and every code of dimension $D^{n-2b}$ correcting
  the family, its normalized projection is uniform on every member.
* **No two sites meet all the sets.**

The counterexample when two sites suffice only requires a
sufficiently large choice of $D$.

Indeed for an edge $A,B$, equality in the entropy proof
says that the marginal on $B^c$ is the marginal on $A$
tensored with identity divided by dimension on the rest.
Here and below complements are among the physical sites.
Let $L(A)$ be the sites of $A$ where (1) fails within $A$.
Then $L(A)=L(B^c)$. Also $A$ is uniform iff $B$ is uniform
because their entropies agree. If any one is nonuniform they
all are. At the ends of a path of length two the sets $L$
coincide. Starting at one edge, choose a site from each of
its two nonempty $L$ sets. Connectivity puts at least one
of those sites in every vertex of the graph.

Conversely if two sites meet all the sets, every set contains
just one of them, by existence of a disjoint neighbour. Fix
these two sites in pure states and use on the other $n-2$
sites an ordinary code correcting any $b-1$ erasures at
dimension $D^{n-2b}$. Such a code exists over sufficiently
large fields by the uniform pure state on the reference and
the remaining sites used above. This gives nonuniform
marginals. In the circular problem with $n>2b$ the graph
is connected since shifting an arc by $b$ or $b+1$ gives a
disjoint arc. Two sites cannot meet all length-$b$ arcs.
The argument recovers the rigidity on the circle.

## How big must the blocks be?

There is a smaller construction for arbitrary choices on a
single layer. Count qubits per site, restricting the lower bound
to stabilizer states or stabilizer codes.

* On $2s$ sites, one can prescribe exactly the balanced cuts
  with maximal entanglement, with every smaller set uniform,
  using $O(2^s\log(2s))$ qubits per site. Some prescriptions
  require $\Omega(2^s/s^{5/4})$ in the qubit stabilizer class.
* For Theorem 3 with all smaller losses correctable, the worst minimum
  among qubit stabilizer codes with equal site sizes lies between
  $c\sqrt{\binom nb}/n$ and
  $O(n^{5/2}\log(2n)\sqrt{\binom nb})$. These determine the
  exponential rate for stabilizer codes whenever $b\to\infty$, in the
  sense that the logarithm is $(1/2+o(1))\log\binom nb$.
  Indeed $\log\binom nb/\log n\to\infty$ by comparing with
  $\binom nk$ for every fixed $k$.

For the lower bounds, there are at most $2^{(2N+1)N}$
stabilizer codes on $N$ specified qubits. List up to $N$ signed
Pauli generators, padding with identities. Summing over smaller
lengths changes the count by at most a factor $N$. There are
$2^{\binom{2s}s/2}$ choices of the balanced cuts and
$2^{\binom nb}$ choices of the erasures. Compare logarithms and
use $\binom{2s}s=\Theta(4^s/\sqrt s)$.

### Prescribing exactly the singular halves

Work with $2s$ sites indexed from zero, and use zero to
choose the representative of each balanced cut. Prescribe
any list $\mathcal B$ of halves containing zero that should
be **nonuniform**. Use a field
of size $q$, the smallest power of two greater than $4s$.
We construct a matrix $G$ of width $2s d$ and height $s d$,
with $d$ columns per site. The rank of the columns on $S$ is
$$
 \begin{cases}
  d|S| & |S|<s,\\
  sd-{\bf1}_{S\in\mathcal B} & |S|=s,\\
  sd & |S|>s .
 \end{cases}                                                       \tag{6}
$$
Use the state of its row space as above. The entropy in base
$q$ of the reduction on $S$ is
$\operatorname{rank}G_S+\operatorname{rank}G_{S^c}-sd$ by
counting the two supported subspaces separately. Thus precisely
the listed balanced cuts lose one unit of entropy. A site holds
$d\log_2 q$ qubits.

Write each $S\in\mathcal B$ as the disjoint union
$\{0\}\cup A\cup B$, choosing the split separately for each
entry. Let $\mathcal L,\mathcal R$ contain all subsets of the
chosen $A$'s, respectively $B$'s, including the empty set.
Write $l=|\mathcal L|$, $r=|\mathcal R|$, $d=l+r$.
The empty list can simply use an ordinary Vandermonde matrix.

Choose distinct nonzero points $x_0,x_j,x'_j$ for $j>0$.
Use column $v(x)=(1,x,\ldots,x^{s-1})^T$. For each subset
$P$ use the matrix with points $x'_j$ on $P$ and $x_j$
elsewhere. Let $U,V$ be the direct sums of these matrices
over $\mathcal L,\mathcal R$ respectively, grouping columns by
site. Let $J_l$ insert a vector of length $l$ by multiplying
each component by $v(0)$ in its own block. Let $\Pi_l$ select
the column coordinates at site zero, one per block. Define
$J_r,\Pi_r$ likewise. Use
$$
          G=\begin{pmatrix}
              U&J_l{\bf1}_l{\bf1}_r^T\Pi_r\\
              J_r M\Pi_l&V
             \end{pmatrix},                                      \tag{7}
$$
with $M$ an $r$ by $l$ matrix.

Any $s$ sites excluding zero give an invertible restriction.
Every larger set contains such a restriction, so in particular
$G$ has full row rank. For fewer than
$s$ sites the columns are independent. Indeed a combination
of the first block of columns that cancels the top right
contribution must give a multiple of $v(0)$ in each block.
The additional point zero is independent of the selected
points, so those coefficients are zero. Then independence
in $V$ finishes the argument.

For $|S|=s$ containing site zero put
$$
 u(S)=\Pi_l U_S^{-1}J_l{\bf1}_l,\qquad
 v(S)=\Pi_r V_S^{-1}J_r{\bf1}_r ,
$$
where selectors on restricted columns keep the same meaning.
Eliminate the first block of variables and use the rank-one
upper right block. The matrix $\Pi_r V_S^{-1}J_r$ is diagonal
since each layer acts separately. The nullity is one if $v(S)^T M u(S)=1$
and zero otherwise. By interpolation the entry of either
vector at $P$ is
$$
    f(S)\prod_{j\in P\cap S}a_j,\qquad
    f(S)=\prod_{j\in S\setminus\{0\}}\frac{x_j}{x_j-x_0},\qquad
    a_j=\frac{x'_j/(x'_j-x_0)}{x_j/(x_j-x_0)}\ne1 .
$$
For a chosen $A$ take the alternating sum of the entries
over $P\subseteq A$ with signs $(-1)^{|A|-|P|}$. Denote
this linear form by $D_A$. It gives
$$
     D_A u(S)= f(S)\,{\bf1}_{A\subseteq S}\prod_{j\in A}(a_j-1).
$$
The same holds on the right. Thus $(D_B v(S))(D_A u(S))$
vanishes except on the specified half, where it is nonzero.
Sum these bilinear forms, each divided by its value on its
own half, to obtain $M$. This proves (6).

With a fixed split of the $2s-1$ nonzero indices into groups
of sizes $s-1,s$, we have $d\le2^{s-1}+2^s$. This proves the
first upper bound.

### Prescribing erasures with a small reference

For Theorem 3 with all smaller losses correctable take $s=n-b$. Of the $2s$ sites let $n-2b$
form the reference, including site zero. We care about halves
consisting of the whole reference and $b$ physical sites.
In the preceding construction use the other reference points
as fixed points. They enter $f(S)$ and never need to vary.
For each failing $b$-set partition its physical sites as
$A,B$. The product of the two differences now selects just
that half **among the halves containing the reference**.
Other halves need no rank prescription. The rank conclusions
for smaller and larger sets are unchanged. A physical set
of $b$ sites is uniform. Its union with the reference is
uniform exactly on success, as required by (5). The deficit
at any balanced cut is at most one. This excludes recovery of
$b+1$ erased sites by the same entropy comparison as before.

For each target split off $a=\lfloor b/2\rfloor$ of its sites
in one of the $n$ cyclic windows of length $\lfloor n/2\rfloor$.
This is possible since the mean count differs from $a$ by
less than one and a shift changes the count by at most one.
Use the remaining $b-a$ sites for $B$. Hence, putting
$h=\lfloor n/2\rfloor$,
$$
 d\le n\left(\sum_{i=0}^{a}\binom hi+
       \sum_{j=0}^{b-a}\binom{n-h}j\right).
$$
Each sum is at most $(n+1)$ times its last term since
$a\le h/2$ and $b-a\le(n-h)/2$ by $b<n/2$ and rounding. The last
terms have product at most $\binom nb$ by counting subsets,
and their ratio in either order is at most $n$ by cancelling
factorials. This gives the second bound.

The reference marginal is uniform. The code on the physical
sites can be taken to be a binary stabilizer code. Indeed
the uniform superposition over the row space expands in a
binary basis to one over a binary linear code. Tracing out
the reference leaves a normalized projection defined by
the stabilizers supported on the physical sites.

## Scope

The dimension is allowed to grow. The three rules alone
cannot be used for single qubits. For example, a four-qubit
pure state with every pair uniform would give a three-qubit
code correcting any one erasure at the bound, contrary to
the [odd case](CIRCULAR-STATES.md#optimality-for-known-missing-arcs).
The pattern in Theorem 2 only asks (1) up to half. Larger
erasures can impose arithmetic constraints, as in the
[seven-site examples of Song and Cao](https://arxiv.org/abs/2610.18905).

The manuscript is `marginals.tex`. Run `./check.sh marginals balanced`
for finite checks of the linear construction and erasure
patterns, including every one of the $1\,450$ nonempty
downward-closed families through size two on five sites and
a matrix realizing the Fano gain. The proofs in this
note are written arguments.
