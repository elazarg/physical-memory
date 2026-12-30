# One set of measurements for many entanglement cuts

Five laboratories share a pentagon graph state. There is one qubit
at each site in the cyclic order $h,a,b,c,d$. All 32 amplitudes have equal size. At a binary string $x$ the sign is
$(-1)^{\sum_{ij}x_i x_j}$, summed over the five edges.

Lab $h$ must measure and send its outcome **before learning the teams**.
The other four, called terminals, will join up in two teams of two.
Within each team the qubits can meet. How many Bell pairs can
the teams extract with certainty?

| Measurement at $h$ | $ab$ against $cd$ | $ac$ against $bd$ | $ad$ against $bc$ |
|---|---:|---:|---:|
| $X$ | 2 | 2 | 1 |
| $Y$ | 2 | 1 | 2 |
| $Z$ | 1 | 2 | 2 |
| Joint basis on two copies at $h$ | 4 | 4 | 4 |

Each two-qubit reduction of the initial state is maximally mixed.
Every cut above allows two pairs per copy, whichever side includes
the helper. Any two requests are possible together. Serving all
three on one copy, even by an arbitrary measurement, would give a
pure four-qubit state maximally entangled across all three balanced
cuts. [There is no such state](https://arxiv.org/abs/quant-ph/0005013).
The last line uses the joint eigenbasis of $X\otimes Z$ and
$Z\otimes Y$.

## Count the crossings

A fixed pure stabilizer state on systems of prime dimension $p$
is shared among a finite set of labs. Each may hold any number
of systems. A fixed set $D$ of terminals keeps its registers.
All the other labs, called helpers, measure locally on $r$
copies. One classical word from each helper arrives, with no
communication among helpers. Each lab can act jointly on all
its shares. Neither motion nor timing is a variable.

Write $s(U)$ for entropy in base $p$ of the labs in $U$ in
a single copy. A split $A\mid B$ of $D$ has value
$$
       d(A\mid B)=\min\{s(U):U\cap D=A\}.
$$
This minimizes over the helpers' assignments to the two sides of
the cut. By flatness of stabilizer spectra and the Schmidt rank
bound, $rd$ is an upper bound on the entropy across this split
after any product of local rank-one projections at the helpers.

Two splits **cross** when all four intersections of sides are
nonempty. For a nonempty family of requests let $c$ be the
largest size of a pairwise crossing subfamily.

**Theorem.** Every such state, with any number of helpers, admits
fixed stabilizer bases leaving a pure state on $D$ attaining
$rd$ for every requested split on every possible branch if
and only if
$$
                         p^r\ge c.
$$
This is a worst case for each given family. Below the threshold,
one state defeats even a single product of arbitrary local
bras. The teams must be able to extract the pairs deterministically.
They choose just one of the splits in a run.

* A tree with terminals at its leaves can supply any number of
  edge splits with one copy. Any family with $c\le2$ also needs
  only one.
* For splits into two arcs of a circle of $t$ terminals the
  threshold is $\lfloor t/2\rfloor$. Draw the chords joining
  the two gaps of each split. Pairwise crossings require distinct
  endpoints, and one can pair opposite gaps on any even subset.
* For **all** splits of $t$ terminals the threshold is
  $\binom{t-1}{\lfloor t/2\rfloor-1}$ by the
  [bound on qualitatively independent sets, Theorem 8.1](https://www.renyi.hu/~ohkatona/paper_158.pdf).
  For instance take all sides of size $\lfloor t/2\rfloor$
  containing a marked lab. For qubits the worst numbers of
  copies for $t=4,5,6,7,8,9$ are $2,2,4,4,6,6$.

The classical **multiflow locking theorem** of Karzanov and
Lomonosov has exactly the one-copy qubit threshold. For any
network one fractional packing of paths can meet all the
requested minimum cuts if and only if no three splits pairwise
cross. See [Hirai](https://doi.org/10.15807/jorsj.53.149).
For a star with four unit edges, each path joining two leaves
crosses two of the three balanced splits. The two units of
paths can supply only four of the requested six. Scaling
all capacities together keeps that deficit in proportion.

## Choosing the bases

Here is the argument when the terminals are fixed. See
[the companion manuscript](../papers/FOLLOWUPS.md) for the
proof allowing different terminal sets.

Use $K=\mathbb F_q$ with $q=p^r$. Combine the copies in a basis
$e_i$ with $\lambda(e_i e_j)=\delta_{ij}$ for a nonzero
$\mathbb F_p$-linear functional $\lambda$. In odd characteristic
scale the trace to make the determinant a square, using
surjectivity of the norm. In characteristic two the trace
form is nonalternating. The labels of the $r$-copy stabilizer
group are then the scalar extension $L$ of the original label
space. They form a Lagrangian in the direct sum of the local
symplectic spaces $V_i$. A label is a shift and a phase,
and the symplectic form is their commutator pairing. The
physical pairing uses $\lambda$, which gives the same
orthogonality on $K$-linear spaces by scaling.

Entropies in base $q$ are now numerically $s$.
For $m(U)$ coordinates in $U$ and $V_U=\bigoplus_{i\in U}V_i$,
$$
                  s(U)=m(U)-\dim (L\cap V_U).
$$
Tracing out the rest retains just those stabilizers.

Process each helper $v$ one $K$-coordinate at a time. If $m$
coordinates remain there, $V_v$ has dimension $2m$. For each
set $U$ omitting $v$ put
$$
 W(U)=\operatorname{pr}_v(L\cap V_{U\cup\{v\}}),\qquad
 \dim W(U)=m+s(U)-s(U\cup\{v\}).
$$
These are the labels at $v$ represented on $U$ by a stabilizer.
Measuring a line $z$ in $V_v$ gives the new label space
$((L\cap z^\perp)+z)/z$ in $z^\perp/z$. Only the phases
depend on the outcome. The entropy of $U$ drops by at most
one, and can drop only if $z\subseteq W(U)$. By purity we
may orient each cut with $v$ outside. It suffices to avoid
all the spaces $W(U)$ of **tight** cuts, those achieving the
minimum for some requested split in either orientation.
They have dimension at most $m$.

**Key step.** Retain distinct inclusion-maximal nonzero
$W(U)$ of tight cuts. If two are nonorthogonal, their splits
must cross.

1. For nested terminal sides, the intersection and union of
   the cuts are tight by submodularity. The space from the
   union contains both, impossible for distinct maximal ones.
2. For disjoint terminal sides or sides with union $D$, the
   differences $U\setminus T,T\setminus U$ are tight for
   the same two requests, possibly swapped. Indeed
   $s(U)+s(T)\ge s(U\setminus T)+s(T\setminus U)$ by
   submodularity and purity, and both minima are already
   attained on the left. Apply this inequality again with
   $v$ added to $U$ and subtract the equality. The dimension
   formula gives $\dim W(U)\le\dim W(U\setminus T)$, so
   the two spaces agree. Representatives supported off $v$
   on disjoint sets must commute at $v$.

Take a maximal collection of pairwise nonorthogonal retained
spaces. There are at most $c$. Every other space is covered
by the perpendicular of one of them. For each selected $W$,
$$
                        |W\cup W^\perp|\le q^{2m-1}.
$$
A line lies in its perpendicular. For dimension at least two,
both spaces have dimension at most $2m-2$. Even $q$ such unions
cannot cover $V_v$ because all contain zero. Choose an uncovered
line and repeat. The lines in successive quotients lift to
one basis measurement per helper, fixed before any outcomes
are known.

For differing terminal sets each request $A\mid B$ leaves
$A\cup B$ unmeasured. Two requests are compatible if after
orienting them we have $A\subseteq C$ and $B\supseteq D'$
for the two sides $C,D'$ of the other request. Otherwise they
cross. At each lab count the largest pairwise crossing family
among the requests where it assists. Having $q$ at least
every such count **suffices**. The proof keeps the measured
Lagrangian in the position of an earlier helper, between
zero and the full space in the ordering of cuts. This lets
the same submodularity comparison apply to trials with
different earlier measurements. Sharpness for individual
families of partial splits is open.

## Why fewer copies can fail

Take $k=c$ pairwise crossing splits and $b$ helpers holding a
qudit each. In the helper space $E=\bigoplus_{i=1}^b\mathbb F_p^2$
specify one $b$-dimensional space $W_j$ per split with
$$
               \dim(W_j\cap E_U)\le |U|
$$
for each subset of helpers $U$. We can arrange for $W_j$ to
consist of exactly the helper labels represented on $A_j$,
with $W_j^\perp$ represented on $B_j$.

Indeed prescribe one stabilizer per basis vector on each side
with that helper part and terminal part confined to its side.
Add generators with unrestricted terminal parts whose helper
parts span $E$. For each pair with nonzero symplectic product
on the helpers, put a cancelling shift and phase on a fresh
qudit at a terminal allowed to both. Such a terminal exists
because the splits cross, and opposite sides of the same
split have orthogonal prescriptions. Extend the resulting
isotropic span to a Lagrangian. Commuting with the opposite
side forces the desired projections to be exact. The helpers
together are maximally mixed. Also
$$
       s(A_j\cup U)=s(A_j)+|U|-\dim(W_j\cap E_U),
$$
so $s(A_j)=s(B_j)=d_j$.

For odd $k$ use $b=k+1$ helpers, and for even $k$ use $b=k$.
Partition the complete graph on them into $b-1$ perfect
matchings. Use one split per matching. On each matched pair
allow two identical labels, independently of the other pairs.
For the remaining split in the even case use all phase labels.
These spaces obey the dimension condition.

Project the helpers onto arbitrary local unit vectors on their
$r$ copies. To attain $rd_j$ the reduction on $A_j$ has to stay
unchanged. It is already uniform on a support of that log rank
and projection cannot enlarge the support. For a stabilizer
$P_w\otimes Q$ with helper label $w\ne0$ and terminal operator
$Q$ on $A_j$, the conditional expectation of $Q$ is the
expectation of $P_w^{-1}$ in the product of the projection
vectors. This follows from maximal mixing on the helpers.
Its original expectation was zero.

Consequently **no two helpers' vectors can have nonzero expectation
on the same nonidentity Pauli**. The matching containing that pair
would witness the change. In the even case they must all avoid
the $q-1$ nonidentity phase labels as well. Each vector has
at least $q-1$ nonidentity labels with nonzero expectation by
Pauli orthogonality and purity. Thus
$$
                      (k+1)(q-1)\le q^2-1,
$$
forcing $q\ge k$. At equality all nonzero expectations have
modulus one, forcing stabilizer vectors. For $q<k$ the sum of
entropy losses in bits across the $k$ splits on every branch
is at least $(k+1)(k-q)/(4(q+1)^2\ln 2)$ by the quantitative
version in the manuscript.

## A helper who does not know the state

With just one helper holding $m$ qudits per copy the exact
worst number of copies over all terminal lists and states
is **$2m$**. The measurement basis can be fixed independently
of the resource. To see this, arrange a helper Pauli label
as a $2m$ by $r$ matrix over $\mathbb F_p$, one column per
copy. For a minimizing side the possible columns lie in a
single space of dimension at most $m$. A Lagrangian whose
nonzero labels all have rank above $m$ preserves every
minimum.

At $r=2m$ take a row $g$ listing a field basis of $K$ and
the $2m$ rows $g^{[i]}$ obtained by raising each entry to
$p^i$. They form a basis over $K$ by the polynomial root
bound. Pair each row only with the opposite row $m$ steps
away, cyclically, using value $\alpha^{p^i}$ from row $i$
where $\alpha^{p^m}=-\alpha\ne0$. This is a nonsingular
alternating form. Its matrix in the original coordinates
is over $\mathbb F_p$ by Frobenius invariance. Make it
standard by a change over $\mathbb F_p$. The first $m$ rows
span the desired Lagrangian. A nonzero combination evaluates
a linearized polynomial with kernel dimension at most $m-1$
on the field basis. For every $r\ge2m$ see
[Matsumoto and Özbudak, Theorem 5.4](https://arxiv.org/abs/2612.30645).

For necessity prescribe **all** $m$-dimensional spaces in
the preceding construction, now with one lab holding the
$m$ helper qudits together. Only the empty and full helper
sets enter the dimension test. A successful vector would
have zero expectation on every nonidentity Pauli of rank
at most $m$. In particular its reduction on any $\min(r,m)$
whole copies would be maximally mixed. For $r<2m$ that is
more than half the systems, impossible for a pure state.

For several potential helpers of sizes $m_i\ge1$, a universal
choice is possible on $\prod_i(2m_i)$ copies. Take successive
extensions of degrees $2m_i$. Apply the same threshold construction
at step $i$ over the previous field. If lab $i$ assists, it takes
the minimum over its two possible placements in each cut. If it
keeps its registers, just extend scalars. Either way the new labels
are linear over the larger field independently of the outcomes.
The bases act at different sites and can all be measured at
once. The following refinement gives the exact answer through
three helper qubits.

## Several helpers with unknown state

Let $M=\sum_i m_i$ and $m(I)=\sum_{i\in I}m_i$. **At least $2M$
copies are necessary.** For three qubits in total, six suffice
whether held together, split two and one, or held separately.
The general minimum for prescribed sizes is open.

Here is a criterion for a product of local unit bras to attain
every cut of every pure stabilizer state with these helper sizes.
For helper $i$ take the nonidentity Pauli labels with nonzero
expectation in the corresponding vector. Each label $X_i$ is a
$2m_i$ by $r$ matrix, one column per copy. The exact test is
$$
       \operatorname{rank}\begin{pmatrix}X_{i_1}\\\vdots\\X_{i_t}\end{pmatrix}
                        >m(I)
$$
for every nonempty set $I=\{i_1,\ldots,i_t\}$ and every choice
of one such label per member. For stabilizer vectors the
labels are just their nonzero stabilizers. The whole joint
eigenbasis has the same property.

To prove sufficiency, take a minimizing assignment $AU\mid BT$
where $U,T$ partition the helpers. In $E_U$, the direct sum
of the single-copy label spaces at $U$, let $W$ be the labels
represented by stabilizers on $BT$ together with $U$. For
$S\subseteq U$ the dimension formula gives
$$
        \dim(W\cap E_S)=m(S)+s(BT)-s(BTS)\le m(S).
$$
Project the helpers in $U$ alone. In the stabilizer expansion
of the reduction on $BTU$, each surviving term has helper
columns in $W$. If active on $S\ne\emptyset$, its rank is
at most $m(S)$, impossible. Thus the reduction on $BT$ is
just multiplied by $p^{-rm(U)}$. By the Schmidt decomposition
the projection is a scaled isometry on the support on $AU$.
The same argument applies on the other side. Together they
preserve all normalized Schmidt coefficients.

For necessity, use the crossing construction above for **all**
spaces $W\le E$ with $\dim(W\cap E_S)\le m(S)$ for every $S$.
Use a common terminal and one distinct numbered terminal
on each first side, with a spare terminal on every second
side. Prescribe $W,W^\perp$ on the two sides as before. Their
dimensions may differ. The first side alone still realizes
the minimum by the entropy formula. Its reduction must stay
unchanged, excluding every nonidentity supported tuple with
columns in $W$ by the same expectation argument.

Any violation gives such a space. Among subsets of its active
set minimize stacked rank minus $m(I)$, choosing a nonempty
minimizer $I$ since the empty set scores zero. Take its
column span padded with zeros outside $I$. Intersecting with
$E_S$ gives dimension equal to the rank on $I$ minus the rank
on $I\setminus S$, at most $m(I\cap S)$ as required.
This one state tests all product bras. For $r<2M$, each local
pure vector has some nonidentity expectation on the first
$\min(r,M)$ copies since more than half its systems cannot
be maximally mixed. Stacking them violates the test.

**Six copies.** With three separate helpers use the binary
labels $(x,Ax)$, $(y,By)$ and $(z,Cz)$ for six-bit vectors.
The columns in order, encoded with the first bit least
significant, are
$$
 A=(33,18,12,4,2,1),\quad B=(8,34,20,9,4,2),\quad
 C=(21,44,59,22,13,6).
$$
Symmetry gives three Lagrangians. With one plus two qubits,
use the field with $t^6=t+1$, low coefficient first, and the
orthonormal identification above. Use labels
$(x,58x)$ and $(y,z,2y+8z,8y+6z)$ in shift then phase order,
where integers encode field elements. The two graphs are
again Lagrangian.

Run `./check.sh helpers`. The [check](../checks/helpers_check.py)
tests all stacks in the first construction and all 65 projective
choices of $(y,z)$ against all nonzero $x$ in the second.
Common field scaling preserves binary rank.

There is **no common scalar construction** for three separate
qubits at six copies. A field line has labels $(x,ux)$ with
$u$ outside the binary field. Changing a binary basis of the
row plane changes the slope by adding one and inversion.
There are eleven orbits. Repeating an orbit permits two equal
planes. For every one of the 165 triples of distinct orbits
the check finds representatives $u,v,w$ with $w=u+v$ or $w=uv$.
In the first case use planes spanned by $1$ and each slope.
In the second use $(1,u),(u,uv),(1,w)$. Both give stacked
rank at most three. Compare [matrix widths](WIDTHS.md).

## One unknown input

Let lab 0 hold $rd$ unknown qudits. A group $J$ can keep
its systems, then recover the entire input once the other
words arrive. The exterior labs all behave identically for
any choice of group. Or ask only for a classical answer.
With everyone measuring in the base setting the reader
wants the Fourier outcome on the input. With a chosen group
it wants the standard basis outcome. That group can make a
joint measurement without seeing any exterior words. The
reader knows the setting.

With $k$ possible groups and $p^r\ge k$ both tasks are
possible exactly when every cut separating 0 from all the
members of any one group has entropy at least $d$ per copy.
It suffices to count inclusion-minimal groups.

* Necessity follows from the [uncertainty argument](SWITCHES.md#assigning-all-edges-at-once)
  using half a Bell state as input. Either basis on the
  reference can be predicted with the receiving side and
  the exterior words.
* For sufficiency add $d$ Bell pairs per copy from a reference
  to 0 and **make 0 a helper**. Keep the reference and the
  chosen group. All minimum cuts now have value exactly $d$.
  The resulting common bases give a transfer up to a fixed
  Clifford and known Pauli corrections. The complete base
  readout leaves the reference in one stabilizer basis.
  A fixed Clifford at the input makes it the desired Fourier
  basis. With a chosen group the reader can remove the Pauli
  shifts from its standard basis outcomes.
* For $k>p$ consider terminal pairs $\{a,j\}$ for $1\le j\le k$
  on the $k+1$ terminals $a,1,\ldots,k$. The splits cross
  pairwise. Apply the matching construction, let $d_j$ be
  the resulting minima, and choose $d=2\max d_j+1$. Add
  $d-d_j$ Bell pairs from a new input lab 0 to each $j$.
  The group $\{a,j\}$ has minimum $d$, since any second numbered
  terminal costs more than $d/2$ in extra pairs. The common
  helpers can be measured first. The pairs can lose no entropy
  on any branch if either task is exact. The same obstruction
  forces $p^r\ge k$.

With independent sources of our choice on any network,
place a vertex for each source and an edge for each share.
For qubits, charge log dimension per input qubit at
every edge. With word lengths free the exact asymptotic
condition is that every cut separating the input from
any one receiving group has total budget at least one.
This holds even for vanishing error on the uniform basis
tests. For sufficiency temporarily put Bell pairs on the
edges, rounding up in blocks of $\max(1,\lceil\log_2 k\rceil)$.
Each source vertex has a fixed measurement. Fix one
possible outcome there in the construction, then prepare
the corresponding pure state directly on its shares.
The sources remain independent.

A group operation requires physical access to its shares.
For a single active switch the group is just one lab.
The simultaneous prices of words and shares on general
networks with cycles remain open.

## Every switch pattern on a cycle

One Bell pair per edge of a cycle suffices for two input qubits.
Every lab other than 0 has a separate switch. The reader wants
$X$ if all are off and $Z$ if **any** are on. The reader knows
the settings. At 0 apply
$$
        |uv\rangle\longmapsto (-1)^{uv}|u\rangle |X_v\rangle
$$
and teleport the two qubits in opposite directions. An off lab
makes a Bell measurement. An on lab measures the half facing
the start of the path in $Z$ and the other in $X$.

List the lab outcomes along the path. Put the two teleportation
outcomes at the two ends. A Bell label $(s,t)$ stands for
$2^{-1/2}\sum_x(-1)^{tx}|x,x+s\rangle$, and an on lab reports
$(s,t)$ in order $Z,X$. Add modulo two.

* All off, the answer is $(\sum t,\sum s)$. The Bell constraints
  fix the second teleported coordinate $y=u+\sum s$. In the
  phase $uv+vy$ the two products $uv$ cancel.
* Otherwise the first on lab gives $u$ after adding all earlier
  $s$'s to its first result. The last on lab gives $v$ after
  adding all later $t$'s to its second result. Intermediate
  measurements contribute a scalar independent of the input.

The four bits from 0 and two per other lab are optimal. Omitting
one switch lab leaves the reference in the uniform state since
both continuations are possible. Its word must supply two bits
about the base answer. The word from 0 must change the mutual
information between the reference and the other labs together
from zero to four bits, by exact recovery with the other labs
pooled. A classical word increases it by at most its entropy.

## Checks and sources

Run `./check.sh linking`. The [finite checks](../checks/linking_check.py)
test all 1,024 labelled five-vertex graph states with one fixed
helper. In 132 cases no single Pauli basis preserves all seven cuts.
The two-copy basis above always does. They also test 100 lists of
partial splits, two explicit matching constructions, a four-copy
basis for one helper holding two qubits, 17,408 cuts for two
possible one-qubit helpers on four copies, and the complete effects
of 74,752 records for cycles of lengths three through five.

Compare [linking for graph cut rank](https://arxiv.org/abs/2106.03414),
[multipartite entanglement of assistance](https://arxiv.org/abs/quant-ph/0512247)
and [hypergraph minimum cuts from stabilizer entropies](https://arxiv.org/abs/2002.12397).
The proof gives exact realization of every integral hypergraph minimum
cut function at an explicit scale. Put one GHZ state on each
hyperedge per unit of weight and measure the internal vertices.
The sharp lower bound for arbitrary stabilizer states need not
be sharp for these products of GHZ states.

Claude Opus 5.6 reviewed the mathematical arguments, suggested the
quantitative and rigidity questions and pointed out the classical
locking theorem. The manuscript is a research draft. Independent
review and priority checks are pending.
