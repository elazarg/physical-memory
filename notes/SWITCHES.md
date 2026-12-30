# Who can change a quantum measurement?

A laboratory holds **two unknown qubits**. A reader wants to measure
both in the $X$ basis if all three remote switches are off, or
both in the $Z$ basis if exactly two switches are on. No other setting
is possible. Each laboratory sends one classical word. All positions,
readers, routes and deadlines are fixed. All words arrive, and no
laboratory hears another before sending. The reader knows the
setting in this example. Each switch lab knows just its own bit.

| Source available before the inputs | Minimum bits from the input lab | Bits from each switch lab in the construction |
|---|---:|---:|
| Independent pairs from the input to each switch | 5 | 1 |
| One common quantum source | 4 | 1 |

The small code behind both answers is
$$
                (u,v)\longmapsto (u,v,u+v)
$$
with binary addition. Any two entries give the standard basis
index. Read in the other basis all three entries supply the
correction. Start with three independent Bell pairs. The input lab
adds each entry of the code to its own half of the corresponding
pair, coherently, and reports the three resulting bits and the
two bits from measuring its input in $X$. With a common source
distribute instead
$$
 \frac12\sum_{u,v=0}^1 |uv\rangle_0 |u\rangle_1 |v\rangle_2
                               |u+v\rangle_3 .
$$
Only two additions are needed at the input. Each switch lab
measures its qubit in $X$ if off, $Z$ if on. The reader removes
the reported shifts from the $Z$ results before recovering the
index. With all switches off the three local outcomes flip the
first input result, the second and both respectively.

This is a variation of the [two-laboratory measurement](FOUR-LABELS.md)
with more controllers, one setting for a whole block of qubits and
large message alphabets. Compare [exact implementation with one
exchange](ALGEBRAIC.md). There is no restriction here on which
switch labs may see each other's settings *after* sending.

## The tree theorem

Use any fixed family $\mathcal H$ of nonempty sets of controllers.
The set of switches on is either empty (base) or one $J\in\mathcal H$.
In the base ask for the entire $n$-qubit input at lab 0 measured
in the product Fourier basis. Otherwise ask for the entire input
measured in the standard basis. A controller that can never be
on can still send a word. The reader need only recover the outcome.
If needed, append one bit per controller for the setting.

A source supplies an arbitrary finite-dimensional state to its
specified set of labs. We choose these states before the inputs
arrive. Different sources are independent. Private ancillas, local
randomness and even shared classical coins independent of sources
and inputs are free. No postselection or communication between
senders is allowed.

Suppose the **bipartite incidence graph** of laboratories and sources
is a tree. Every edge $a$ is a share. Its price for a pure source
is the entropy of the share in bits, or we can use its log dimension.
Write $e_a$ and $r_v$ for the budgets of the shares and the words
respectively, per input qubit. Take upper limits as $n$ grows.

**Theorem.** The complete rate region is the projection of the
following linear inequalities, with one real variable per edge.
$$
   0\le x_a\le e_a,\qquad
   r_v\ge {\bf 1}_{v=0}+\sum_{a\ni v}x_a,\qquad
   \sum_{a\in C}x_a\ge1.                                           \tag{1}
$$
The middle constraint is for laboratories. The last is for any
edge cut $C$ separating 0 from **all members of any one** $J$.
A source has no sum constraint. It can distribute different
functions of the same index.

* The lower bound uses only expected prefix lengths with all
  switches off and the input maximally mixed. Exactness at each
  finite $n$ gives (1) directly with normalized costs. The same
  limiting bound holds if the error on a uniform eigenstate of
  the requested basis goes to zero for every promised setting.
* Every solution gives fixed lengths, log dimensions and exact
  measurements for all $n$, with at most a graph-dependent
  additive constant in bits above each scaled budget. Equality
  of effects gives exact joint statistics with any reference.
* Mixed sources can be priced by log dimension or mean share
  entropies in a single pure ensemble for each source. On pairs
  one can optimize the ensemble, so entanglement of formation
  works. Log Schmidt number also works. We make no assertion
  about what particular preassigned states can do.

For pair sources, the two edges of a source have the same paths
through them. Replace both weights by their minimum and draw one
edge. On an independent star this gives
$$
  0\le x_i\le\min(r_i,e_i),\qquad
  r_0\ge1+\sum_i x_i,\qquad
  \sum_{i\in J}x_i\ge1 \quad (J\in\mathcal H).
$$
The least input rate with no other prices is $1+\tau^*(\mathcal H)$
where $\tau^*$ is the minimum sum in the fractional transversal
problem on the right. For all $t$-sets of $k$ switches this is
$1+k/t$ by summing and taking all weights $1/t$. This proves
the first price in the table. One common source needs unit weight
next to the input, giving the second price. If all singletons
can switch on any incidence tree, every edge costs one, and the
minimum total word rate is the number of labs plus the number of
sources.

## Why these weights suffice

Orient all edges away from 0. Write $c$ for the number of edges.
Give each positive edge $m_a=\lceil nx_a\rceil+c$ bits and all
others zero. At every vertex map the incoming index by a separate
binary linear map $G_a$ for each outgoing edge. Start with $n$ bits
$z$ at 0. We want the stacked incoming maps of every switching
set to be injective.

Take independent uniform matrices. If a nonzero $z$ vanishes at
every member of some $J$, take the first edge producing zero
on each of these paths. They form a separating antichain $C$.
For a fixed candidate $C$, condition on all the other matrices.
The parent indices are fixed. If nonzero they all give zero
outputs with probability
$2^{-\sum_{a\in C} m_a}\le 2^{-n-c}$ by (1).
There are at most $2^c$ cuts and $2^n-1$ possible nonzero
inputs, so a single choice of matrices works in all cases.
Compare [random linear multicast](https://doi.org/10.1109/TIT.2006.881746).

At a source with incoming edge $a$ and children $b$ prepare
$$
  2^{-m_a/2}\sum_y |y\rangle_{\rm parent}
                     \bigotimes_b |G_b y\rangle_{\rm child(b)}.
$$
The joint child map can even have a kernel. At a lab with index
$w$ (at 0 use the input), subtract $G_a w$ coherently from each
outgoing source share $y_a$. Report these measured shifts and
the result of measuring the incoming register in $X$ if off,
$Z$ if on. Lab 0 uses $X$.

Conditional on the shifts, every $y_a$ is determined by $z$
and the shifts. The state from an input with reference vectors
$\psi_z$ is
$$
          \sum_z|z\rangle|\psi_z\rangle
                        \bigotimes_{v\ne0}|M_v z+d_v\rangle ,
$$
where $M_v$ is the path product and $d_v$ is computed by the
reader. With all switches off decode the Fourier results $b_v$
as $b_0+\sum_{v\ne0}M_v^\top b_v$. The offsets give only global
signs. Otherwise the active labs' results determine $z$. All
other results can be discarded. This uses coherent linear coding
and Fourier readout as in [quantum network
coding](https://arxiv.org/abs/0908.1457), with no messages between
the labs during the run.

The theorem extends to the character and standard bases of a fixed
finite abelian group $G$ of order at least two. Normalize by
$n\log_2|G|$. Find good matrices modulo every prime dividing $|G|$
by the same proof, then combine their entries by the Chinese
remainder theorem. A nonzero kernel would have a vector of prime
order. On the subgroup killed by that prime the maps are copies of
the corresponding reduction. The reader multiplies the pulled back
characters instead of adding Fourier indices.

## One word pays for both sides

Use base two entropies $S$ for quantum and $H$ for classical
systems. Throughout we replace a lab's procedure by its measurement
with effects $F_a$ indexed by the **actual transmitted word** $a$.
Apply $\sqrt{F_a}$ at outcome $a$ and keep the residual. This
changes no statistics at the other labs and preserves conditional
purity. Refining a word in the lower bound could charge too much.

**Splitting lemma.** Let $Y M E_1\ldots E_k$ be pure. Measure
the $E_i$ locally with words $X_i$ and residuals $D_i$. Put
$$
        u_i=I(X_i:Y X_{>i} D_{-i}\mid M X_{<i}).
$$
For any set $L$ of indices,
$$
\begin{aligned}
 0&\le u_i\le\min(H(X_i),S(E_i)),\\
 \sum_{i\in L}u_i
   &\ge I(X_L:Y\mid M X_{\bar L}D_{\bar L}),\\
 \sum_i u_i
   &\le\sum_i S(E_i)-S(YE)+S(Y\mid D X).
\end{aligned}                                                        \tag{2}
$$
Any or all of the residuals in the middle conditioning may be
omitted. Expand the right hand side in increasing order on $L$.
Move extra conditioning systems from the second argument of
$u_i$ to its conditioning by the chain rule. Discard unused
systems. This proves the middle inequality. The first classical
bound holds since a classical variable has nonnegative entropy
even given a quantum system. For the other bounds,
$$
\begin{aligned}
 u_i &\le I(X_i:Y M E_{-i})-I(X_i:M X_{<i})\\
     &=S(E_i)-S(D_i\mid X_i)-I(X_i:M X_{<i}).
\end{aligned}
$$
Use data processing on the other systems and purity after
measuring just $i$. Sum and subtract at least $S(D\mid X)$
and at least $I(X:M)$ by subadditivity and the chain rule.
Then $S(M)=S(YE)$ and
$S(M\mid X)-S(D\mid X)=S(Y\mid DX)$ by purity.

Suppose $Y,E_1,\ldots,E_k$ are independent before conditioning
on a word $B$ from a lab which retains $M$. Assume $Y M E$
is pure given $B$. Calculate $u_i$ also conditioning on $B$.
Add $I(BX:Y)$ to the last inequality in (2), using
$S(Y\mid BDX)\le S(Y\mid BX)$. We get
$$
 I(BX:Y)+\sum_i u_i
   \le S(Y)+\sum_i S(E_i)-S(YE\mid B)= I(B:YE)\le H(B).           \tag{3}
$$

## Assigning all edges at once

Use half a maximally entangled pair as the input, keeping a
reference $R$. First fix classical coins and pure source ensemble
indices. Write $A_v,D_v$ for the base words and retained systems.
Measure the reference in the conjugate requested basis for the
uniform tests. Denote the errors by $\epsilon_0,\epsilon_J$ and
put $F(p)=h_2(p)+p\log_2(2^n-1)$.

Take a set $T$ containing $J$ and omitting the root. Write $O$
for the other labs. Measure $O$ first. Given $A_O$ the unmeasured
systems $W$ of $T$ and $R D_O$ are pure together. The
[uncertainty relation with quantum memory](https://arxiv.org/abs/0909.0950)
gives
$$
\begin{aligned}
 n-S(R\mid A_O D_O)
 &= n+S(R\mid A_O W)\\
 &\le H(X_R\mid A_O W)+H(Z_R\mid A_O W)\\
 &\le F(\epsilon_0)+F(\epsilon_J).
\end{aligned}
$$
Use the two continuations on $W$ with the same outside data and
apply Fano's inequality. Also
$S(R\mid A_V D_O)\le H(X_R\mid A_V)\le F(\epsilon_0)$
by conditioning and dephasing. Thus
$$
           I(A_T:R\mid A_O D_O)\ge n-2F(\epsilon_0)-F(\epsilon_J).   \tag{4}
$$

Use depth first preorder on the incidence tree, including the
sources. For every nonroot vertex $w$ let $T_w$ be the labs in
its subtree, $P_w,Q_w$ those before and after that interval.
Write $p$ for its nearest strict ancestor that is a lab. On
the edge entering $w$ put
$$
 t_w = I(A_{T_w}: R A_{Q_w}D_{V\setminus(T_w\cup\{p\})}
                                    \mid A_{P_w}D_p).
$$
Set $t_0=I(A_V:R)\ge n-F(\epsilon_0)$.
There are three checks.

1. Move the conditioning to the second argument. The resulting
   information is bounded by that between the subtree words and
   the unmeasured outside, hence by its entropy. The partition
   splits just one source with one share on one side. That share
   has exactly the outside entropy.
2. For a cut take the first edges met on paths to $J$, and let $T$
   be the union of their disjoint subtrees. Expand (4) in order
   of those intervals. In every term all of $P_w$ is outside
   or earlier, and $p$ is outside. All extra conditioning comes
   from the second argument of $t_w$. Hence the sum of the cut
   weights bounds (4) from above.
3. At a lab $v$ put $B=A_v$, $M=D_v$. Take $Y$ to be $R$ and
   the unmeasured systems outside $T_v$. For $E_i$ take the
   whole $i$th child **source** subtree. These groups and $Y$
   are independent before measuring $v$. Use all the words and
   all the residuals of each group in (3). Moving the conditioning
   into the second argument gives $t_v\le I(BX:Y)$ by data
   processing on $Y$. For the edge to child $i$, move just the
   earlier outside words from the conditioning into the second
   argument. This gives a quantity at most $u_i$ by the same
   data processing. Equation (3) proves the local sum bound.

Average over coins and indices, use concavity of $F$ and divide
by $n$. The base conditional entropies cost at most the expected
lengths. We may cap weights at one, so a convergent subsequence
gives (1) simultaneously for all prices and settings.

## Matching subspaces and correlations

Suppose a state on $R E_1\ldots E_k$, with $\dim R=q$, has
perfect predictions of one basis on $R$ by the base measurements
of the $E_i$. For each $J$ it also permits perfect prediction
of a second basis by changing only the measurements in $J$.
The changed measurement may even be joint there. Assume that
only scalars are diagonal in both bases. For example their
overlap graph can be connected.

Purify by $M$ and take $Y=R$ in (2). Given the full base record,
$R$ is pure. Given only $X_{\bar J}$ the state of $R M$ is
diagonal on $R$ in both bases by taking either continuation.
Thus it is maximally mixed on $R$ and independent of $M$.
By (2) the $u_i$ cover each $J$ with weight at least $\log_2 q$,
and
$$
             S(RE)\le\sum_i S(E_i)-\tau^*(\mathcal H)\log_2 q .
$$
For a subspace $L$ with the same matches on every vector, take
the maximally mixed state there to get
$$
       \dim L \le q^{-\tau^*(\mathcal H)}\prod_i\dim E_i.
$$
The star code on the state
$q^{-1/2}\sum_z|z\rangle\bigotimes_i |M_i z\rangle$
makes the exponent sharp for $q=2^n$. For the
[rank lemma for private parity](SOURCE-SIZE.md) take $q=2$
and just the base and the $k$ singleton switches. The other
settings are unnecessary for the dimension bound.

For general correlated controllers in the measurement problem
apply the same entropy bound conditional on the input word $U$.
Unconditionally $R E$ has state $I/q\otimes\rho_E$. Hence
$H(U)\ge I(U:RE)$ and concavity give
$$
   H(U)+\sum_i S(E_i)-S(E)\ge(1+\tau^*(\mathcal H))\log_2 q .
$$
Condition first on any free common coins. For singleton switches
a common GHZ state achieves equality. This bound alone does
not price every member of a group of several input senders.

## Pricing the input word on any graph

Join controllers sharing any source, even one also serving 0.
Keep connected components that share some source with 0. Project
each $J$ to the set of kept components it meets. If any projection
is empty, (4) with $T$ empty rules out vanishing error. Otherwise
the exact input rate is one plus the fractional transversal
number of the projected family, even for vanishing error and
expected lengths. All other words and all sources are unpriced.

For the converse merge each component and simulate disconnected
components at the reader given the setting. The star proof allowed
arbitrary changes of measurement on each touched component.
For the upper bound give one entry vertex of each component its
star coordinate and copy that index on a spanning tree with
independent pairs and identity maps. Every active vertex supplies
the same coordinate after removal of known shifts. Each source
can supply independent pairs to any of its participants.

**Private version.** Give all labs free common classical randomness
hidden from the reader. With the same input price one can require
the full transcript to reveal only the outcome, including its
law, and the record missing any word to have a fixed law.

The other words and randomness can be kept **linear** in block
length. Take a rational optimum of the fractional transversal.
Clear denominators with $D$ and allocate $Dx_i$ distinct
evaluations of a polynomial of degree below $D$ to component $i$.
Take all points distinct over a sufficiently large binary extension
field so the $D$ symbols are determined in every allowed case.
This gives a fixed binary block of $d$ qubits with exactly the
target input rate. Repeat with the same switches. Complete any
partial block with independent maximally mixed qubits. Their
answers in both bases are independent uniform bits.

Stack raw words in matrices with blocks as columns, writing $W$
for the input word and $A_i$ for the others. At setting $\sigma$
decode by $Y=P_\sigma W+\sum_i C_{\sigma,i} A_i$. The input
matrix $P_\sigma$ has full row rank $d$. In the base use the input
Fourier result additively. Otherwise take a fixed left inverse,
using one switched vertex per touched component. Input shifts
vary those coordinates freely.

The labs share an independent uniform invertible binary matrix $G$
on the rows of $W$ and a uniform matrix $H$ the size of $W$. Send
$K=GW+H$ at the input. The others jointly convey
$Q=P_\sigma G^{-1}$ and $Z=\sum_i C_{\sigma,i}A_i-QH$.
At any fixed raw record, $Q$ is uniform of full row rank, $K$
independently uniform, and $Z=Y-QK$. This gives the full simulation.
Both $K$ and $(Q,Z)$ separately have fixed laws.

Use fresh [private simultaneous messages](SENDERS.md) for $(Q,Z)$.
Permute the controllers' bit values independently. At each tuple
of permuted bits the value is a common part $(Q,-QH)$ plus one
local contribution per controller. Have the first controller send
the array of common parts, each masked by the sum of independent
uniform pads, one per controller per cell. Each controller sends
its permuted bit and its own local contributions masked by its
pads in the corresponding slice. Exactly the chosen cell opens.
Each other cell lacks an independent pad. Thus the full transcript
of this step depends only on the opened value. Omit a controller
and either the whole array is gone or every cell stays masked.
The array has constant size in cells for a fixed network. This
construction prices only the input word. With tight controller budgets,
[the price of privacy](PRIVATE-SWITCHES.md) now gives all word rates
for a common source or independent pairs and the tradeoff between
two words for two independent groups with fixed contributions.
The [crossing theorem](LINKING.md) now determines the quantum
share budgets alone on every network with at most one active
switch. It also covers larger switching groups if the members
can meet to act jointly. On a cycle, one Bell pair per edge
serves two input qubits for any pattern of separate switches
and gives optimal word rates. The general private region
and simultaneous prices on arbitrary networks with cycles
remain open.

## Checks

Run `./check.sh switches`. The [finite tests](../checks/switches_check.py)
compare complete effects with integer arithmetic for 22 settings on
four networks and exhaust the affine masking step for two one-qubit
blocks. They also check (2) and (3) numerically on complex
states with residual qubits and all coalitions. These are examples.
The general arguments above use no numerical assumptions.
