# Which laboratories have to share a source?

Use the [parity task](KNOWLEDGE-COST.md#one-reader-of-everything-and-one-for-each-omission).
Sender $i$ receives $x_i\in\{0,1\}$, with every even-weight input possible.
The full external reader learns exactly
$f(x)=(\sum_i x_i/2)\bmod 2$. Every reader missing one word must
still consider every input possible. No pooling is required, since
two different omission readers together see everything. The words
are simultaneous fixed-length classical bit strings. The lengths
may differ. The sites, deadline and routes are fixed and the same
on every play. The [polygon construction](KNOWLEDGE-COST.md)
uses stationary parts, immediate forwarding and unit speed, with
all signals arriving.

A source gives a predetermined subset of senders a finite-dimensional
quantum state independent of inputs. Different sources are independent.
Arbitrary private randomness is free. Only transmitted bits are counted.
A size-$k$ source can also supply independent parts to any subsets of
its participants. There is no postselection or subsequent communication
between senders. The length lower bounds below remain true with
additional common classical randomness.

Write $n\ge3$ for the number of senders, $k$ for the largest
source size, $G$ for the graph joining senders in a common source
and $L$ for the minimum number of bits. Take $G$ connected.
With a common source ($k=n$) the answer is $n$. Otherwise there
are two simple ways to count the extra bits.

* List $\ell$ sources starting at a largest one, each later source
  meeting the union so far and adding at least one sender, until
  everyone is covered.
* Count the blocks of $G$, including each bridge as a block.
  These are the maximal pieces with no separating vertex. If
  there are $m$ blocks put
  $$
        \kappa=\max_{H\text{ a source}}\big(
           |H|-\mathbf 1_{\{H\text{ contains no cut vertex of }G\}}\big).
  $$

**Theorem.** For $k<n$,
$$
 \min(2n-1,\,2n-\kappa+m-1)\ \le\ L\
       \le\ \min(2n-1,\,2n-k+\ell-1).                           \tag{1}
$$
In particular, when the bipartite incidence graph of senders
and nonsingleton sources is a tree, with $m\ge2$ sources, the
answer is exactly
$$
                 L=\min(2n-1,\,2n-k+m-1).
$$
This allows arbitrary branching at senders and sources. It
also holds if each block is served by a source on the entire
block, since contained sources can be supplied independently by
that one. A single bridge counts as one block.

For example, take a source on $k$ senders and attach $r\ge1$
new senders by a tree of pair sources. Each added pair uses
one bit of the saving over the classical cost. The saving is
$\max(0,k-1-r)$ whether the new senders form a path or all
join the same sender. At $k=4$ the sources $1234,345,56$
give ten bits. Here $m=2$, only 5 is a cut vertex,
$\kappa=3$ and $\ell=3$.

When $k=n-2\ge3$ there is a
[complete rule](#when-two-sources-nearly-suffice) even inside a
single block. The answer is $n+3$ if a largest source and
one other meeting it cover everyone. Otherwise it is $n+4$.
Together these results decide every connected pattern on
five senders. The [bound for several separating senders](#separating-several-groups-at-once)
also gives the exact cost for one large source with up to twelve
outsiders attached by arbitrary pairs. With a [generalized GHZ
source](#a-product-vector-at-the-attachment-sites) the same
formula holds for any number of outsiders. The subsequent
[four-label argument](FOUR-LABELS.md#private-parity) gives
the result for arbitrary states and any number of outsiders.
It also solves all networks with [senders on the edges of a
simple graph](FOUR-LABELS.md#senders-on-edges).

| Largest source on five senders | Additional condition | Total bits |
|---|---|---:|
| 5 | Any | 5 |
| 4 | Any | 7 |
| 3 | Two triples cover all five | 8 |
| 3 | No two triples cover all five | 9 |
| 2 | Any | 9 |

For example $123,345$ costs eight while $123,34,45$
and even $123,34,45,51$ cost nine. Here $123$ denotes
one source serving senders $1,2,3$.
[The original argument](KNOWLEDGE-COST.md#the-size-of-a-shared-source)
gives $L\ge 2n-k+1$ when $k<n$, the classical cost $2n-1$
on every connected graph and the cases $k=2,n$.

## Joining sources

Let $K$ be the root source's $k$ senders. Use each subsequent
source $j$ only on the senders it adds and one previous sender
$r_j$ it meets. Write $a(i)$ for the first source serving $i$.
The parent of $j>1$ is $a(r_j)$. Each source distributes a GHZ
state $(|0\cdots0\rangle+|1\cdots1\rangle)/\sqrt2$ to the senders it uses.
Independently form the [zero-sum pads](KNOWLEDGE-COST.md#the-size-of-a-shared-source)
modulo four on a spanning tree and let $y_i$ be the padded inputs.
All these choices respect the given source incidences.

Sender $i$ applies phase $\mathrm i^{y_i}$ on the one component of
its first qubit. Suppose it also connects $d$ later sources. Measure
all $d+1$ qubits in the basis
$$
 2^{-1/2}\bigl(|0,p_1,\ldots,p_d\rangle+
       (-1)^{q_i}|1,1\oplus p_1,\ldots,1\oplus p_d\rangle\bigr)
$$
indexed by bits $p_1,\ldots,p_d,q_i$. This is a Hadamard measurement
for $d=0$ and a Bell measurement for $d=1$. Label each $p$ by the
later source it connects. Send these bits and $q_i$. Also send
$m_i=y_i\bmod 2$ for $i\notin K$.

Write $\pi_j$ for the XOR of the $p$'s on the path from the root
to $j$. For a fixed string of $p$'s only two initial branches
contribute, one for each root bit $c$. The branch bit at $j$ is
$c\oplus\pi_j$. Their relative phase before measurement signs is
$$
 \mathrm i^{\sum_i y_i-2\sum_i\pi_{a(i)}y_i}
    =(-1)^{f(x)+\sum_{i\notin K}\pi_{a(i)}m_i}.
$$
The measurement signs contribute $(-1)^{\sum_i q_i}$. Thus for
every fixed pad the $p$'s are uniform and the $q$'s uniform subject to
$$
 \bigoplus_i q_i=f(x)\oplus
                  \bigoplus_{i\notin K}\pi_{a(i)}m_i .
$$
Indeed all nonzero amplitudes have the same modulus. The $m_i$
are independent fair bits by uniform padding on the zero-sum
subgroup, since at least one coordinate is omitted. The entire law
depends only on $f$. Every deletion loses one $q_i$, hence erases
the parity constraint. We used $n+\ell-1+n-k$ bits.

## One qubit and several groups

Here is the rank estimate behind the lower bound. We use ordinary
finite-dimensional complex spaces. A reflection is a self-adjoint
unitary. Tensor products with identities are implicit for operators
acting at different places.

On a qubit $R$ take anticommuting reflections $U,V$ and let
$A_j$ run periodically through $U,V,-U,-V$ starting at $j=0$.
There are $g\ge1$ groups, with space $E=\bigotimes_{j=1}^g E_j$
of dimension $N$. Each group has two measurements, chosen by
one bit. At setting $z\in\{0,1\}^g$ the product measurement has
effects $M_{z,a}$ for outcome tuples $a$. Assign **any** sign
$h_{z,a}$ to each tuple and put $H_z=\sum_a h_{z,a} M_{z,a}$.

**Rank lemma.** The space of vectors $\eta\in R\otimes E$
satisfying
$$
                 A_{|z|}\eta=H_z\eta\qquad\text{for every } z       \tag{2}
$$
has dimension at most $N/2^g$. The same holds after shifting
all indices of $A$ by one. The effects factor across groups.
The signs need not factor.

An [entropy argument](SWITCHES.md#matching-subspaces-and-correlations)
now gives this dimension bound from just the base and the $g$
single-coordinate changes. For each of those settings (2) gives
perfect sign prediction since the signed correlation equals one
on every unit solution. The proof below keeps all settings as
its operator estimates are also used later.

Each solution has qubit marginal proportional to the identity.
Indeed the marginal commutes with $U,V$ by (2) and cyclicity
of the partial trace on the traced factor. In a basis with
$U|0\rangle=|1\rangle$, $V|0\rangle=\mathrm i|1\rangle$,
the solutions therefore have the form
$$
         (|0\rangle Bv+|1\rangle Cv)/\sqrt2,\quad v\in\mathbb C^r ,
$$
where $r$ is the dimension of the solution space and $B,C$
are isometries into $E$ with orthogonal ranges. This follows
by polarization applied to an isometric parametrization.
We have
$$
   H_zB=(-\mathrm i)^{|z|}C,\qquad H_zC=\mathrm i^{|z|}B .
$$
The span of both ranges is invariant and $H_z$ acts there as a
reflection. Each effect kills the eigenspace of the opposite
sign, since the sum of those effects does. Thus for $T=CB^*$
and $q_{z,a}=\operatorname{tr}(M_{z,a}BB^*)$,
$$
         \operatorname{tr}(M_{z,a}T)
          =\mathrm i^{|z|}h_{z,a}q_{z,a}.                         \tag{3}
$$

For a measurement with nonzero effects $M_a$ define
$$
  \mathcal D(X)=\sum_a\operatorname{tr}(M_aX)\,
                            M_a/\operatorname{tr} M_a .
$$
Omit any zero effects. On the complex Hilbert space of matrices
with inner product $\langle X,Y\rangle=\operatorname{tr}(X^*Y)$
we have $0\le\mathcal D\le I$, by
$|\operatorname{tr}(M_a X)|^2\le
\operatorname{tr}(M_a)\operatorname{tr}(X^*M_a X)$.
These maps tensor under product measurements. Hence the operator
$D=\bigotimes_j(\mathcal D_{j,0}-\mathcal D_{j,1})$
has norm at most one.

The key is to square (3) **before** taking absolute values.
The sign disappears, and the remaining sign $(-1)^{|z|}$
cancels the sign in the expansion of $D$. Thus
$$
 r=\|T\|_2^2\ \ge\ \langle T^*,D T\rangle
   =\sum_{z,a}\frac{q_{z,a}^2}{\operatorname{tr}M_{z,a}}
   \ \ge\ 2^g r^2/N .
$$
The last step uses $\sum_a q_{z,a}=r$ and Cauchy--Schwarz
at each setting. For $r>0$ divide by $r$. This proves the lemma. Shifting the indices
just replaces $U,V$ by $V,-U$.

## The qubit supplied by short words

Call one-bit senders short, with set $S$, and the rest long,
with set $T$. No word is empty. When $|S|\le1$ we already
have $2n-1$ bits. Assume $|S|\ge2$, $k<n$.
The [omission argument](KNOWLEDGE-COST.md#from-short-messages-to-a-parity-game)
forces the reader's answer to be the XOR of the short answers
plus a bit $h$ of the long words. Extend $h$ arbitrarily to
all tuples once and for all. This is before fixing the common
coins, hidden from the readers. Now fix them for correctness
on every input, which keeps this decoder but may remove ignorance.

Purify the independent sources once, assigning each unused
purifier to a sender served by that same source. Write $\psi$ for their product
including private initialized ancillas. Use separate projective
dilations of each sender's measurements at inputs zero and one,
with the same ancilla initialization. For effects $M_a$ extend
the isometry $v\mapsto\sum_a\sqrt{M_a}v\otimes|a\rangle$ to
a unitary with that initialization, then measure the last factor.
Keep this single state and these measurements throughout.

Merge the long senders for the parity game, varying one long
input at a time. The merged answer is $h$. As in the
[common-source argument](KNOWLEDGE-COST.md#a-common-source-is-necessary-for-perfect-parity),
for the two reflections $X_i,Y_i$ at a short sender we have
$$
    W_i=X_iY_i,\quad W_i\psi=\xi,\quad W_i^2\psi=-\psi,\quad
    \|\xi\|=1,\quad \langle\psi,\xi\rangle=0 .
$$
The merged laboratory also gives $\xi$ by the product of
its two reflections, for every choice of variable long input.
The vector $\xi$ is the same for all choices since the short
measurements are fixed.

Call a source **active** if projecting its factor onto its
initial pure state changes $\xi$. There is at least one since
$\xi\perp\psi$. Every active source contains every short sender
and at least one long sender. Indeed applying a local operator
leaves all missed source factors unchanged. More generally, if
an operator on any one sender takes $\psi$ to $\xi$, every
active source serves that sender too.

Fix $i\in S$ and define
$$
         U=\prod_{j\in S} X_j,\qquad
         V=-Y_i\prod_{j\in S\setminus\{i\}}X_j .
$$
On the short marginal support these are anticommuting reflections.
They preserve that support since each matches an operator on
the long group on $\psi$. Also $UV=-W_i$, so $(UV)^2=-I$ there.
The eigenspaces of $U$ are interchanged unitarily by $V$.
Thus $U,V$ act on one qubit factor $R$ with identity on
the other factor. For $Z=-\mathrm iUV$ we have $Z\psi=\mathrm i\xi$.

Give the long senders a total of $s$ ones. At the short senders
put just the parity of $s$ at $i$, with all others zero. At
$s=0,1,2,3$ modulo four the value of $f$ is $0,1,1,0$,
so the decoder sign $(-1)^h$ must match $U,V,-U,-V$, respectively.
All these correlations are perfect. Equivalently the corresponding
matching equations hold on the support, since a Hermitian contraction
having expectation one fixes the entire support.

### Deleting the one-bit senders

The induced graph $G[T]$ on the long senders is connected.
Indeed the long marginal support factors over its components,
since no source meets two components. Compress each component
measurement to its support. On this product space the sign
from the all-zero long setting is a reflection matching $U$.
The sign with any single long input one is the same reflection
matching $V$, independent of which input changed. These facts
follow by taking partial inner products of $\psi$ against the
short systems. The two reflections anticommute.

If there were two or more components, fix one and change
an input in another. A reflection obtained by assigning
signs to the outcomes of a measurement commutes with each
effect, since each effect is supported in the eigenspace of its
sign. Summing over the other outcomes, the reflection matching
$V$ commutes with every all-zero effect in the fixed component.
Doing this for each component makes it commute with the
reflection matching $U$, a contradiction.

Let $\mathcal H$ be the nonempty set of active sources, and put
$$
      P=\bigcup_{H\in\mathcal H}(H\cap T),\qquad
      C=\bigcap_{H\in\mathcal H}(H\cap T).
$$
For each $c\in T$ let $g_c$ be the number of components of
$G[T\setminus\{c\}]$ missing $P$. They are called downstream
from $c$. All remaining long senders other than $c$ are upstream.
A downstream source may still touch a short sender, as happens
for the extra edge $51$ in the table.

**Local bound.** For $|S|\ge 2$ and $k<n$, sender $c\in T$ needs at least
$$
                2+\max(0,g_c-\mathbf 1_{\{c\in C\}})              \tag{4}
$$
bits. One can minimize this sum plus $|S|$ over possible
$S,\mathcal H$ subject to the incidences and connectivity
above, also allowing $2n-1$ for fewer than two shorts. For
a stronger bound apply the [set inequality](#separating-several-groups-at-once)
to subsets of $T$ simultaneously and exclude the word lengths
ruled out by the [two-bit test](#a-test-with-no-cut-vertex).

In the example $123,34,45,51$ there must be exactly two shorts
in the triple to save a bit. They cannot be 1 and 3, since then
the long graph is disconnected. For shorts 1 and 2, the only
active source is $123$. Removing 4 leaves 5 downstream, so
sender 4 needs three bits. The other case is symmetric. The
classical nine-bit protocol is optimal.

### Conditioning at a sender

We prove (4). Only $g=g_c\ge1$ needs proof. Vary the input $d$
at $c$ and one bit $z_j$ in each downstream component. Fix
the other long inputs to zero. Write $t,u,a$ for the upstream
words, the word at $c$, and the downstream words. The sign
$(-1)^{h(t,u,a)}$ is independent of the input settings once
the words are given. It must match $A_{d+|z|}$ on $R$.

Split the systems at $c$ into $D$ from sources touching no
downstream group, including private ancillas, and $F$ from the
other sources. Each of the
latter meets only one downstream group among the other long
senders. Write $E=\bigotimes E_j$ for the downstream systems.
Independent factors entirely within these groups are included.
Let $\omega$ be the state on $FE$ from the downstream sources
after discarding any shares of short senders. Restrict $F$
and the individual $E_j$ to their marginal supports, compressing
the measurements. The marginal $\omega_E$ is positive definite,
since $\omega$ factors across the downstream groups.
Write $H_0=\operatorname{supp}\omega$.

After the upstream measurements, trace out everything except
$RDFE$, keeping a nonzero outcome $t$ with its unnormalized
state $\sigma_t$. In the eigenbasis of $Z$ on $R$ the
two diagonal blocks have the form
$$
              \langle\pm|\sigma_t|\pm\rangle
                   =\alpha_{t,\pm}\otimes\omega .                  \tag{5}
$$
Indeed applying the corresponding qubit projection to $\psi$
gives $(\psi\pm\mathrm i\xi)/2$. This leaves the downstream
source factors in their original product, since none is active.
The upstream measurements act only on the other factors.
The trace in (5) removes every short system, including any
short shares of downstream sources. This argument does not require the off-diagonal blocks to
factor.

Let $D_{t,\pm}=\operatorname{supp}\alpha_{t,\pm}$.
The qubit marginal is proportional to identity by perfect
matching, so both signs occur. The image of
$\operatorname{supp}\sigma_t$ under the $\pm$ partial inner
product is all of $D_{t,\pm}\otimes H_0$ by (5).

At $c$ let $M_{d,u}$ be the measurement effects on $DF$.
The post-measurement support on $RE$ for a given $u$ lies
in the solution space $L_{d,u}$ from the rank lemma with
signs from $h(t,u,a)$ and indices shifted by $d$. This follows
by conditioning the perfect correlations on $t,u$.
For the moment $t$ is fixed. The images of $L_{d,u}$ under
the two sign bras are orthogonal spaces in $E$, both of dimension
$\dim L_{d,u}$, by polarization as in (2). Call them $E_{u,+}$
and $E_{u,-}$. They are the same for both $d$, since
$$
        L_{1,u}=Q L_{0,u},\qquad Q=\exp(-\mathrm i\pi Z/4)
$$
rotates the two axes by a quarter turn.

Consequently $\sqrt{M_{d,u}}$ acting on any
$x\otimes w\in D_{t,\pm}\otimes H_0$ leaves the $E$ factor
supported in $E_{u,\pm}$. Indeed these vectors are exactly
the corresponding components of support vectors before
the measurement. This proves
$$
                       D_{t,+}\perp D_{t,-}.                       \tag{6}
$$
For $x,y$ of opposite signs take the same unit $w$ and sum
the inner products of the two images over $u$. Each vanishes
by orthogonality in $E$ and the sum equals $\langle x,y\rangle$.

Now the off-diagonal blocks of $\sigma_t$ vanish on tracing
out $D$. Summing the output states over $u$ therefore gives
a positive multiple of $I_R\otimes\omega_E$, of rank $2N$.
The rank lemma forces at least $2^{g+1}$ labels. It remains
to show that if the sender has just $g+1$ bits then $c\in C$.

### The equality case

At equality all labels occur for each $d,t$, and the spaces
$L_{d,u}$ are the whole output supports, each of dimension
$N/2^g$. For fixed $t,d$ they are in direct sum. Let
$\Pi_{d,u}$ project onto one along all the others, possibly
obliquely. On every $\eta\in\operatorname{supp}\sigma_t$,
$$
             M_{d,u}\eta=\Pi_{d,u}\eta.                            \tag{7}
$$
Here the left operator acts on $DF$ and the right on $RE$.
The spaces $L_{d,u}, E_{u,\pm}$ and projections $\Pi_{d,u}$
can depend on $t$. The effects $M_{d,u}$ and $\omega$ cannot.
Indeed $\sqrt{M_{d,u}}\eta$ is supported on $L_{d,u}$ on
the latter systems, hence so is $M_{d,u}\eta$. Sum over
$u$ to decompose $\eta$.

Put $D_t=D_{t,+}\oplus D_{t,-}$. The $DF$ marginal has full
support on $D_t\otimes F$ by (5). Taking partial inner
products in (7) shows that the effects preserve this space
and act there as projections, since the $\Pi_{d,u}$ are
idempotent. Let $Z_t$ act by the two signs on $D_t$ and
$Q_t=\exp(-\mathrm i\pi Z_t/4)$. We have $Z_t\eta=Z\eta$.
Using $\Pi_{1,u}=Q\Pi_{0,u}Q^*$ in (7) gives
$$
               M_{1,u}=Q_t^* M_{0,u} Q_t
                      \quad\text{on } D_t\otimes F.               \tag{8}
$$
Indeed
$$
  Q\Pi_{0,u}Q^*\eta=Q\Pi_{0,u}Q_t^*\eta
   =Q_t^*Q M_{0,u}\eta=Q_t^*M_{0,u}Q\eta=Q_t^*M_{0,u}Q_t\eta .
$$

We need the same sign at $c$ for **every** $t$.
Use the Hermitian operators
$$
 K=\mathrm i\sum_u[M_{0,u},M_{1,u}],\qquad
 K_D=\operatorname{tr}_F((I\otimes\omega_F)K).
$$
The operator $K_D$ preserves $D_t$. It also has no cross
terms between $D_{t,+}$ and $D_{t,-}$. In fact for
$x,y$ in opposite signs and $w\in H_0$, the vectors
$M_{0,u}(x\otimes w)$ and $M_{1,u}(y\otimes w)$ lie on
orthogonal $E$ supports. Interchange the settings and sum
over a decomposition of $\omega$ to get the assertion.

On $D_{t,+}\otimes F$ write $M_{0,u}v=a_u+b_u$ in the
two signs at $D$. By (8), $M_{1,u}v=a_u-\mathrm i b_u$.
So $\langle v,Kv\rangle=2\sum_u\|b_u\|^2$. On
$D_{t,-}\otimes F$ we get $\mathrm i a_u+b_u$ and
$-2\sum_u\|a_u\|^2$ instead.

The signs are strict on the respective subspaces. Otherwise
some nonzero vector of one sign would keep that sign under
every $M_{0,u}$. All vectors with this property form a subspace
invariant under those projections, since they are mutually
orthogonal on $D_t\otimes F$. Project $\eta$ onto this
subspace at $DF$. Identity (7) still holds at $d=0$ because
the projection commutes with both sides. It commutes with
$Z_t$ and lies in one of its eigenspaces, so $Z_t\eta=Z\eta$
gives just one qubit sign on the projected vector. The left side
retains that sign by invariance. Its right side is supported in
$L_{0,u}$ where every nonzero vector uses both. Hence all
these images vanish. Summing over $u$ contradicts full
$DF$ support on $D_t\otimes F$.

Partial expectation therefore makes $K_D$ strictly positive
on $D_{t,+}$ and strictly negative on $D_{t,-}$.
Its sign, extended arbitrarily as a reflection on its kernel,
agrees with $Z$ on all supports and hence also on their sum,
the marginal before the upstream measurements.
On the original $\psi$ it produces $\mathrm i\xi$. Therefore
$c$ belongs to **every** active source, proving (4).

### Separating several groups at once

Keep $|S|\ge2$ and $k<n$. Take any nonempty $B\subseteq T$.
Put $b=|B|$ and count the components of $G[T\setminus B]$
missing $P$, giving $g=g_B$. Suppose $g\ge1$. We use both
settings at each of the $b$ senders. Write $m_i=2^{b_i}$ for its
individual alphabet sizes.

**Theorem.** Under the standing assumptions on independent
finite-dimensional sources,
$$
         2^{g+b}\le\prod_{i\in B} m_i \beta(m_i),\qquad
          \beta(m)=\frac{1+\sqrt{1+(1-2/m)^2}}2 .                       \tag{9}
$$
In particular these senders together need at least $b+g$
bits for $g\le12$, as shown below. This also holds for
$b\le3$ regardless of $g$.

Apply the conditioning argument leading to (6) with $B$
merged, fixing $t$ of positive probability. Normalize the
state before the measurements there. On $R E$ it has
marginal $I_R/2\otimes\rho$, where $\rho=\omega_E$ is a
product across the $g$ groups, positive definite on $E$.
Compress the downstream effects to these supports. Use
the original dilated measurements at $B$, before
compression. The marginal statement does not require a tensor
factorization of the compressed support at $B$.

For settings $d\in\{0,1\}^B$ and joint word $u$ let
$\sigma_{d,u}$ be the unnormalized conditional state of
$R E$. Use the qubit basis from the rank lemma and put
$$
   Y_{d,u}=2\langle1|\sigma_{d,u}|0\rangle,\qquad
   p_{d,u}=\operatorname{tr}\sigma_{d,u}.
$$
Let $M_{z,a}$ be the product effects
downstream. Write $h_{u,a}\in\{1,-1\}$ for the decoder sign
with $t$ fixed. The equations for the qubit give
$$
  \operatorname{tr}(M_{z,a}Y_{d,u})
    =\mathrm i^{|d|+|z|}\,h_{u,a}\,p_{d,u,z,a},                     \tag{10}
$$
where $p_{d,u,z,a}$ is the joint probability of $u,a$ at
these settings. Indeed on observing $a$ the qubit must be
in the indicated eigenspace of $A_{|d|+|z|}$. In particular
$\sum_a p_{d,u,z,a}=p_{d,u}$.

On arrays indexed by $u$ let $\Pi$ subtract the mean in
each coordinate successively. It is an orthogonal projection
for counting measure. Set
$$
 Y_u=\sum_d(-\mathrm i)^{|d|}Y_{d,u},\qquad
 Z_u=(\Pi Y)_u,\qquad p_u=\sum_d p_{d,u}.
$$
Summing (10) over any $u_i$ gives zero. The result is
independent of $d_i$ by no signalling, yet changing $d_i$
moves it to a perpendicular real line in the complex plane.
Only the tested traces have been shown to sum to zero.
Thus centering gives
$$
   \operatorname{tr}(M_{z,a} Z_u)
        =\mathrm i^{|z|} h_{u,a}\sum_d p_{d,u,z,a}.
$$

**Weighted square estimate.** For each $u$,
$$
          \|\rho^{-1/4} Z_u\rho^{-1/4}\|_2^2\ge2^g p_u^2.           \tag{11}
$$
In the proof of the rank lemma replace each effect $M_a$
by $B_a=\rho^{1/4}M_a\rho^{1/4}$, using denominator
$v_a=\operatorname{tr}(\rho M_a)$ instead of its trace.
The resulting operator is again a positive contraction on
the Hilbert space of matrices. Its nonzero spectrum is that
of the Gram matrix with entries
$\operatorname{tr}(B_aB_c)/\sqrt{v_av_c}$. These are nonnegative
and the strictly positive vector $(\sqrt{v_a})_a$ is fixed,
so the norm is at most one. Zero effects are omitted.
Both the new effects and the denominators factor across
groups. Apply the same tensor of differences to
$X=\rho^{-1/4} Z_u\rho^{-1/4}$, calling this tensor $D$.
As before the squares cancel the alternating signs, giving
$$
 \|X\|_2^2\ge \langle X^*, D X\rangle
    =\sum_{z,a}\frac{(\sum_d p_{d,u,z,a})^2}{v_{z,a}}
    \ge 2^g p_u^2 .
$$
The last inequality uses Cauchy--Schwarz at each setting,
since the $v_{z,a}$ sum to one.

**An estimate on the sender side.** We have
$$
 \sum_u\|\rho^{-1/4} Z_u\rho^{-1/4}\|_2^2
                          \le 2^b\prod_{i\in B} \beta(m_i).           \tag{12}
$$
To see this, purify the conditioned state. In an eigenbasis
of $\rho$, with positive eigenvalues $\lambda_a$, it has form
$$
 \frac1{\sqrt2}\sum_{j=0}^1\sum_a\sqrt{\lambda_a}
                     |j,a\rangle\otimes V_j|a\rangle
$$
for isometries with orthogonal ranges. The remaining systems
include the original dilated laboratories of $B$. Let
$P_{i,d_i,u_i}$ be the actual measurement projectors there.
By linearity the operator giving $Z_u$ on the remaining systems
is $K_u=\bigotimes_{i\in B}K_{i,u_i}$, tensored with identities,
where
$$
       K_{i,u_i}=(P_{i,0,u_i}-I/m_i)
                      -\mathrm i(P_{i,1,u_i}-I/m_i).
$$
In fact $\rho^{-1/4} Z_u\rho^{-1/4}$ is the transpose of
$\rho^{1/4} V_0^* K_u V_1\rho^{1/4}$. With
$D_j=V_j\sqrt\rho\,V_j^*$, the sum in (12) becomes
$$
              \operatorname{tr}\left(D_0\sum_u K_u D_1 K_u^*\right).
$$
Both $D_j$ have Hilbert--Schmidt norm one, so it suffices to
bound the operator norm of the map $X\mapsto\sum_u K_u X K_u^*$
on the Hilbert space of matrices. This map is a tensor product.

At one site omit its index, write $m=m_i$ and put
$$
             R_{de}=\sum_a P_{d,a}\otimes\overline{P_{e,a}} .
$$
Each is an orthogonal projection by orthogonality of distinct
measurement outcomes. Under $|v\rangle\langle w|\mapsto
v\otimes\bar w$ the local map is
$$
 R_{00}+R_{11}-2I/m+\mathrm i(R_{01}-R_{10}).
$$
The two Hermitian operators $R_{00}+R_{11}-I$ and
$R_{01}-R_{10}$ are contractions. After subtracting
the first contraction, the remaining operator has norm at most
$\sqrt{(1-2/m)^2+1}$ by the spectral theorem for the second
contraction. This proves (12).

Now $\sum_u p_u=2^b$. By Cauchy--Schwarz, (11) and (12),
$$
       \frac{2^{2b+g}}{\prod_i m_i}\le 2^g\sum_u p_u^2
                                    \le 2^b\prod_i \beta(m_i).
$$
This proves (9).

**Corollary.** For any $B$ as above,
$$
        \sum_{i\in B}(b_i-1)\ge
                  \left\lceil\frac{2g_B}{\log_2(9/2)}\right\rceil.
$$
Indeed $\beta(2^a)\le(9/8)^{(a-1)/2}$ for $a\ge2$.
Check $a=2,3,4$ directly, with equality for $a=3$. For
$a\ge5$ the right side exceeds $(1+\sqrt2)/2$.
In particular $\sum_{i\in B} b_i\ge b+g_B$ when $g_B\le12$,
since $(9/2)^{11}<4^{12}$. For $b\le3$ the same conclusion
holds for every $g$, since $\prod_i \beta(m_i)<2$ in (9).
For $b>3$ one still gets more than $g+2$ bits from (9),
since $\beta(m)<\sqrt2$.

**Application.** Take one source of size $k\ge3$ and $r\ge1$
outsiders each connected by pairs to a nonempty subset of
the original senders, with no further sources. The optimum
is $\min(2n-1,k+3r)$ whenever $r\le12$ or at most three
original senders have outside connections. Joining from
the large source uses one pair per outsider, giving $k+3r$
bits. To save a bit over $2n-1$ all shorts must lie in the
large source, which is the only active source. Take $B$ to
be its long senders connected outside. Long connectivity
gives a nonempty $B$, and removing it leaves exactly the
$r$ outsiders as groups missing $P$. Count at least one bit
per original sender and two per outsider, then add the $r$
extra bits at $B$. This settles in particular the case
of $k\ge5$, four outsiders and all twelve pairs between
them and three original senders.

For any $r$, the [later cut bound](FOUR-LABELS.md#conditioning-on-other-words)
charges $B$ an extra bit per group containing a two-bit sender.
Each other group has spent at least one extra bit locally. This
suffices for the same total cost. The stronger question of charging
every group to $B$ alone remains open.

The factor $2\beta(m)$ is sharp in the single-site norm estimate.
Take the two Pauli measurements $X,Y$ on a qubit and pad with
$m-2$ zero effects. The operator on matrices then has matrix
$(1-2/m)I+2|11\rangle\langle00|$ up to exchanging 0 and 1,
of norm $2\beta(m)$. Thus improving this factor would require more information
than the norm of a single local map.

### A local copy of the qubit sign

If each site of $B$ can distinguish the two diagonal qubit
branches perfectly, the same bit bound $b+g$ holds for every
$g$. In detail, suppose for some occurring $t$ the supports
in (5) for opposite signs have orthogonal local supports at
each site of $B$. Tracing out any such site kills the
off-diagonal block. Thus $\sum_{u_i}Y_{d,u}=0$ as an
operator. Fix $d$ and apply (11) with $Y_{d,u}$ in place of
$Z_u$ and $p_{d,u}$ in place of $p_u$, compensating for the
fixed phase $\mathrm i^{|d|}$. We have
$$
 \|\rho^{-1/2}Y_{d,u}\rho^{-1/2}\|_\infty\le2^{-b}
$$
because in the Schmidt calculation we may replace every
$P_{i,d_i,u_i}$ by $P_{i,d_i,u_i}-I/2$ without changing
this block. The resulting product has norm $2^{-b}$.
Also $\|Y_{d,u}\|_1\le p_{d,u}$ by positivity, first on
pure states by the arithmetic-geometric mean inequality,
then by addition. It follows that
$$
  2^g p_{d,u}^2\le
        \operatorname{tr}(Y_{d,u}^*\rho^{-1/2}Y_{d,u}\rho^{-1/2})
                 \le 2^{-b}p_{d,u}.
$$
Hence each word tuple has probability at most $2^{-b-g}$.
This applies, for example, when every attachment site
holds the sign in an orthonormal local basis.

## A product vector at the attachment sites

Consider again one source on $K$ of size $k\ge3$, with
$r\ge1$ outsiders each joined by pairs to a nonempty subset
of $K$, and no further sources. The pair states may be
arbitrary. Here is a second sufficient condition for the
bound $b+r$, which also works when an individual attachment
site has no copy of the sign.

**Proposition.** Suppose the source on $K$ is restricted to
states admitting a decomposition
$$
              \sum_{\lambda}\sqrt{p_\lambda}
                     \bigotimes_{i\in K}|\lambda\rangle_i ,
$$
in orthonormal local families, with arbitrary positive weights
summing to one. One can also use classical mixtures of such
states and classical coins shared within $K$. No other
entanglement within $K$ is supplied. Local processing is
free. The optimum over this class is $\min(2n-1,k+3r)$.
One ordinary GHZ state and the coins at $K$ suffice.
Indeed joining uses one such state and the pair sources.
The classical construction uses only coins on the same
incidences. Several copies of a GHZ state are covered by
the displayed form, by grouping the local coordinates.

We prove a stronger conditional bound. Fix coins for correctness
and assume there are at least two shorts. The only active
source is $K$ and the shorts all belong to $K$. Let $B$ be
the $b$ long senders there with outside connections. Then
$b\ge1$ and each outsider has a neighbour in $B$, by long
connectivity. Use the cut calculation with $B$ merged.
The $r$ outsiders are the separate downstream groups.
We show that $B$ needs at least $b+r$ bits whenever, for
some occurring upstream outcome $t$, **at least one of $D_{t,+}$
and $D_{t,-}$ contains a product vector across $B$**.

To see this hypothesis for the indicated sources, fix the pure component along
with the coins, after fixing the decoder. For the given
product of sources,
$\xi$ leaves the pair factors unchanged. Its component on $K$
belongs to the span of the displayed branches. Indeed each of
two short senders can obtain it by a local operation. Project
all other sources back onto their initial states. In a product
basis, the expansion must have equal labels outside the first
short sender and also outside the second, so all labels agree
since $k\ge3$. Additional local basis vectors cannot occur.
The same is true of $(\psi\pm\mathrm i\xi)/2$. Tracing out
the shorts removes all cross terms between distinct labels,
also after upstream conditioning. Thus each nonzero diagonal
support contains a product vector. This reasoning allows
private ancillas in fixed initial states, since each of two different shorts
can produce the vector locally.

Here is the proof under the product-vector hypothesis.
Each $i\in B$ holds its upstream system $D_i$ and its shares
$F_i$ of pairs with outsiders, of dimension $N_i$ on support.
The latter are purified by a vector $\Omega_i$ of full
Schmidt rank between $F_i$ and a space $E'_i$ at the outsiders
taken together. Write
$$
     E=\bigotimes_{i\in B} E'_i\otimes E'',\qquad
     N=\dim E=\dim E''\prod_{i\in B}N_i .
$$
The other factors $E''$ include shares of pairs with shorts.
By (5) the two sign images before measuring $B$ are
$D_{t,\pm}\otimes\Omega\otimes E''$ with
$\Omega=\bigotimes_i\Omega_i$. Suppose the plus side contains
the product $z=\bigotimes_i z_i$ on the upstream systems.
Interchanging the signs only conjugates the phases below.

For setting $d=0,1$ and label $u_i$ at $i$ let $S_{i,d,u_i}$
be the space of bras from the effect range on $D_i\otimes F_i$.
For each fixed $d$ these spaces span the full dual. A product
of such bras applied to any vector in the support before
measurement gives a vector in
$$
                         Q^{\sum_i d_i} L_{0,u},
$$
where $u$ is the tuple of labels. Indeed it is a partial
inner product after the square roots of the effects, and
each input one rotates the two matched axes by one step.
For each $u_i$ let $J_{i,u_i}$ be the span of the evaluations
$s(z_i,\cdot)$ on $F_i$ for $s$ in **either** setting's space.

We claim
$$
                      \sum_{u_i}\dim J_{i,u_i}\ge 2N_i .            \tag{13}
$$
Choose a unit $e\in E''$ and a support vector with plus
component $z\otimes\Omega\otimes e$. Its minus component is
$w\otimes\Omega$, with $w$ on the $D$ systems and $E''$.
Here $w\ne0$. Otherwise every product of the bras at setting
zero gives a solution supported only on the plus sign, which
must vanish by the rank lemma, contradicting spanning.

Choose a nonzero slice $y_i\in D_i$ of $w$ by contracting all
its other factors. For $s_d\in S_{i,d,u_i}$ consider
$$
 (s_0,s_1)\longmapsto
 \big((s_0+s_1)(z_i,\cdot),\ (s_0-\mathrm i s_1)(y_i,\cdot)\big).
$$
The bras $s_0,s_1$ range independently in their linear
spaces. For fixed $u_i$, the first coordinate determines the second.
Indeed take any fixed bras at the other sites at setting zero.
Add the two output vectors after rotating the second back by
$Q^*$ and multiplying by a scalar to leave its plus coordinate
unchanged. Its minus coordinate is then multiplied by
$-\mathrm i$. The sum lies in $L_{0,u}$. If the first displayed
coordinate vanishes the sum has no plus component, so its minus
component also vanishes. The other bras together span, and contraction
with $\Omega_i$ is injective. Thus $s_0-\mathrm i s_1$ kills
every such slice on $D_i$, as asserted.

The combined images over $u_i$ span both copies of $F_i^*$.
For independent $z_i,y_i$, the first setting already suffices.
If they are proportional, the two relative phases give the
two independent directions. This proves (13).

For each tuple $u$ the plus image of $L_{0,u}$ contains
$\bigotimes_i J_{i,u_i}\otimes E''$, identifying $F_i^*$ with
$E'_i$ via $\Omega_i$. Indeed use every product of the bras,
rotate each output back, and let $e$ range over all of $E''$.
By the rank lemma the dimension is at most $N/2^r$. Hence
for $m_B$ joint labels,
$$
  2^bN\le \dim E''\prod_i\sum_{u_i}\dim J_{i,u_i}
                         \le m_B N/2^r .
$$
The required $b+r$ bits at $B$ follow. Count at least one bit
at each of the remaining $k-b$ original senders and two per
outsider to get $k+3r$. The case of fewer than two shorts
requires $2n-1$. Both upper bounds are available.

One separable diagonal block suffices for this argument,
since its support contains a product vector. With an
unrestricted source the branch vectors may be entangled
on $B$. It remains open whether $b+g_B$ holds in general.

## What a two-bit sender can do

We give a second obstruction. It can apply when no sender, even
after deletion, separates any branches. We use a simple consequence
of transmitting two sharp measurements through a four-outcome
quantum instrument.

### A local operator algebra

Two laboratories hold an arbitrary input state on $A\otimes B$
and an independent bipartite auxiliary state. Each chooses one
of two measurements according to a bit and reports a classical
outcome. The first laboratory reports at most four values.
Take any list of sign functions of the two outcomes. The signs
can depend on the list index $j$ but not on the measurement
settings. Take partial expectation in the auxiliary state to
compress to the input space. Suppose the resulting
observables for index $j$ in settings $00,01,10,11$ are
$$
                       U_j,V_j,V_j,-U_j,
$$
where $U_j,V_j$ are anticommuting reflections on $A\otimes B$.
Let $\mathcal A$ be the unital star algebra of matrices on $A$
generated jointly by all matrix entries of these observables
for all $j$ in a fixed basis of $B$.

**Lemma.** Either $\mathcal A$ is commutative, or
$U_j V_j$ is one fixed operator on $A$ tensored with the identity
on $B$, independent of $j$.

To prove it, purify the auxiliary state on the second side and
restrict that side's auxiliary space $E$ to its marginal support.
The first laboratory induces completely positive maps from $A$
to $E$ with Kraus matrices $K_{d,a,l}$, indexed by its setting
$d$, word $a$ and Kraus index $l$. For each $d$ the sum channel
is $X\mapsto\operatorname{tr}(X)\sigma_E$ with $\sigma_E$
positive definite. This follows by ignoring the outcome. Write
$F_{j,a,e}$ for the sign operator of the second laboratory on
$E\otimes B$ at its setting $e$. These Hermitian contractions
satisfy
$$
 F_{j,a,e}(K_{d,a,l}\otimes I_B)
        =(K_{d,a,l}\otimes I_B) P_{j,d+e},
 \qquad (P_{j,0},P_{j,1},P_{j,2})=(U_j,V_j,-U_j).
$$
Indeed, for either eigenvalue of the reflection on the right,
every nonzero image of an eigenvector must attain the same
extreme expectation of the contraction.

Take matrix entries in the $B$ factor. For each $d,a$ the
operators on the left now represent $\mathcal A$ on
$E_{d,a}=\sum_l\operatorname{im} K_{d,a,l}$. To see this,
the intertwining relation holds for all words in the entries
and their adjoints. Hence every polynomial relation on $A$
holds on each image and their span. These representations
are jointly faithful over $a$, by trace preservation.

For each setting the number of labels is at least
$\dim\mathcal A$, even without the four-label hypothesis.
To see this, use the elementary decomposition of a finite
dimensional star algebra into matrix blocks $M_{n_b}$ acting
with multiplicity. For fixed $d$ the representation on
$E_{d,a}$ is a direct sum of
$\mathbb C^{n_b}\otimes\mathcal N_{a,b}$, with multiplicity
spaces $\mathcal N_{a,b}$ of possibly zero dimension.
Entangle one copy of block $b$ in $A$ maximally with a
reference of dimension $n_b$. Each Kraus matrix intertwines
all matrix units, so the conditional output on the reference
and $E$ for label $a$ is supported on the maximally entangled
line tensored with $\mathcal N_{a,b}$. Its rank is at most
$\dim\mathcal N_{a,b}$. The sum over labels has full rank,
hence $n_b\dim E\le\sum_a\dim\mathcal N_{a,b}$.
Multiply by $n_b$ and sum over blocks to get
$$
       \dim\mathcal A\cdot\dim E\le\sum_a\dim E_{d,a}
                                    \le\#\{a\}\dim E .
$$
Noncommutativity now forces $\mathcal A$ to be one two by
two matrix algebra acting with multiplicity and $E_{d,a}=E$
for every setting and label.

For $d=0$ and $d=1$ the representing matrices are the very same
entries of $F_{j,a,e}$. It follows that the rule
$U_j\mapsto V_j$, $V_j\mapsto -U_j$ on the entries gives an
automorphism of $\mathcal A$. Indeed any relation before the
substitution holds on all of $E$ for each label using $d=0$,
so it holds after substitution by faithfulness for $d=1$.
The images generate the algebra.

Every star automorphism of a full matrix algebra is implemented
by a unitary, as one sees by conjugating matrix units. On the
two-dimensional factor diagonalize this unitary. Every
$U_j+\mathrm i V_j$ is an eigenoperator for conjugation with
eigenvalue $-\mathrm i$. Among the four matrix units exactly
one has that eigenvalue, since the two off-diagonal eigenvalues
are conjugates. Thus all $U_j+\mathrm i V_j$ have the same
single off-diagonal block position. Using
$U_j^2=V_j^2=I$ and $U_jV_j=-V_jU_j$,
$$
 (U_j+\mathrm i V_j)(U_j+\mathrm i V_j)^*
                =2(I-\mathrm i U_jV_j).
$$
The range is the full indicated qubit sector, since
$U_j$ is a reflection with only off-diagonal blocks.
This proves the lemma.

### A test with no cut vertex

Suppose $|S|\ge2$, $|T|\ge3$ and all long senders have
two bits. If $P=\{c\}$, then **some source meeting $S\cup\{c\}$
serves at least two members of $T\setminus\{c\}$**.

To prove this, take $c$ as the separating sender with all
other long senders downstream. There is just one downstream
group, since two would need three bits at $c$. There are no
upstream words. At equality each of the four outputs $u$ at
$d=0$ has joint support of dimension $\dim E/2$ on $R E$.
On this support the signs obtained by giving the downstream
senders zero, one or two ones match $U,V,-U$. Their common
downstream marginal support is all of $E$ by the rank lemma.
Thus for each $u$ the compressed signs are reflections
$U_u,V_u,-U_u$ on the entire $E$, independent of which inputs
were changed. They anticommute in the first two positions.

If the claim fails, $E$ is a product of local input spaces,
with pure auxiliaries supplied separately. Indeed each source
meeting the shorts or $c$ supplies at most one remaining sender.
The auxiliary states come from sources wholly on the remaining side.
For each remaining sender, group all the others as the second
laboratory and vary just one other input. Apply the lemma with
the four sign functions indexed by $u$. Some local algebra is
noncommutative, since $U_u,V_u$ belong to the tensor product of
the local algebras, by intersecting the restrictions on individual
tensor factors. Thus all $U_u V_u$ coincide. On each of the four
output supports this operator matches $VU$ on $R$. Those supports
span $R\otimes E$, so a nonscalar operator on $R$ would agree
everywhere with an operator on $E$ alone. This is impossible.

### Common classical sectors

We now find when the hypothesis $P=\{c\}$ of this test
is forced. Let $|S|,|T|\ge2$. Suppose each source containing
**all** shorts meets at most one long sender and each such
long sender has two bits. Other sources may meet arbitrarily
many long senders and other long words may have any length.
We claim

> All active sources meet the long senders at the same single site.

Write $U',V'$ for the two reflections on the joint long marginal
support matching $U,V$ on $\psi$, using the all-zero long inputs
and any one long input set to one. As before,
$Z'=\mathrm iU'V'$ is a reflection with $Z'\psi=\mathrm i\xi$.
Indeed $U'V'\psi=U'V\psi=VU'\psi=VU\psi=\xi$.

Use the short senders separately and all long senders as one
laboratory. On the long marginal support consider the matrices
$X$ such that $X\psi$ can also be obtained by a local operator
at each of the other laboratories. This is a commutative
unital algebra. To multiply, move one of the two operators to
the desired laboratory and the second past it, reversing order.
To commute, move them to different other laboratories and use
that they act on different factors. Equality on $\psi$ detects
equality on the marginal support. Throughout this argument
restrict the local spaces to their respective marginal supports,
so the common vectors and their representing operators determine
each other.

Take the intersection of this algebra with its adjoint algebra.
It is a commutative star algebra and contains $Z'$. It factors
as a tensor product over sources. Indeed for each laboratory
the space of vectors obtained by its local operators is the
tensor product of the corresponding spaces for individual
sources, using $\operatorname{End}(\bigotimes H_j)=
\bigotimes\operatorname{End}(H_j)$ and the product state.
Intersections of such product subspaces factor by requiring
membership in each individual factor separately. Pull the
intersection back to operators on the long marginal support
by the injective product map $X\mapsto X\psi$, then apply the
same argument to the intersection with the adjoint.
Only sources serving all the laboratories can contribute
more than scalars. Finally $U'$ normalizes the algebra by
conjugation since $U'$ together with the short reflections
$X_i$ fixes $\psi$. Each $X_i$ preserves its marginal
support by this same identity. If $X\psi=L_i\psi$ with
$L_i$ acting at $i$, then $U'XU'\psi=X_i L_i X_i\psi$.

Thus the minimal projections of the star algebra give sectors
indexed by tuples of local labels, one per long sender. Indeed
the nonscalar source factors each meet just one long sender.
Every tuple of labels occurs by tensor factorization.
The reflection $Z'$ is a sign function of these labels.
$U'$ permutes the sectors, always reversing the sign, since
$U'$ anticommutes with $Z'$. Pick two exchanged sectors with
opposite signs. For at least one sender $c$, their local
labels $\alpha,\alpha'$ give different sign functions of the
remaining labels. Otherwise changing the coordinates one by
one would preserve the sign. Denote the two sectors by
$(\alpha,\beta)$ and $(\alpha',\beta')$. Since $\alpha\ne\alpha'$,
the label algebra at $c$ is nonscalar, so $c$ meets a source
containing all shorts and has two bits.

Put into $A$ at $c$ and $B$ at the other long senders the long
shares of all sources serving every laboratory. The remaining
systems are $F$ at $c$ and $E$ at the other long senders.
Their joint marginal support is a subspace $\mathcal W\subseteq F\otimes E$.
Use marginal supports for $A,B,F,E$ before measurement, allowing
dilating spaces for measurements. The whole long input space is
$A\otimes B\otimes \mathcal W$, and a sector is
$A_\alpha\otimes B_\beta\otimes \mathcal W$. In particular $\mathcal W$ can
be the support of a mixed state shared by several long senders.

### Counting four labels again

Vary just the input $d$ of $c$ and the input $e$ of one other
long sender. Write $M_{d,a}$ for the four actual local projectors
at $c$ and $F_{a,e}$ for the sign observable on the others for
label $a$. On the long input support,
$$
           F_{a,e} M_{d,a}v=M_{d,a}R_{d+e}v,\qquad
           (R_0,R_1,R_2)=(U',V',-U').
$$
Indeed the reflection $J_{d,e}=\sum_a M_{d,a}F_{a,e}$
compresses to the reflection $R_{d+e}$ on the long support,
so it preserves this support and acts there as $R_{d+e}$,
by equality of norms. Multiply by $M_{d,a}$.

Write $E_{d,a}^{\alpha}$ for the $E$ support after applying
$M_{d,a}$ to $A_\alpha\otimes \mathcal W$, the span of partial inner
products against the output space at $c$. Thus for a sector
$(\alpha,\beta)$ the remaining support is
$E_{d,a}^{\alpha}\otimes B_\beta$. The identity above shows
that $F_{a,0}$ carries this space unitarily onto
$E_{d,a}^{\alpha'}\otimes B_{\beta'}$. Here $V'=-\mathrm iU'Z'$ exchanges
the same sectors as $U'$. Moreover,
$\mathrm iF_{a,0} F_{a,1}$ acts on the remaining support of
every sector as its sign, since $\mathrm iR_dR_{d+1}=Z'$.
Since opposite eigenvalues of this unitary have orthogonal
eigenspaces, $E_{d,a}^{\alpha}$ and $E_{d',a}^{\alpha'}$
are orthogonal even when $d\ne d'$. Compare the two labels
with the **same** remaining label where their sign functions
differ.

Let $p=\dim B_\beta$, $p'=\dim B_{\beta'}$, $N=\dim E$. For
each $d,a$ both indicated output sectors have dimension
$$
      r_{d,a}=p\dim E_{d,a}^\alpha
              =p'\dim E_{d,a}^{\alpha'}
              \le \frac{pp'}{p+p'}N.                             \tag{14}
$$
Adjoin an external qubit and take the uniform mixture on the
span of the vectors
$$
       \eta(v)=(|0\rangle v+|1\rangle U'v)/\sqrt{2},\qquad
                 v\in A_\alpha\otimes B_\beta\otimes \mathcal W.
$$
Before measurement at $c$, the marginal on the reference
and the other long systems has rank $(p+p')N$. The cross
terms vanish because the two local labels at $c$ differ.
The diagonal supports are the full indicated sectors on
the remaining side since $U'$ maps the input sectors onto
one another.

Let $\epsilon$ be the sign of $(\alpha,\beta)$. Since
$R_d v=(-\mathrm i\epsilon)^d U'v$, after outcome $a$ the
remaining vectors, including the reference, belong to the graph
$$
    |0\rangle y + (\mathrm i\epsilon)^d |1\rangle F_{a,0}y,
                  \qquad y\in E_{d,a}^\alpha\otimes B_\beta .
$$
This space has dimension $r_{d,a}$. Ignoring the outcome
now gives
$$
           (p+p')N\le\sum_a r_{d,a}
                              \le4\frac{pp'}{p+p'} N .
$$
Since $4pp'\le(p+p')^2$, equality is necessary throughout.
Thus $p=p'$ and all the
$E_{d,a}^{\alpha},E_{d,a}^{\alpha'}$ have dimension $N/2$.
For each $a$ they are independent of $d$, by the cross-setting
orthogonality. There can be only two distinct sign functions of
the remaining labels among all labels at $c$. A third would
produce an $E$ space orthogonal to both halves for each $a$,
making all its outcomes impossible.

As in (7), the graphs form a direct sum, each graph is the
whole corresponding output support, and its projection along
the others agrees with $M_{d,a}$ on every $\eta(v)$.
Let $Q$ act by $e^{-\mathrm i\epsilon\pi/4}$ and
$e^{\mathrm i\epsilon\pi/4}$ on the two reference coordinates.
The rotation by $Q$ carries each graph at $d=0$ to its graph
at $d=1$. Define $Q_c$ with the same phases on $A_\alpha$
and $A_{\alpha'}$, extended by identity elsewhere.
Then $Q\eta(v)=Q_c\eta(v)$. By the argument of (7)–(8)
the projectors $M_{d,a}$ preserve
$(A_\alpha\oplus A_{\alpha'})\otimes F$, and on this whole
space $M_{1,a}=Q_c^* M_{0,a} Q_c$. This uses the full marginal
support there of the mixture just used.

Consequently $U'$ preserves the sum of the two **local** sectors,
for all remaining labels, by summing $F_{a,0}M_{0,a}$ over $a$.
Likewise $V'=Q_c^*U'Q_c$ on this sum, by summing at $d=1$.
For any remaining label $\gamma$ and input $w$ in sector
$(\alpha,\gamma)$ we also have
$V'w=-\mathrm i Z'(\alpha,\gamma)U'w$ where $Z'(\alpha,\gamma)$
denotes its sign. Conjugation by $Q_c$ gives only the factors
$1$ within the $\alpha$ sector and $-\mathrm i\epsilon$ from
$\alpha$ to $\alpha'$. The factor $1$ cannot occur since
$V'w=\pm\mathrm iU'w$, so for nonzero $w$ all of $U'w$ lies
in the second local sector. Thus $Z'(\alpha,\gamma)=\epsilon$
for every $\gamma$. The other label similarly always has sign
$-\epsilon$. Since there are at most two different sign functions,
$Z'$ acts on $A$ alone. It takes $\psi$ to $\mathrm i\xi$,
proving that every active source serves $c$.

### When two sources nearly suffice

Let $3\le k\le n-2$. Attaining $2n-k+1$ requires exactly $k-1$
shorts and two bits at every long sender. Every source containing
all shorts then meets at most one long sender. The conclusion
above gives $P=\{c\}$. Consequently there must be a largest
source $H=S\cup\{c\}$ with both properties below.

* The senders outside $H$ induce a connected graph, adjacent
  to $c$. Indeed $G[T]$ is connected and $g_c=1$ by (4).
* Some source meeting $H$ serves at least two outside senders,
  by the [two-bit test](#a-test-with-no-cut-vertex).

For example on $1234,456,17,47$ the second condition holds,
but the outside graph is disconnected. Eleven bits are
impossible. The list $1234,456,47$ gives twelve.

When $k=n-2$ we get an exact formula. The answer is $n+3$ if
a largest source and one meeting it cover everyone, and $n+4$
otherwise. Indeed the joining protocol uses at most three
sources from a largest one. This proves the full five-sender
classification in the table above. With $k=3$ two triples
covering everyone give eight bits, and otherwise nine are
necessary.

For another family, divide the senders into groups of sizes
$k\ge r\ge2$, $k\ge3$. Give each group a source and connect
the groups by any nonempty set of pair sources, even all
possible ones. The cost is $2n-k+2$. Each possible largest
source fails the necessary condition and three sources suffice.

## Counting the bits

When $|S|\ge2$, no short sender can be a cut vertex of $G$.
Indeed $G[T]$ is connected and the short senders are all
adjacent to at least one long sender in an active source.
For $c\in T$, every component of $G-c$ except the one
containing $S$ is counted in $g_c$. It contains no long
sender in an active source, since such a sender is adjacent
to the shorts. Write $p_c$ for the number of components
of $G-c$ minus one. Then $g_c\ge p_c$.

Let $J$ comprise the cut vertices of $G$ that belong to $C$.
Formula (4) gives
$$
               L\ge 2n-|S|+\sum_c p_c-|J|.
$$
Every active source contains $S\cup J$. If $J$ is empty
it contains the shorts and at least one long sender. Hence
$|S|+|J|\le\kappa$. Finally $\sum_c p_c=m-1$. For example
one may split a graph at a cut vertex into a piece per
component including that vertex. The blocks partition
among the pieces, only the splitting vertex loses its
contribution, and its contribution is the number of pieces
minus one. Induct from a single block. This proves (1).

On an incidence tree use a connected ordering. Each source after
the first touches that union in one sender, since two would
give a cycle. Each source gives a clique, and distinct cliques
can communicate only through their joining vertices, so these
are exactly the blocks. Each has a cut vertex when $m\ge2$.
Thus $\kappa=k$, and $\ell=m$ is possible, as claimed.

**Classical links.** Suppose some of the sources give
only classical data. If the quantum graph is disconnected
but the whole graph connected, the answer is $2n-1$.
Include isolated senders in the quantum graph. A saving
would force at least two short senders in a quantum source,
with at least one long sender since no quantum source serves all. Fix all shared classical coins.
The long graph on quantum sources must be connected by the
same reflection argument, and an active quantum source
meets all shorts and at least one long sender. This is
impossible. For example, on $123,34$, changing the second
source to classical raises the cost from six to seven.

## Checks and scope

The lower bounds hold for all finite-dimensional source
states with no postselection. The upper bounds give equal
record laws within each required class, even though the
lower bounds assume just equal supports. Exact costs for
arbitrary source incidences remain open.

Run `./check.sh knowledge_quantum source_size`. The checks
compare the bounds on all connected source families on three
through five labeled senders, after discarding contained and
repeated sources, and on all incidence trees through seven.
Of 6,348 five-sender families, (1) settles 4,103. Deleting
the short senders resolves 930 more and the other tests resolve
the last 1,315. This compares formulas, without optimizing
over quantum devices.

There are direct finite tests too. The check uses all 65,536
sign tables for two qubits measured in the $X,Y$ bases.
Over the integers modulo 257, sending $\mathrm i$ to 16, the
equations for a matching vector have rank eight for 65,528
tables and seven for the other eight. A nonzero minor remains
nonzero over the complex numbers. Separate examples achieve
the dimension bound through six groups. The protocol checks
use exact distributions and include all one-word omissions.
The set bound is also tested on the nine- and ten-sender
examples with four outsiders and twelve pairs. Fixed small
matrix examples check the weighted Gram contraction, the
doubled operator, its Pauli norm and the Schmidt formula
numerically, including a nonuniform product marginal. These
floating point tests are separate from the integer counts.

See the [background on simultaneous messages](KNOWLEDGE-COST.md).
Claude Opus 5.6 suggested joining sources along a tree, the
complex form of the rank estimate, the refinement using
$\kappa$, the dimension bound for the operator algebra and
the initial GHZ case of the product-vector bound. The sharper
norm estimate in (12) was obtained independently in the
review and the draft.
The size and branching arguments are written proofs. The
finite tests give additional evidence on specific cases.
