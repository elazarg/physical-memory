# How many bits does it take to learn just one fact?

The [one-round criterion](SENDERS.md) allows arbitrarily long classical
messages. Fix their lengths and the same question about **knowledge of
the original inputs** can have a different answer with entanglement.
The first example uses the parity game. It isolates the cost of
keeping other readers ignorant. The second uses graph colouring.

## One reader of everything and one for each omission

Take $n\ge3$ senders. Sender $i$ receives a bit $x_i$. Every input
of even weight is possible. Put $f(x)=(\sum x_i)/2\bmod 2$.
Each sender releases one fixed-length classical word simultaneously,
using only its input and its part of a shared resource independent
of the input. There is no communication before release. The readers
are external. One sees all the words and must learn **exactly** $f$.
For each $i$ a reader sees all words except word $i$ and must still
consider every allowed input possible. No decoder is prescribed.

All these audiences occur at one deadline in a stationary plane.
Put the senders and their registers at the vertices $v_i$ of a
regular unit circumradius polygon. The full reader sits at its
center and reader $i$ at $-v_i/2$. Its distance to $v_i$ is $3/2$
and every other distance to a sender is smaller. Choose one deadline
strictly between the maximum desired distance and $3/2$. The same
sites and times work for all inputs and both kinds of resource.

**Theorem.** The minimum *total* fixed word length is $2n-1$ bits
with classical shared randomness and $n$ bits with prior entanglement.
The lengths can differ. The bounds concern exact supports and the
constructions achieve even equality of record distributions within
each class. No trials are dropped.

**Why two one-bit words are impossible classically.** No word can
have length zero since then one omission would lose no information.
Let $S_0,S_1$ be the two nonempty disjoint sets of full records.
Their projections on deleting any one coordinate are identical.
At a binary coordinate, flipping just that bit of any possible
record must therefore give a record of the opposite class. If two
coordinates are binary, say the first two, the decoder necessarily
has the form
$$
    a_1\oplus a_2\oplus h(a_3,\ldots,a_n)
$$
on the possible records. Each nonempty fiber over the tail contains
the whole binary square.

Fix the coins for correctness on all inputs. This makes the two
binary contributions functions of $x_1,x_2$ separately and the last
term a function of the remaining inputs. Set all inputs after the
third to zero. On $000,011,101,110$ the XOR of the four decoder
values is zero since every local argument occurs twice. The XOR of
the four required values is one. At most one word can be binary,
giving the lower bound.

**Classical construction.** Put $h(u)=\lfloor (u\bmod4)/2\rfloor$.
Share independent uniform $r_2,\ldots,r_n$ modulo four. Send
$$
    a_1=h(\sum_{j>1}r_j-x_1),\qquad
    a_j=r_j+x_j\bmod4 \quad(j>1).
$$
The last $n-1$ words are independent uniform residues, and
$a_1\oplus h(\sum_{j>1}a_j)=f(x)$. Hence the full record gives
exactly $f$. If any tail word is missing, its unseen uniform mask
makes the first bit uniform even given all remaining tail words.

**Quantum construction.** Use the
[Mermin parity game strategy](https://arxiv.org/pdf/quant-ph/0407221#page=17).
Share $(|0^n\rangle+|1^n\rangle)/\sqrt2$. Sender $i$ applies the
phase $\mathrm i^{x_i}$ on its $|1\rangle$ component, applies a
Hadamard gate, measures and sends the resulting bit. The relative
phase before the Hadamards is $(-1)^{f(x)}$. The output is uniform
over strings whose parity is $f(x)$. Every proper subset is uniform.
All readers therefore have their required information. The game
and its quantum strategy are established results. Here the decoder
is free and the omission requirements force parity when all words
are binary. The two-coordinate version above also handles unequal
word lengths.

**Why ignorance matters.** For three senders, if only the full reader
is specified, one bit each suffices classically. Share a uniform bit
$t$ and an independent uniform mask $m\in\{011,101,110\}$. Send
$t\oplus m_i x_i$. Input $000$ gives a uniform constant triple,
each other input a uniform nonconstant triple. This meets the full
reader's exact requirement but fails the pair requirements.

The three-sender example was suggested in a review by Claude Opus 5.6.
The argument above extends it to arbitrary $n$ and determines the
minimum over unequal lengths. `./check.sh knowledge_quantum` checks
all inputs through $n=6$ and the distributions of every deletion,
the three-sender variant and the local XOR obstruction. It also
checks the analogous mod-eight masks for inputs $0,\ldots,3$ whose
sum is a multiple of four, for three and four senders. The general
lower bound is a written proof.

## The size of a shared source

Keep the same observers, even-weight promise and exact ignorance on
every deletion. Use independent sources as in [SENDERS](SENDERS.md).
One source may give systems to more than two senders. Its size is the
number of senders it serves. A source of size two may distribute as
many entangled pairs as desired, with finite-dimensional systems
throughout. No trial can be discarded. The omission readers are
considered individually. Two different omissions pooled together
would already see every word.

**Theorem.** On any connected source graph the minimum classical cost
is $2n-1$ bits. With quantum sources the following bounds hold.

* If every source serves at most two senders, the minimum is again
  $2n-1$, even on the complete graph of pairs.
* Exactly $n$ bits are possible if and only if some source serves all
  $n$ senders.
* If the largest source has size $k<n$, at least $2n-k+1$ bits are
  necessary. Equality holds, in particular, for two sources covering
  everyone with at least one sender in common, the larger of size $k$.
  Extra shared senders can ignore their second system.

A disconnected graph cannot solve the task at any length, classically
or with entanglement. Every component is a proper subset and hence
its support is input-independent. The product of these supports
cannot disclose the answer.

**Classical upper bound on a tree.** Orient a spanning tree. On each
edge use a fresh uniform residue modulo four, adding it at one end
and subtracting it at the other. The total pad vector is uniform on
the zero-sum vectors. Indeed, successively removing a leaf forces
its edge value. Add these pads to the inputs, giving $y_i$. All
send $y_i$ except sender 1 who sends $h(-y_1)$. This has exactly
the law of the preceding classical protocol, since $y_2,\ldots,y_n$
are independent uniform and $\sum y_i=\sum x_i$ modulo four.

### A common source is necessary for perfect parity

Consider $m\ge3$ laboratories with binary inputs of even weight and
one binary answer per laboratory. Suppose their XOR must be half the
input sum modulo two, with certainty. If the initial state is a
product of independent sources, **one of those sources must meet
all $m$ laboratories**. We give the short argument since the
partition into laboratories will change.

Purify each source separately, leaving its purifying system unused.
Adjoin fresh local ancillas as singleton sources. By projective
dilation use reflections $X_i,Y_i$ for the two binary measurements,
with eigenvalue $(-1)^a$ for answer $a$. Both dilations can use the
same initialized local ancilla. Write $\psi$ for the initial product
of purified states and $P=\prod X_i$. The all-zero input gives
$P\psi=\psi$. Replacing just $X_i,X_j$ by $Y_i,Y_j$ gives eigenvalue
$-1$. Multiplying by $P$, with $W_i=X_iY_i$, gives
$$
 W_i W_j\psi=-\psi \qquad (i\ne j).
$$
By comparison with a third index all $W_i\psi$ are equal, say to
$\xi$. Hence $W_i^2\psi=-\psi$. But $PW_iP=W_i^*$, so
$P\xi=W_i^*\psi=-\xi$. Thus $\xi$ is a unit vector orthogonal to
$\psi$.

For every source missed by $i$, applying $W_i$ leaves the vector in
the range of the projection onto that source's original pure state,
tensored with the identity elsewhere. If no source meets everyone,
the common $\xi$ belongs to all these ranges. Their intersection
is the span of $\psi$. This is impossible.

### From short messages to a parity game

Let $b$ senders send just one bit. For every possible record, the
omission requirements force every one-bit flip to give a possible
record of the opposite class. Thus the decoder on each nonempty
fiber over the remaining words is XOR of the $b$ bits, plus a
single bit depending only on the remaining words.

If $b=n$, absorb a constant in one answer and apply the preceding
argument. Otherwise suppose $b\ge2$. Regard all the other senders as
one laboratory. Give them just one variable input bit at one of
their sites, keeping the rest zero. This laboratory can measure
as before and compute the last decoder bit locally. The resulting
$b+1$ laboratories solve the perfect parity game. Each original
source still forms one independent factor, even when several of
its systems are in the merged laboratory. Consequently some source
meets every one-bit sender **and** at least one other sender.
In particular $b\le k-1$ for $k<n$. This bound also holds for
$b\le1$ on a connected graph. Total length is at least
$b+2(n-b)\ge2n-k+1$.

### Two sources can attain the bound

Let the larger source serve $U\cup\{r\}$ and the other
$V\cup\{r\}$, where $U,V$ are nonempty and disjoint. Each distributes
one GHZ state on its participants. The second also distributes
independent uniform residues $s_j$ modulo four to $j\in V$ and $r$.

* Each $i\in U$ uses phase $\mathrm i^{x_i}$ on the one component,
  measures in the Hadamard basis and sends the resulting bit $q_i$.
* Each $j\in V$ does the same with phase $\mathrm i^{x_j+s_j}$
  and sends $q_j$ and $m_j=(x_j+s_j)\bmod 2$.
* Sender $r$ uses phase $\mathrm i^{x_r-\sum s_j}$ on the first qubit
  and measures the two qubits in the Bell basis
  $(|0,p\rangle+(-1)^{q_r}|1,1\oplus p\rangle)/\sqrt2$.
  It sends $p,q_r$.

For fixed masks and $p$ the Bell outcome pairs the GHZ branches
$c$ and $c\oplus p$, $c=0,1$. Their relative phase before the
measurement signs is
$$
 \mathrm i^{\sum_i x_i-2p\sum_{j\in V}(x_j+s_j)}
   =(-1)^{f(x)+p\sum_{j\in V} m_j}.
$$
The Hadamard and Bell signs add $\sum_i q_i$ to the exponent of $-1$.
Thus $p$ and all the $m_j$ are independent fair bits, and given
them the $q_i$ are uniform subject just to
$$
 \bigoplus_i q_i=f(x)\oplus p\left(\bigoplus_{j\in V}m_j\right).
$$
The whole record gives exactly $f$. Every deletion loses one $q_i$,
so even the distribution of what remains is independent of the
input. The cost is $n+|V|+1=2n-k+1$. No intermediate signal or
correction is sent. These results are written arguments. The exact
finite check below verifies the two-source distributions on small
instances.

### More sources

The [general joining construction](SOURCE-SIZE.md) uses
$2n-k+\ell-1$ bits on a covering list of $\ell$ quantum sources
starting at a largest one, each new source meeting the earlier
senders. In the two-source argument additional shared senders
may simply ignore their second resource. On a tree of $m\ge2$
nonsingleton sources and their participants the exact cost is
$\min(2n-1,2n-k+m-1)$. On any connected five-sender network with
pairs and triples only, two triples covering all five are necessary
and sufficient to save one bit over the classical nine.
See [the two-bit test](SOURCE-SIZE.md#when-two-sources-nearly-suffice).
The lower bounds use finite dimensions. The resource type matters too. On
$\{1,2,3\},\{3,4\}$ the answer is six with two quantum sources and
seven if the pair is classical only.

## Larger alphabets at the input

Take $M$ a power of two, each $x_i\in\{0,\ldots,M-1\}$ and require
$M\mid\sum x_i$. Ask for $f=(\sum x_i/M)\bmod2$ and the same
ignorance upon any deletion. This is a restriction of the sum
problem of [Buhrman, van Dam, Høyer and Tapp](https://arxiv.org/pdf/quant-ph/9710054#page=5).
Use phases $\exp(\mathrm i\pi x_i/M)$ for an $n$-bit quantum
protocol with one common source. Replace four by $2M$ and $h$
by the high bit modulo $2M$ for a $1+(n-1)\log_2(2M)$ bit classical
protocol.

For $n$ senders and $b_i$-bit classical words a necessary
condition even for correctness alone is
$$
        \sum_{j\ne i}(\max(1,M/2^{b_j})-1)\le M-1
                                   \qquad (1\le i\le n).            \tag{*}
$$
Fix all coins for simultaneous correctness. At each $j\ne i$ take
a largest cell $C_j$, the inputs producing a single word.
Their sumset modulo $2M$ cannot contain two opposite residues
$z,z+M$. Otherwise the same $x_i=(-z)\bmod M$ completes both
records on the promise with different answers. The sumset thus
has size at most $M$. Its stabilizer is trivial since every
nonzero subgroup contains $M$. By
[Kneser's theorem](https://arxiv.org/abs/1303.3539) the size
is at least $1+\sum_{j\ne i}(|C_j|-1)$, proving (*).

Replacing $M/2^{b_j}$ in (*) by $2M/2^{b_j}$ gives the
[exact region for full inputs](SUBGROUP-SUMS.md#one-cyclic-sum)
$0,\ldots,2M-1$. Therefore any feasible list for the half range
works on the full range after adding just one bit per sender.
Conversely full protocols restrict to half inputs. The
classical total $C$ obeys
$$
 n\log_2\frac{(n-1)M}{M+n-2}
 \ \le C\le\
 \min\{1+(n-1)\log_2(2M),\ n(1+\lceil\log_2(n-1)\rceil)\}.
$$
Sum (*) over $i$ and apply convexity to $2^{-b_j}$ for the
lower bound. For the second upper bound use that uniform
length in the full-input region. Thus
$C=n\log_2\min(n,M)+O(n)$ uniformly. The common quantum
source cost is exactly $n$, by the phase protocol above
and the fact that deleting any word must remove information.

### A single one-bit sender

Still use the half input range $0,\ldots,M-1$, $M\ge2$ a
power of two, $n\ge3$. There is an exact result for arbitrary
unequal classical lengths if one word has just one bit.

**Theorem.** With a one-bit word at $i$, **each** other sender
needs at least $\log_2(2M)$ bits. These lengths suffice on
any connected graph of shared coins, by the modulus $2M$ tree
construction. The lower bound allows arbitrary joint shared
randomness.

The proof uses both types of partial reader. Write $a$ for the
one-bit word. Since deleting it leaves every input possible,
on every possible record we have
$$
                  (-1)^f=(-1)^a h(u,v)
$$
where $u$ is the word of some other sender $j$ and $v$ the
tuple of the remaining words. Indeed for each possible
$(u,v)$ the two values of the answer require opposite bits.
They determine the sign $h(u,v)$. Keep this same decoder when
fixing coins. We may take a finite distribution over deterministic
encoders since the sets of inputs and words are finite.

Choose $l\ne i,j$. In any deterministic realization put
$x_j=y$, $x_l=t$, and set all other inputs except $x_i$ to zero.
Then $x_i=(-y-t)\bmod M$ in the given half range. Let $\pi$ be
the local word function at $j$, and $v(t)$ the remaining
words. We have
$$
 h(\pi(y),v(t))=F(y+t),\qquad
 F(s)=(-1)^{\lceil s/M\rceil+a((-s)\bmod M)},\qquad
 F(s+M)=-F(s).
$$
Here $a(x_i)$ is the bit function at the fixed coins.
The $M$ rows are distinct. If two agreed at distance
$0<d<M$, we would have $F(s+d)=F(s)$ on $M$ consecutive
integers and hence everywhere by the sign change after $M$.
But some multiple of $d$ is $M$ modulo $2M$, since $M$ is
a power of two. Thus $\pi$ is injective at **every** choice
of coins in the support.

Suppose sender $j$ uses at most $M$ symbols. Then every $\pi$
is a bijection. For each possible $v$ the column $h(\cdot,v)$
is defined at every $u$, by fixing coins and inputs
of the senders other than $i,j$ that realize $v$, varying $y$
and completing at $i$. No column can be
constant. Otherwise the words $a,v$ would reveal the answer
after deletion of $j$.

Choose a column maximizing its number of positive signs and
a negative entry $u$ in it. The observer missing $i$ must
consider the all-zero input possible at $(u,v)$. Fix a
realization there, so $\pi(0)=u$ and $v(0)=v$. Changing $t$
from zero to one shifts the column window from $F(0),\ldots,
F(M-1)$ to $F(1),\ldots,F(M)$. The negative entry leaves
and a positive one enters, contradicting maximality. Thus
$j$ needs more than $M$ symbols, which proves the bit bound.

The proof uses only correctness and the deletions of $i,j$.
In particular for **three senders** the full and half ranges
have exactly the same feasible lists of bit lengths. If no
word has one bit then $2,2,2$ suffices by the full-input bound.
If there is a one-bit word the theorem decides the others.
The optimum is five for $M=2$ and six for every $M\ge4$.

### The exact alphabet depends on what privacy means

For arbitrary hidden common randomness and arbitrary finite
words at the senders other than $i,j$, the least number of
symbols at $j$ when $i$ sends one bit is

| Privacy required after every omission | Symbols at $j$ |
|---|---:|
| Every input stays possible | $M+1$ |
| Identical record laws on every input | $M+2$ |

In each row the full record distinguishes the answers and
meets the same privacy standard within each answer class.

For the second lower bound let $p(u,v)$ be the common law
after deleting $i$. For a fixed possible $v$ the two signs
of $h(u,v)$ have equal conditional mass, since the law after
deleting $j$ is the same on inputs with opposite answers.
Ignore symbols of zero conditional mass. Every conditional
atom at $u$ has mass at most $1/M$. Fix any inputs at the
other $n-2$ senders, where $v$ has positive probability by
the common law. Sample $y$ uniformly and complete at $i$.
Conditioning on $v$ leaves $y$ uniform, since $v$ depends
only on those fixed inputs and the coins. At each choice of coins $\pi$ is
injective. A particular $u$ therefore has conditional mass
equal to $1/M$ times the probability that it lies in the
image of $\pi$.

With at most $M+1$ symbols some sign occurs on at most $M/2$
symbols. Each of these must have mass $1/M$ and so be used by
every injection at those fixed remaining inputs and coins
compatible with $v$. Thus the restriction of $h(\cdot,v)$ to
the image of $\pi$ is exactly balanced. This holds at every
positive-weight choice of coins and every choice of the other
inputs. The two windows at $t=0,1$ for the same coins cannot
both be balanced, a contradiction.

For both constructions first treat the senders outside $i,j$
as one sender with input $t$ equal to the sum of their inputs.
In particular $t$ may exceed $M-1$.

**Equal supports.** The following construction with $M+1$
symbols is due to a suggestion by Claude Opus 5.6.

Use a random injection $\pi$ of the $M$ inputs into a set
$\Sigma$ of size $M+1$, and a random bit function $a$ as above.
Allow every injection and bit function. Thus the first $M$
signs of $F$ are arbitrary. On inputs $x_i,y,t$ the first two
senders give $a(x_i)$ and $\pi(y)$. The last gives a nonconstant
sign vector $v$ on $\Sigma$ with
$$
                     v(\pi(z))=F(z+t)\qquad(0\le z<M).
$$
At the unused symbol allow either sign keeping the vector
nonconstant. This may take $2^{M+1}-2$ symbols at the last
sender. Decode by $(-1)^{a(x_i)}v(\pi(y))$.

Given any allowed input, any $u$ and any nonconstant $v$, choose
$\pi(y)=u$. The displayed equations then prescribe the first
$M$ signs of $F$ uniquely by the change of sign after $M$,
so choose the corresponding $a$. Thus every $(u,v)$ is
possible and the bit is forced by the required answer. This
proves full privacy and the deletion of $i$. Given the bit and
$v$ choose $u$ with the required sign. Given the bit and $u$
choose a nonconstant $v$ with that sign there. These are the
other two deletions. On full inputs even correctness forces
$2M$ symbols at each other sender by the
[ceiling bound](SUBGROUP-SUMS.md#classical-word-lengths).

**Equal laws.** Use a uniform injection $\pi$ into $M+2$ symbols.
Pick $F$ with its first $M$ signs alternating, starting at an
independent fair sign. Extend by $F(s+M)=-F(s)$. This determines
the bit function $a$. Each window of length $M$ has sign sum
zero or $\pm2$, since shifting the initial window by $r$ places
for $0\le r<M$ reverses the signs of the first $r$ terms
up to order. Writing $t=kM+r$ multiplies this window by
$(-1)^k$. Fill the two spare positions of $v$ to make it
balanced. Choose uniformly among balanced completions using
a fresh coin independent of $\pi,F$.

At fixed inputs and $F$, the vector $v$ is uniform over balanced
vectors by permutation symmetry. Given $F,v$, the symbol
$u=\pi(y)$ is uniform on positions of sign $F(y+t)$. The fair
initial sign stays fair given $v$, so $u,v$ are independent
uniform. The bit at $i$ is determined by the answer and this
pair. The full law therefore depends only on the answer.
Deleting either $u$ or $v$ also removes its dependence on the
answer, by balance of every vector and symmetry at every
symbol.

**Separating the remaining senders.** Write $D$ for the senders
other than $i,j$. It suffices that $D$ be connected in the
induced graph and that $i$ and $j$ each have a neighbour
in $D$. Share the bit function with a neighbour of $i$ and
independently share the injection with a neighbour of $j$.
One member of $D$ supplies the completion coin privately.
Thus $v$ is a function of the joint local data in $D$.

Use the [connected-set construction](SENDERS.md#a-connected-set-can-report-any-one-function)
with fresh coins to report $v$. The tuple determines $v$ and
its law depends only on $v$. This preserves the full record
requirement and the two omission guarantees for $i$ and $j$.
Every proper subtuple from $D$ has a fixed law even conditional
on the original coins and inputs. Omitting any member of $D$
therefore leaves just the bit and $u$ with independent noise.

These minima concern one sender $j$ at a time. In bits both
cost $\log_2(2M)$. When $M=2$ the tree protocol attains
the equal-law minima simultaneously. For larger $M$ the
joint tradeoff between alphabet sizes is open.

The checks in `./check.sh subgroup_sums` test the moving sign
windows, the achievable bit lists for three senders and all
support and law requirements of both constructions at
$M=2,4$. The general half-range length region for $n\ge4$
is left open.

## Two appointments

Alice and Bob are at $-1$ and 1. A reader sits at $-1/2$. At time
0 Alice and Bob each receive one input and issue one classical word
through fresh registers at their own positions. They cannot consult
each other. All parts stay still, speed is one, replies are immediate
and every signal arrives. A fixed word of $b$ bits uses $b$ parallel
one-bit registers. The reader knows the rules and sees just the
labelled replies. The senders can share arbitrary input-independent
randomness in advance. In the quantum case they can also share a
finite-dimensional entangled state.

Fix a known finite simple graph $G$. The inputs $x,y$ are vertices
promised to be **equal or adjacent**. All such ordered pairs are
possible. At time 1 the reader has only Alice's word. At time 2 the
reader has both. Ask for two exact information partitions.

| Time | Possible inputs after every actual record |
|---|---|
| 1 | All allowed pairs |
| 2 | All allowed pairs with the actual truth value of $x=y$ |

No output names or decoding rule are specified. Success must be
certain. All trials count. This is the same
[knowledge requirement](DISCLOSURE.md#what-is-being-compiled) at both
checkpoints. Thus it also fixes nested formulas about the input using
these two observations. The promise matters. Requiring a test of
equality on *all* pairs gives the complete graph, for which the two
costs below agree.

## The classical answer

**Each word needs exactly $\chi(G)$ possible symbols**, where $\chi$ is
the least number of colours in a proper vertex colouring.

Fix all coins of both senders to obtain a deterministic response table
correct on all inputs. This is possible because there are finitely many
pairs and error is zero. Alice's symbols must colour the graph. For an
edge $xy$, compare $(x,y)$ with $(y,y)$. Bob gives the same symbol, so
Alice's two symbols must differ. The argument is symmetric. This lower
bound uses only correctness, even if learning extra facts is allowed.

Conversely, take a proper colouring. Both senders apply the same
fresh, uniformly random, hidden permutation of its colours to their
respective answers. Each single symbol is uniform on every input. The
pair is uniform over ordered equal symbols on every equal input, and
over ordered distinct symbols on every adjacent input. This proves
exactness at both appointments. The same permutation trick works for
any perfect [quantum colouring](https://arxiv.org/abs/quant-ph/0608016),
even if the raw colour distribution depended on the vertices.

## A lower bound for arbitrary quantum encodings

A clique of $d$ vertices forces **at least $d$ symbols at each sender**
even with entanglement and any decoder. In particular, just counting
the two possible values of the answer would miss the lower bound.

For Alice's input $x$ and symbol $a$ let $\rho_{x,a}$ denote the
unnormalized state at Bob conditional on that outcome. Its trace is
the probability of $a$. The sum over $a$ is Bob's original density
matrix $\rho$, independent of $x$. This includes shared classical
randomness, which can also be fixed for the correctness bound.

For a fixed $a$ the states $\rho_{x,a}$ for different $x$ in the
clique have orthogonal supports. To see this, let Bob use input $x$
and combine the outcomes of his measurement which, with $a$, tell
the reader "equal". The resulting effect lies between zero and the
identity. On $\rho_{x,a}$ it must accept with certainty, and on every
$\rho_{y,a}$ with $y\ne x$ in the clique it must reject with certainty.
The supports are therefore in the 1 and 0 eigenspaces respectively.
A zero state has empty support. This uses the two symbol records only,
with no message from Alice to Bob in the protocol.

Write $P_{x,a}$ for the support projectors. For each $a$,
$$
  \sum_x\operatorname{tr}\rho_{x,a}
  \le \sum_x\operatorname{tr}(P_{x,a}\rho)
  \le 1,
$$
summing over the clique. The first inequality uses
$\rho_{x,a}\le\rho$ and the second uses orthogonality. Sum over
$a$ to get the bound. Exchange the senders for the other bound.
This is related to [zero-error coding with side information](https://arxiv.org/abs/1308.4283).

## A finite example with exact costs

Use the orthogonality graph of the 18 real rays of
[Cabello, Estebaranz and García-Alcaine, equations (1)–(9)](https://arxiv.org/pdf/quant-ph/9706009#page=2).
Vertices are adjacent when their dot product is zero. There are 63
edges, hence $18+2\cdot63=144$ allowed ordered pairs.

* Each of the nine displayed bases is a clique of size four. Each
  vertex occurs in exactly two bases. Four colours would place each
  colour in the nine bases an odd number of times, although each
  vertex contributes twice. Five suffice. In order of first appearance
  in the equations, one colouring is
  $0,1,2,3,4,2,1,4,3,0,2,3,3,0,1,1,2,4$.
* For a unit representative $v=(a,b,c,d)$ use the real orthonormal
  basis
  $$
       v,\quad (-b,a,-d,c),\quad(-c,d,a,-b),\quad(-d,-c,b,a).
  $$
  Each column, as a function of $v$, preserves dot products. This is
  the four-dimensional construction of
  [Cameron et al., Proposition 12](https://arxiv.org/pdf/quant-ph/0608016#page=5).
  Share two Bell pairs, equivalently the state
  $\tfrac12\sum_{j=0}^3 |j\rangle |j\rangle$. Each sender measures in
  the basis for its vertex. The probability of an ordered pair of
  outcomes is one quarter the squared dot product of the two basis
  vectors. On equal inputs only equal outcomes occur. On orthogonal
  inputs equal outcomes have zero probability. Now apply the shared
  random permutation. The clique bound proves optimality.

| Resource before the inputs arrive | Minimum symbols per sender | Fixed bits per sender |
|---|---:|---:|
| Classical shared randomness | 5 | 3 |
| Shared entanglement and randomness | 4 | 2 |

The [finite check](../checks/knowledge_quantum_check.py) gives the
coordinates and verifies the colouring, incidence counts and **every**
conditional record distribution using exact rational arithmetic. Run
`./check.sh knowledge_quantum`. The lower bounds are arguments above,
outside Lean.

## The gap can grow

For $n=2^k$ use all sign vectors of length $n$, joining orthogonal
pairs. Rows of a Hadamard matrix form a clique of size $n$. At input
$v$ change the signs of the coordinates of every vector of the
normalized Hadamard basis according to $v$. Corresponding basis vectors
at $v,w$ have dot product $v\cdot w/n$. With a maximally entangled
state of dimension $n$ this gives exactly $n$ symbols by the same proof.
The classical chromatic number grows exponentially in $n$ by the
Frankl–Rödl bound, as discussed by
[Cameron et al.](https://arxiv.org/pdf/quant-ph/0608016#page=1)
and [Godsil and Newman](https://doi.org/10.1137/050639715).
Thus the exact task takes $k$ bits per sender with entanglement and
$\Theta(n)$ bits classically.

The graph colourings and their separations are established results.
Here the additional step is to specify the reader's **whole information
set** and prove costs without prescribing a decoder. The geometry and
the arrival times are identical in both implementations. The change
is in what can be learned by comparing two short records. No chosen
bit becomes available outside its causal future.
