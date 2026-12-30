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

For the matching order of growth when $M=n$, fix all coins for
correctness. At a valid input let $A_i$ contain the values producing
the same word as $x_i$. Then $\sum A_i$ in $\mathbb Z/(2M)$ contains
exactly one of $0,M$. Its stabilizer is trivial since every nonzero
subgroup contains $M$. Kneser's theorem, as in the cited argument,
gives $\sum |A_i|-(n-1)\le|\sum A_i|\le 2M-1$. Take the uniform law
on the promise. Each local input is uniform, so the expected size of
its class is the sum of the squared class sizes divided by $M$,
at least $M/2^{b_i}$ for a $b_i$-bit word. Thus
$$
 \sum_i b_i\ \ge\ n\log_2\frac{nM}{n+2M-2}
$$
by convexity. For $n=M$ growing through powers of two, the total
classical cost is $n\log_2 n+O(n)$ versus exactly $n$ bits with
a common quantum source. The lower bound here needs only correctness.
The separation in the earlier binary example depends on ignorance.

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
