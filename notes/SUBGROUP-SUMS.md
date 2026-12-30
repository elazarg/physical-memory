# How large a common quantum state is necessary?

Consider $n\ge3$ senders, a finite abelian group $A$ and a
subgroup $H\le A$. Each sender privately receives $x_i\in A$.
All tuples with $s=\sum_i x_i\in H$ are possible. The answer is $s$.
Use the [same fixed audiences](KNOWLEDGE-COST.md#one-reader-of-everything-and-one-for-each-omission)
as in the parity experiment. All words go out simultaneously.
The full record must reveal exactly the answer. On deleting any
word, every allowed input must remain possible.

The stationary polygon realizes this with a common deadline.
Signals always arrive, some after the deadline. The senders
can share randomness, or quantum states of finite dimension,
before the inputs. No postselection or communication among them
is allowed. The words are classical, with prescribed alphabets.
We distinguish a single arbitrary joint state from a network of
independent sources, each serving a specified subset of senders.
Throughout we allow shared classical randomness for free,
hidden from all readers including the decoder. For
the upper bounds, independent coins on any connected graph suffice.

If $A=\mathbb Z/4$ and $H=\{0,2\}$, this asks for the second
bit of an even sum. All four values at every site are allowed
here. Restricting the inputs to zero and one gives the earlier
[parity problem](KNOWLEDGE-COST.md). For a direct power of
this pair of groups the output is the **whole vector** of such
bits.

## Two reductions

1. Every word needs at least $q=|H|$ symbols. Fix all the inputs
   but one and vary that one by $H$. The law of the remaining
   record is unchanged, also for quantum operations by no
   signalling. For each remaining record of positive probability
   the $q$ values of the answer require disjoint nonempty sets of
   symbols at the missing place. Only correctness was used.
2. **Privacy costs nothing on this promise.** Given any correct
   simultaneous protocol, first independently mask the inputs
   by a uniform tuple of sum zero in $A^n$, independent of all
   its resources. This gives the uniform distribution on tuples
   with sum $s$. Every proper subtuple is uniform independently
   of $s$, so by no signalling the same independence holds for
   its words. Independent uniform pads on a spanning tree, added
   at one endpoint and subtracted at the other, give precisely
   this mask. Peel leaves to see that each tuple of sum zero has
   a unique set of edge pads.

The second observation needs the full input domains. For the
classical question we can now fix all coins for correctness on
the finite promise, solve a deterministic problem, and restore
the required privacy without enlarging any alphabet.

## The minimum common state

Define
$$
 D(A,H)=\min\{|L|:L\le H,\ \text{the quotient } H\to H/L
                       \text{ extends to a homomorphism } A\to H/L\}.
$$
Always $1\le D(A,H)\le q$, by taking $L=H$. The minimum is one
exactly if $H$ is a direct summand of $A$, since a retraction
gives a complement by its kernel. For example
$D(\mathbb Z/4,\{0,2\})=2$. For $r$ copies the number is $2^r$,
since any homomorphism from $(\mathbb Z/4)^r$ to a quotient of
$H=2A$ kills $2A$.

Write $\mathrm{GHZ}_d$ for the unit vector
$d^{-1/2}\sum_{j=1}^d |j\rangle^{\otimes n}$. Extraction means
that separate local isometries, without communication, give this
state tensored with a residual state. The isometries need only
act on the local marginal supports. They can always be extended
by enlarging the unused spaces.

**Theorem.** All senders can use $q$ symbols each with a given
joint quantum state and free shared classical coins if and only
if $\mathrm{GHZ}_{D(A,H)}$ can be extracted from that state.
In particular all senders can reach the minimum classically
exactly when $H$ is a direct summand of $A$.

For **independent** quantum sources, on every nontrivial cut of
the senders the product of just the sources serving **everyone**
must have Schmidt number at least $D(A,H)$. For a pure state this
is the Schmidt rank. For a mixed state it is the smallest possible
maximum pure-state rank in a convex decomposition. A product over
no sources counts as one. In fact the other resources can be returned intact and the
positive Schmidt ranks of pure components obey a divisibility
condition. The Schmidt number bound is sharp, since a
common $\mathrm{GHZ}_D$ suffices. [Pair sources can be removed](#pair-sources-can-be-removed).

More generally let $S$ consist of the senders with just $q$
symbols. If $|S|\ge2$ and $T$ is its nonempty complement, merge
$T$ into one laboratory. The same extraction and Schmidt number
bounds hold for these $|S|+1$ laboratories. Here the relevant
sources serve all of $S$ and at least one member of $T$.
In particular, if $D>1$ and the largest quantum source has
size $k<n$, then $|S|\le k-1$ for $k\ge2$.

The hypotheses $n\ge3$ and $|S|\ge2$ in the respective
converses matter. With two senders the coset of each input
determines the other coset. They can agree on opposite
representatives to subtract, then send the remainders in $H$.
For a single minimum sender the other senders can send full
inputs. The reader can compute the representative to add to
that sender's remainder. Use masking in both cases.

### Achievability

Choose a minimizing $L$ and extension $\pi:A\to H/L$. Pick any
local $h_i\in H$ representing $\pi(x_i)$. The residual inputs
$y_i=x_i-h_i$ sum to an element of $L$.

Use a common state $\mathrm{GHZ}_{|L|}$ indexed by the characters
$\chi$ of $L$. For each choose a character $\widetilde\chi$ of
$A$ extending it. This is always possible. Adjoin one generator
at a time, choosing a suitable root in the circle group for its
value when the first multiple in the existing subgroup is reached.
There is no demand that these choices respect multiplication
of characters.

Each sender applies the phase $\widetilde\chi(y_i)$ to its
component indexed by $\chi$, then the unitary with entries
$\overline{\chi(a)}/\sqrt{|L|}$ for $a\in L$. The amplitude for
outputs $a_i$ is proportional to
$\sum_{\chi}\chi(\sum y_i-\sum a_i)$. By character orthogonality
only the desired sum occurs. Send $h_i+a_i\in H$ and use the
masking reduction. This gives all required record laws with
exactly $q$ symbols.

### A decoder with no prescribed group law

For the converse first fix any shared classical coins for
correctness. Dilate the local measurements to projective ones
on fixed initialized ancillas and purify the joint state by a
reference, untouched throughout. All input and output sets are
finite. A statement about the local supports in this dilation
gives a local isometry of the original state by including the
initialization.

At a sender $i\in S$, fix its input $x$. Choose inputs at all
other sites making the sum valid, and condition on any positive
probability record there. The conditional local state is the
same for inputs $x+h$ for every $h\in H$. Each such measurement
must now give a deterministic answer, and all $q$ answers differ,
by the first reduction. The support of the conditional state is
in a common eigenspace of the corresponding projections. Indeed
a projection of expectation one fixes the support. Summing over
the other outcomes gives the original marginal. Thus the
measurements on that input coset commute on its support and
can be measured together. The resulting local table is a
bijection $H\to\{\text{symbols at }i\}$.

Fix one distinguished symbol at each minimum site. Let
$\delta_i$ be the table entry's **argument** that would give
that symbol. Measure these tables simultaneously at the sites
of $S$ and keep the original measurements elsewhere. Denote
the remaining tuple of words by $u$. Let $d_0(u)$ be the
decoder at the distinguished symbols and $u$, extended
arbitrarily into $H$ on unused records. On every
positive probability joint outcome,
$$
                      d_0(u)=\sum_i x_i+\sum_{i\in S}\delta_i .
$$
Indeed the joint outcome remains possible after coarsening each
table to the measurement at $x_i+\delta_i$. This input is still
valid. Thus the new answers $-\delta_i$ and the one merged answer
$d_0(u)$ sum to $\sum_i x_i$. If $T$ is empty, add the constant
$d_0$ to the answer at one site. Otherwise put the merged input
at one member of $T$ and zero at all its other members. This
gives a perfect strategy, on at least three laboratories, in the
following game with a **fixed** rule.
$$
  \text{For every }x\text{ with }\sum_i x_i\in H,\qquad
                    \sum_i a_i=\sum_i x_i,\qquad a_i\in H .
$$
No assumption on the original decoder was used.

### What a perfect additive strategy contains

Write $\psi$ for the pure state including the untouched
reference. Denote the projection for answer $a$ at laboratory
$i$ with input $x$ by $P_i(a|x)$. For $\chi\in\widehat H$ put
$$
 U_i(x,\chi)=\sum_{a\in H}\chi(a)P_i(a|x),\qquad
 W_i(x,\chi)=U_i(x,\chi)U_i(0,\chi)^* .
$$
For each valid tuple the product of the $U_i(x_i,\chi)$ takes
$\psi$ to $\chi(\sum_i x_i)\psi$. The same holds for the $W_i$
by the all-zero setting. These unitaries preserve their local
marginal supports, since every local input occurs and the
product preserves the state up to phase. Restrict to those
supports. Equality on $\psi$ detects equality of operators at
one laboratory there, by taking partial inner products.

Setting two inputs to $x,-x$ shows
$W_i(x,\chi)\psi=W_j(-x,\chi)^*\psi$ for $i\ne j$. By comparison
with a third laboratory $W_i(x,\chi)\psi$ is independent of $i$.
Two such operators at one site commute. To see this, move the
right operator to a second site on $\psi$, commute it past the
first, and move the first to a third site. Both orders now give
the same vector, also for different characters. For distinct
$i,j,k$, the settings $x,y,-x-y$ likewise give
$$
 \begin{aligned}
 W_i(x,\chi)W_i(y,\chi)\psi
   &= W_i(x,\chi)W_j(y,\chi)\psi\\
   &= W_k(-x-y,\chi)^*\psi=W_i(x+y,\chi)\psi .
 \end{aligned}
$$
Finally $W_i(h,\chi)=\chi(h)I$ for $h\in H$ by the setting with
only this input nonzero.

Thus each $W_i(\cdot,\chi)$ is a unitary representation
of $A$ on the support. The joint eigenvalues form lists
$\lambda=(\lambda_\chi)_{\chi\in\widehat H}$, where each
$\lambda_\chi\in\widehat A$ extends $\chi$ and $\lambda_1=1$.
The spectral projections for the same list at every laboratory
give the same vector $\psi_\lambda$ on $\psi$. For example
write them as products of character averages of the $W_i$,
and move the commuting factors to the desired site. Thus the
lists with nonzero projections are the same everywhere and
$\psi$ is the orthogonal sum of the $\psi_\lambda$, with
distinct summands in orthogonal local subspaces at **every**
laboratory.

At one laboratory $U_i(x,\chi)$ is multiplicative in $\chi$.
Hence
$$
 U_i(0,\eta)W_i(x,\chi)U_i(0,\eta)^*
      =W_i(x,\eta)^*W_i(x,\eta\chi).
$$
It follows that $U_i(0,\eta)^*$ takes the sector $\lambda$ to
the sector
$$
             (\lambda^\eta)_\chi
                      =\lambda_{\eta\chi}/\lambda_\eta .
$$
This is a group action of $\widehat H$. The product of these
local unitaries fixes $\psi$ and takes each $\psi_\lambda$ to
$\psi_{\lambda^\eta}$.

Let $K$ stabilize one list. For $\eta\in K$ and any $\chi$,
$\lambda_{\eta\chi}=\lambda_\eta\lambda_\chi$. In particular
$\eta\mapsto\lambda_\eta$ on $K$ is a homomorphism extending
each character. Set $L=K^\perp\le H$, the elements on which all
characters in $K$ are one. Evaluation identifies $H/L$ with
$\widehat K$ by finite abelian duality. Then
$$
       x\longmapsto(\eta\mapsto\lambda_\eta(x))\in\widehat K
$$
extends the quotient on $H$. The orbit therefore has size
$[\widehat H:K]=|L|\ge D(A,H)$.

In fact $D(A,H)$ divides the size of **every** orbit. Split
$A,H,L$ into primary parts. The extension condition holds
exactly when it holds separately on each part. The minimum
is the product of the separate minima, and among powers of
one prime the least divides every other. This proves divisibility.

Partition each orbit into groups of $D=D(A,H)$ sectors.
Within each group choose a base sector and, for each sector
$j$ in it, a character carrying the base to $j$. Locally
record $j$ coherently and apply the inverse unitary for that
character, carrying the local sector to its base. This is an
isometry. Different groups use orthogonal base sectors, and
within a group the new labels are orthogonal. The same choice
at every laboratory sends $\psi$ to $\mathrm{GHZ}_D$ tensored
with a residual vector, since each component is carried back
to the very same base vector. The reference did nothing, so
this extracts the claimed factor even from a mixed state.
A product state gives the classical necessity.

### Returning the other sources

Here is a general fact independent of the game. Start with
$\kappa\otimes\omega$, where $\kappa$ is common to all the
laboratories and $\omega$ is a product of sources each missing
at least one laboratory. Use a separate purification of each
source, so an operation missing a source leaves the whole
purified factor untouched. Include initialized local ancillas
in $\omega$. Use the same letters for the purified vectors.

**Extraction criterion.** Local isometries extract
$\mathrm{GHZ}_d$ precisely when
$$
               \kappa=d^{-1/2}\sum_{j=1}^d v_j
$$
with unit vectors $v_j$ satisfying both conditions below.

* At every laboratory their local marginal supports are
  mutually orthogonal.
* Each $v_j\otimes\omega$ is locally unitarily equivalent
  to $v_1\otimes\omega$, with identity on all references.
  Here one can take unitaries between the respective local
  marginal supports.

Indeed suppose $\bigotimes_i T_i$ extracts
$\mathrm{GHZ}_d\otimes\rho$ with residual vector $\rho$.
The range of $T_i$ on the local marginal support is the
whole $\mathbb C^d\otimes\operatorname{supp}\rho_i$, where
$\rho_i$ is the local reduced density operator of $\rho$.
Thus the $d$ coordinate projections on the extracted register
pull back to projections on the support. Projecting onto
coordinate $j$ at any one laboratory gives the same vector,
of norm $1/\sqrt d$, because this is true on the output.

For a source missing laboratory $i$, the projected vector
therefore retains this source in its original pure state.
Use the projection at $i$ and its trivial action on that
source. The projections onto original states of the different
sources commute. Consequently the vector for label $j$ is
$d^{-1/2}v_j\otimes\omega$. The local orthogonality passes
to the $v_j$, since each support is tensored with the same
nonzero local support of $\omega$. Pull back the local maps
$|1\rangle\langle j|\otimes I$ by the same isometries to
obtain the required equivalences.

Conversely each laboratory can record its orthogonal label
coherently and apply the corresponding local equivalence.
This gives the extraction
$$
       \kappa\otimes\omega
       \longmapsto \mathrm{GHZ}_d\otimes v_1\otimes\omega .
$$
In particular the other sources are returned intact, even
with their purifications.

### A test on every cut

For **every** unit vector in the support of the common state,
across **every** nontrivial cut, its positive squared Schmidt
coefficients are a probability list tensored with the uniform
distribution on $d$ symbols. Thus the rank is divisible by $d$,
the largest squared coefficient is at most $1/d$ and the
Schmidt number of the common state is at least $d$.

To see this, contract the common reference with a vector
giving the desired pure component. Also contract the remaining
references separately to give nonzero pure components at all
the other sources. The extraction still holds, since it acts
as identity on these references. Normalize. The power sums of
any order of the positive eigenvalues of a reduced state
multiply under tensor products. Those of the unchanged factor
are positive, so they cancel. All positive power sums determine
a finite list of positive entries, for instance by recovering
the largest entry and its multiplicity and proceeding by induction.

Taking $d=D(A,H)$ proves the claimed network lower bound.
With a merged laboratory this is only a necessary condition on
the original protocol. The argument lets the members of the
merged group act jointly during extraction. The spectrum test
alone need not imply extractability, as the
[six-laboratory example](#a-source-on-five-of-six-laboratories-can-help)
below will show. The numerical bound is sharp because a common
$\mathrm{GHZ}_D$ suffices.

### Pair sources can be removed

Suppose all senders can use $q$ symbols with a common state
$\kappa$ and independent sources each missing some sender.
Suppose each remaining source has a vector in its support
with nonnegative coefficients in some product basis. This
includes every pair source by Schmidt decomposition. Then the
common state alone admits extraction of $\mathrm{GHZ}_D$,
so $\kappa$ and shared coins already suffice. For a proper
set $S$ the same extraction conclusion applies only to the
merged laboratories. We may keep any other sources while
removing all pair sources. Treat the sources to be kept as
one state $\kappa$ with trivial shares wherever necessary.

Choose one such pure component per remaining source and leave
the common state purified with its reference untouched. The
corresponding product $\omega$ has nonnegative entries. We can
cancel it from the local equivalences between $v_j\otimes\omega$
and $v_1\otimes\omega$ in the criterion.

Here is the cancellation argument. For $m\ge1$
copies of a vector and $m$ conjugate copies, at each site
contract the indices of its copies with the conjugate indices
according to any permutation of the $m$ positions. Leave the
reference indices free. These arrays distinguish orbits under
the product of the local unitary groups. Indeed invariant
polynomials separate compact orbits. Approximate a continuous
separator on their union by a polynomial in coordinates and
conjugates, then average over the compact group. Central
phases force balanced degrees and Schur--Weyl duality on each
site gives precisely the span of the permutation contractions.
This works coefficient by coefficient on the reference. See
[Tensor Network Methods for Invariant Theory](https://arxiv.org/abs/1209.0631)
for the contraction description.

Each contraction of a tensor product with $\omega$ multiplies
the array by the corresponding scalar contraction of $\omega$.
It is positive, since all entries are nonnegative and taking
the same nonzero entry in every copy gives a positive term.
Thus the arrays already agree without $\omega$. This gives
the required equivalence between $v_j$ and $v_1$, hence the
claim for a mixed common state by the criterion.

This proof only needs the scalar contractions to be nonzero.
For fixed local dimensions almost every pure auxiliary state
satisfies this simultaneously for all permutations and copy
numbers. Indeed these are countably many polynomial tests
and none vanishes identically, by the product-state example.
Take the unitarily invariant probability measure on the
unit sphere. Nonnegative coefficients give an explicit
sufficient condition even for very special states, for
instance smaller GHZ states.

### A source on five of six laboratories can help

In general the other sources can matter even when returned.
We use the binary five-cycle construction of
[Diao, The Tensor Spectrum of Stabilizer States and the Failure
of Cancellation](https://hexagonmath.org/abs/2612.01744v1).
The two inequivalent tensors and the catalytic transformation
are his, up to a local Fourier transform. We verify these facts
in this special case before adding an extra laboratory.

For an invertible symmetric $d$ by $d$ binary matrix $B$ let
$G_B$ be the five-party state with coordinates
$x_i\in\mathbb F_2^d$ and amplitudes
$$
            2^{-5d/2}(-1)^{\sum_i x_i^\top B x_{i+1}},
$$
where indices are cyclic. Put
$$
     U=G_{I_2},\qquad V=G_J,\qquad
     J=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad W=G_{[1]} .
$$
Then $U\otimes W$ and $V\otimes W$ are locally unitarily
equivalent. The three binary columns $110,101,111$ form a
basis with Gram matrix $J\oplus[1]$ for the identity form.
Make that change of variables at every party.

For completeness $U$ and $V$ themselves are inequivalent.
Write $X(v)$ for translation by $v$ and $Z(w)$ for the
phase $(-1)^{w^\top x}$. The $i-1,i,i+1$ marginal of $G_B$
equals
$$
           2^{-3d}\sum_{v\in\mathbb F_2^d}
                       Z(Bv)\otimes X(v)\otimes Z(Bv) .
$$
Indeed in the trace the two exterior variables force equality
of the two endpoints in bra and ket. The center can differ by
$v$, producing the displayed signs.

In this three-factor tensor the lines of the displayed factors
are intrinsic, as are their matchings. Contract the first leg
arbitrarily. The resulting span of tensors on the other two
legs is diagonal in two independent lists, so its only
nonzero simple tensors are the individual diagonal lines.
Repeat on another leg. Consequently a local equivalence from
$U$ to $V$ would send the center labels by a permutation $f_i$
of the four vectors and the endpoint labels by $J f_i$, up to
scalars on the operators. Looking at a shared endpoint gives
$f_i=f_{i+2}$, hence one permutation $f$ on the odd cycle.
At one site $X(v),Z(v)$ anticommute for $v=(1,0)$. Their
proposed images commute because $f(v)^\top J f(v)=0$.
This is impossible.

Give all six laboratories the common state
$$
          \kappa=2^{-1/2}
             (|0\rangle^{\otimes6}U+|1\rangle^{\otimes6}V),
$$
with the five-party factors at the first five sites. Give
only those five sites $W$ from an independent source. They
control the local changes of basis by their flag bits and
turn both branches into $U\otimes W$. This extracts a six-party
$\mathrm{GHZ}_2$ and returns $W$.

There is no such extraction from $\kappa$ alone. Its sixth
site has local rank two, so extracting a qubit leaves that
site in a fixed pure residual state. Conditioning on the
extracted qubit's basis would give two branches with orthogonal
local supports at each other site that are locally equivalent.
In the original state the only basis of the last qubit giving
such orthogonal supports is the flag basis up to phases and
order. A superposition with both coefficients nonzero puts
both flag sectors in the support of every one-site marginal,
since another flag is traced out. In fact the local marginal
for coefficients $a,b$ is
$(|a|^2|0\rangle\langle0|+|b|^2|1\rangle\langle1|)\otimes I/4$,
of rank eight if $ab\ne0$. In the flag basis,
equivalence of the branches would imply local equivalence of
$U,V$. This proves the obstruction. In the mod-four problem
these same resources decide whether six one-bit messages
suffice. The spectrum test alone would allow $\kappa$, because
the two five-party branches have identical Schmidt spectra on
each cut by cancellation of the spectra of $W$.

No number of pair sources can replace $W$ in this example.
The same proof works with additional flag-only laboratories
for every $n\ge6$. Since $W$ is returned it can be reused for
any finite number of copies.

### A concrete consequence

For $A=(\mathbb Z/4)^r$ and $H=2A$, every exact protocol with
$r$ bits at each sender extracts $r$ copies of the usual
two-level GHZ state. Binary labels for the basis identify
$\mathrm{GHZ}_{2^r}$ with that tensor product. In particular the
conclusion concerns all copies at once, even if each sender
uses a joint measurement and the decoder is arbitrary.
There are intermediate dimensions. Take
$A=\mathbb Z/2\oplus\mathbb Z/8$ with $H$ generated by $(1,2)$.
Then $q=4$ and $D=2$. The first coordinate extends the quotient
to the parity of a multiple of the generator. No retraction can
exist, since any map into a group of order four cyclic sends
$(1,2)$ to an element of order at most two.

## Which senders can use the minimum alphabet?

Fix allowable source incidences, with arbitrary finite-dimensional
states at those sources. Let $G$ join any two senders belonging
to a common quantum source. The hidden classical pads are free,
including when $G$ is disconnected. If using only coins on edges,
require the graph including the classical edges to be connected.

**Theorem.** Suppose $D(A,H)>1$. Prescribe a set $S$ of at least
two senders that must each send just $q$ symbols. Other senders
$T$ may use any finite alphabets. If $T$ is empty a common source
is necessary and sufficient. If $T$ is nonempty the exact
conditions are

1. some source serves all of $S$ and at least one member of $T$,
2. the graph induced by $T$ in $G$ is connected.

This concerns the existence of suitable states of arbitrary
finite size on these incidences. Extraction after merging for a
**given** collection of states need not provide the required
separate operations.

For necessity use the decoder reduction on the prescribed $S$,
whether or not other words are also minimal. This gives the
first condition. For the second, keep all the individual inputs
at $T$. For a fixed character $\chi$ the merged observable
$U_T(x_T,\chi)$ on the joint marginal support depends only on
$\sum_{i\in T}x_i$. Indeed for a given total, use the same
completing inputs at $S$ in the perfect product equation. The
two observables then agree on the state, hence on the support.

If $G[T]$ is disconnected, the marginal support factors over
components after fixing the coins. The merged observable
preserves that support by the perfect product equation, so its
compression is unitary there. Compress the component
measurements to their supports. The merged observable is the sum of the product
effects weighted by the character of the merged answer. A
unitary obtained with unit-modulus coefficients in this way
commutes with every effect. To see this, on an eigenvector the
expectation is an extreme point of the unit disk. For every effect of a different phase the expectation is
therefore zero, so positivity makes it kill that vector. Sum over the outcomes
outside one component to get commutation with its effects.
The fixed total can be placed entirely outside that component,
so the observable commutes with every all-zero effect in every
component. Thus it commutes with $U_T(0,\eta)$ for every
character $\eta$. The action on lists in the extraction proof
is trivial at $T$, forcing $D=1$, a contradiction.

### Applying phases along a tree

Here is the tool for sufficiency. Let $Q$ be a finite abelian
$p$-group. At the root of a tree a laboratory holds a register
with basis $|z\rangle$, $z\in Q$. At each vertex $v$ a local
input specifies a function $g_v:Q\to\mu_{p^b}$ to the complex
$p^b$-th roots of unity. There is a finite protocol using only
independent maximally entangled pairs on tree edges and no
messages between laboratories. For each nonzero branch of local
outcomes it acts on the register, up to a scalar, as
$$
         |z\rangle\longmapsto \left(\prod_v g_v(z)\right)
                                           \gamma(z)|z\rangle
$$
for a character $\gamma$ known from the joint record. The
laboratory holding the register need not know $\gamma$. This
statement holds also in the presence of an entangled reference.
The resources are independent of the functions. Each laboratory
uses only its own function, its own outcomes and the public tree.

Write $\Delta_u g(z)=g(z)/g(z+u)$. A sufficiently long iterated
difference is identically one, uniformly in the shifts. Indeed
in exponents modulo $p^b$ the differences are $I-T_u$ for
translations $T_u$. If $Q$ has cyclic factors of sizes $q_j$
with generating translations $T_j$, every difference is a
polynomial without constant term in the $I-T_j$. Modulo $p$,
$(I-T_j)^{q_j}=I-T_j^{q_j}=0$. Thus any product of
$1+\sum_j(q_j-1)$ differences vanishes modulo $p$. Grouping
$b$ such products gives zero modulo $p^b$.

Apply the root's own phase locally. Consider one child $v$
and the task of applying the product of the phases in its
whole subtree on the register of its parent. Suppose $r$
differences suffice to make each function a constant times
a character, for all shifts. Prove this task first by induction
on subtree height for all $r$, then for fixed height by induction
on $r$. At $r=0$ apply nothing, reporting the characters, so
their inverse product serves as $\gamma$.

On the edge to $v$ prepare
$|Q|^{-1/2}\sum_w|w,w\rangle$. At the parent subtract $z$
from its half coherently and measure that half in the ordinary
basis. Given result $u$, the child has a coherent copy with
label $z+u$. On this copy the child applies its local phase
and invokes the shorter-tree procedures for all its children.
It then measures in the Fourier basis. Writing $g$ for the
whole subtree product, the original register has acquired
up to a scalar the phase
$$
             g(z+u)\gamma_1(z+u)\gamma_2(z+u),
$$
where the first character comes from the shorter trees and
the second from the Fourier measurement. Shifted characters
are known characters of $z$ up to constants.

The parent knows $u$. For $u=0$ this finishes the task. For
$u\ne0$ it still wants $\Delta_u g(z)$, the product of the
individual differences. Obtain it up to another character
by induction for the same subtree with $r-1$. To avoid
communicating $u$, set aside independent resources for every
possible nonzero $u$. The subtree laboratories perform all
these protocols in parallel, each using only the corresponding
difference of its own function. Only the parent chooses which
one to couple to the actual register. Unselected branches can
be run on independent dummy registers. All their conditioned
effects are scalars on the actual register. The reader knows
which branch to use. This proves the induction with finite
resources and no selection of successful trials. Each local
sequence can be folded into one measurement with a classical
outcome. When $r=1$ only one pair per edge is needed.

### From phases to words

Pick $c\in T$ in the source from condition 1. Use just a
$\mathrm{GHZ}_{D(A,H)}$ on $S\cup\{c\}$ from that source.
For a minimizing $L$ write $x_i=h_i+y_i$ as in the
[construction](#achievability). Use the Fourier procedure for
the $y_i$. It suffices that $c$ apply the character phases for
the sum of all residual inputs at $T$.

Factor $A$ and $L$ over primes, choosing extensions separately
on each primary part. For each prime the GHZ index lies in
the $p$-group $Q=\widehat{L_p}$. An input $y_j$ at $j\in T$
specifies $g_j(\chi)=\widetilde\chi((y_j)_p)$, whose values
have $p$-power order. Apply the tree procedure on a spanning
tree of $G[T]$ rooted at $c$. Each edge can use an independent
part of a source covering it. The remaining product of
characters just translates the Fourier outcome by a value
computed by the reader. Send all tree records and all $h_j$
from $T$ along with the Fourier result from $c$. Each sender
in $S$ reports only its single symbol $h_i+a_i\in H$. Mask
all inputs first. All reports, including shift and correction
data, are then from masked inputs. The two graph conditions
imply connectivity, so the sources can supply the masks as
well.

For $A=\mathbb Z/4$ and $H=2A$, the phase is
$g_v(z)=\mathrm i^{x_v z}$ for a bit $z$. One difference is
a character up to a scalar. Report the Fourier bit at each
site, the shift bit on each tree edge at its parent and
the low bit of each non-root tree input. The extra correction
at $v$ is this low bit times the XOR of the shifts along
the path from $c$. In particular sources on $123,34$ give
word lengths $1,1,2,2$. See [source size](SOURCE-SIZE.md)
for sharper word counts when several neighbors can use one
source together.

## Classical word lengths

Fix all coins for correctness to give deterministic classical encoders.
Let $C_j$ be any nonempty cell at sender $j$, that is, the
preimage of one word. The sumset $\sum_{j\ne i} C_j$ projects
injectively to $A/H$. Otherwise two distinct sums differing by
an element of $H$ could both be completed by the **same** input
at $i$, giving a common record and different answers.

This yields a general necessary condition. Let $m=|A/H|$ and
let $d$ be the largest order of a subgroup of $A$ meeting $H$
only at zero. For alphabet sizes $a_j$,
$$
 \sum_{j\ne i}\left(\left\lceil\frac{|A|}{d a_j}\right\rceil-1\right)
                        \le \frac{m}{d}-1\qquad (1\le i\le n).
                                                        \tag{1}
$$
Indeed take largest cells. The stabilizer $J$ of the sumset is
disjoint from $H$ except at zero. By
[Kneser's theorem](https://arxiv.org/abs/1303.3539)
the size of the sumset is at least
$|J|+\sum_{j\ne i}(|C_j+J|-|J|)$, and it is at most $m$.
For the iterated form pass to the quotient by $J$, where
every partial sum is aperiodic. Since $|C_j+J|$ is a multiple of
$|J|$ we get
$$
 \sum_{j\ne i} (u_j-1) \le m/|J|-1,\qquad
 u_j=\left\lceil |A|/(a_j |J|)\right\rceil .
$$
By primary decomposition $|J|$ divides $d$. Indeed the maximum
is a product of the maxima on the primary parts, and in a
$p$-group all subgroup orders are powers of $p$. Also $d$
divides $m$ by injection into $A/H$. For $k=d/|J|$,
$\lceil u_j/k\rceil-1\le(u_j-1)/k$. Thus the integer on the
left of (1) is at most $m/d-1/k$, proving (1).

### One cyclic sum

Take a prime $p$, $q=p^e$ with $e\ge1$, $M\ge1$ arbitrary
and $A=\mathbb Z/(qM)$, $H=M A$. We ask for the quotient of
the sum by $M$, modulo $q$. Measure messages in base-$p$
digits, with fixed lengths $b_i$. Let $R$ be the largest power
of $p$ dividing $M$ and put
$$
                  w_i=\max(1,qR/p^{b_i}).
$$

**Theorem.** The classical lengths are achievable exactly when
$$
            \sum_{j\ne i}(w_j-1)\le R-1
                            \quad\text{for each }i.               \tag{2}
$$
The minimum total length has the closed form
$$
 \begin{aligned}
 m_0&=n-1,\qquad B=R+n-2,\qquad
 w=p^{\lfloor\log_p(B/m_0)\rfloor},\\
 t&=\left\lfloor\frac{B-m_0 w}{(p-1)w}\right\rfloor,\qquad
 C=n\log_p(qR/w)-t .
 \end{aligned}                                                    \tag{3}
$$
For $R=1$ all senders can use $e$ digits classically. For $R>1$
reaching $e$ digits each needs the product of the sources
serving everyone to have Schmidt number at least $q$ on every cut. Indeed the generator $M$
cannot map to a generator of any nontrivial $p$-power quotient
of $H$ under a homomorphism from $A$.

For (2) apply (1) with $d=M/R$. Equivalently restrict the inputs
to multiples of $M/R$. Conversely we can reduce all inputs to
the case $M=R$. Multiply by the inverse of $M/R$ modulo $qR$.
A promised sum $Ms$ then maps to $Rs$.

In $\mathbb Z/(qR)$ partition each sender's residues into
successive intervals of width $w_i$ starting at a fixed offset.
Condition (2) forces $w_i\le R$. Take offsets with sum one.
Each sender reports just the interval containing its input.
Lift any received intervals to the integers. The sum interval
starts at $1\bmod w_*$ for $w_*=\min_i w_i$, since all widths
are powers of $p$ and $w_*$ divides $R$. Its diameter is
$$
              \sum_i(w_i-1)\le R+w_*-2 .
$$
The first multiple of $R$ is at distance at least $w_*-1$
from the start, so there is room for at most one such
multiple. This recovers the answer. Apply the masking reduction.

To minimize cost write $w_i=p^{v_i}$ with $0\le v_i\le\log_p R$.
Discarding surplus digits, minimize cost by maximizing $\sum v_i$
under the constraint that the $n-1$ largest widths sum to at
most $B$. If the largest and smallest exponents differ by two
or more, move one unit from a largest to a smallest. The sum
of widths decreases and the minimum does not decrease, so the
constraint persists. Repetition terminates by the decrease of
the sum of squares. Thus an optimum has two consecutive widths
$w,pw$ or a single width. The largest feasible common width is
$w$ from (3), and the remaining budget permits $t<n-1$ widths
to be enlarged. Any balanced list with smaller minimum has
every width at most $w$. This proves (3).

The same argument gives a useful case with arbitrary
alphabets. For any $q\ge2$ and $A=\mathbb Z/(qM)$, take $d$
to be the largest divisor of $M$ coprime to $q$, set $R=M/d$
and $w_i=\lceil qR/a_i\rceil$. Then (2) remains necessary by
(1), since the subgroup of each order dividing $qM$ is unique.
Reduce to $M=R$ by multiplying by the inverse of $d$ modulo
$qR$. If $w_*$ divides $R$ and every $w_i$, (2) suffices.
Choose the same offsets and allow the last interval of each
partition to be shorter. Its starting point still has the
required residue modulo $w_*$. This includes the case where
one sender has at least $qR$ symbols.

For $p=q=2$ and $M$ a power of two these are the full input domains of the
[modular sum problem](https://arxiv.org/pdf/quant-ph/9710054#page=5)
of Buhrman, van Dam, Høyer and Tapp. They study broadcasts for
the parties to compute an answer, in particular allowing a
party to speak after receiving the other words. The simultaneous
length region above uses a separate reader and no such final
step. The same interval idea gives an upper bound under the
[half-domain restriction](KNOWLEDGE-COST.md#larger-alphabets-at-the-input).

### Several sums modulo four

Let $A=(\mathbb Z/4)^r$, $H=2A$ and $r\ge1$. One can also
append an independent sum in any finite abelian group $B$
of order $2^a$ with no restriction on that sum, replacing
$(A,H)$ by $(A\oplus B,H\oplus B)$. Take $a=0$ for just the
original $r$ coordinates. Now $D=2^r$ still. Killing the
first $H$ suffices. Conversely for $h=2u$ write
$\pi(u,0)=(h',b')+L$ for an admissible extension. Then
$\pi(h,0)=(0,2b')+L$, hence $(h,-2b')\in L$. So $L$ projects
onto the first $H$.

**Theorem.** For bit lengths $b_i$, let $s_i=(2r+a-b_i)_+$.
The exact classical region is
$$
                  \sum_{j\ne i}s_j\le r\qquad(1\le i\le n).
                                                                    \tag{4}
$$
The minimum cost in bits is
$$
                n(2r+a)-r-\lfloor r/(n-1)\rfloor .                  \tag{5}
$$
Thus one copy of the full mod-four problem costs $2n-1$ bits.
For three senders two copies together take nine bits, saving
one over separate transmission. Every sender can use just
three bits in this example.

Write $\bar x$ for reduction modulo two of the first $r$
coordinates. Choose a largest cell at every site other than
$i$. Two tuples in their product with equal sums of reductions
have equal sums by injectivity of the sumset above. Swap their
entries at any one site. The sums of reductions stay equal,
so the new sums too are equal. Twice the difference of the
swapped entries must be zero. Thus the entries have the same
reduction. Within one cell no different entries have the
same reduction, by completion at another site. Hence the
whole **product of cells** maps injectively into the $2^r$
possible sums of reductions. The largest cells have sizes
at least $2^{s_j}$, proving (4).

Here are two ways of saving bits.

* On one coordinate, one sender can save one bit by sending
  only its high bit. The others send both bits, so the promise
  gives the missing low bit.
* On a block of $n-1$ coordinates all $n$ senders can save one
  bit **each**. Pick $c_i$ in $(\mathbb Z/4)^{n-1}$ summing to
  zero, the first $n-1$ being the coordinate vectors.
  Each sender reports its unordered pair
  $\{x_i,c_i-x_i\}$. The involution has no fixed point, so the
  cost is $2(n-1)-1$ bits each. Changing the choice of entries
  preserves the promise only if nobody changes or everyone
  changes. Indeed the $\bar c_i$ sum to zero with no proper
  nonempty subsum zero. Simultaneous change negates the answer,
  which fixes it because the answer has order dividing two.

Use the second construction on $t=\min_i s_i$ disjoint blocks.
The remaining $\sum_i(s_i-t)$ individual savings fit in
$r-(n-1)t$ coordinates by (4). Send any additional $B$ inputs
in full. Mask before encoding as usual. This proves sufficiency.
Since $\sum_i s_i\le r+t$ and $(n-1)t\le r$, taking as many
blocks as possible gives (5).

### A product bound and rigidity at the first saving

More generally, go back to an arbitrary finite abelian $A$
and write $A[m]$ for the elements killed by $m$. Suppose
$$
                    2A\le H,\qquad A[2]\le H .
$$
Write $\bar x$ for the image in the binary vector space $A/H$,
of dimension $r$. The swap argument works without change.
The first inclusion preserves equality of reductions after
a swap, and the second ensures that twice a difference can
vanish only for entries with equal reductions. Thus for arbitrary
alphabets of sizes $a_j$,
$$
                \prod_{j\ne i}\lceil |A|/a_j\rceil\le 2^r .
$$

**Theorem.** Suppose $r=n-1$. All senders can use $|A|/2$
symbols each exactly if $A=H+A[4]$. Every correct deterministic
encoding with these alphabet sizes is a pairing of the form
$$
       \tau_i(x)=x+c_i+\Lambda(\bar x),\qquad
       \sum_i c_i=0,\quad c_i\in A[4],\quad
       \Lambda(\bar c_i)=2c_i ,                                      \tag{6}
$$
where $\bar c_1,\ldots,\bar c_{n-1}$ form a basis of $A/H$ and
$\Lambda:A/H\to A[2]$ is linear. Each sender reports the pair
containing its input, up to relabeling.

For necessity, equality in the product bound forces every
largest cell to have size two, hence all cells are pairs.
Let $\tau_i$ exchange the members of each pair. Given any
valid input and its record, there are precisely two valid tuples
in the corresponding product of pairs. Choose either entry
at one site and the sums of reductions from the other $n-1$
cells run bijectively through the whole quotient. The two
valid tuples differ at every site by the same bijectivity.
Thus applying all $\tau_i$ preserves the sum of every valid
tuple.

Put $F_i(x)=\tau_i(x)-x$ and $c_i=F_i(0)$. Then $\sum c_i=0$
and $\sum_i F_i(x_i)=0$ whenever $\sum\bar x_i=0$. Varying
one entry by $H$ gives dependence only on $\bar x_i$.
After subtracting the constants, putting the same reduction
at two places gives opposite functions, hence a common function
of order dividing two by using a third place. Reductions
$u,v,u+v$ then give additivity. Call this linear map $\Lambda$.
The involution identity gives $2c_i=-\Lambda(\bar c_i)$, so
$4c_i=0$ and $2c_i=\Lambda(\bar c_i)$. The $\bar c_i$ have
no proper nonempty subsum zero by injectivity for the cells
of zero. They span the quotient. Thus $A=H+A[4]$.

Conversely lift a basis to $A[4]$ and put $c_n=-\sum_{i<n}c_i$.
Define $\Lambda$ by its required values on this basis. The
equation at $c_n$ holds automatically. Formula (6) gives
fixed-point-free involutions. A proper nonempty subset of
switches breaks the promise, and switching everyone adds
$\sum c_i+\Lambda(\sum\bar x_i)=0$. Apply masking for privacy.

For $A=(\mathbb Z/4)^{n-1}$ and $H=2A$, necessarily
$\Lambda(\bar x)=2x$ so $\tau_i(x)=c_i-x$. Thus at the first
block length where joint encoding saves a bit, **every**
classical optimum uses simultaneous inversion for almost every
fixing of its coins. Indeed equality in (5) forces exactly one
bit saved at each site. For $A=(\mathbb Z/8)^{n-1}$ and $H=2A$
the product bound still permits one saved bit each, but
$A[4]\le H$ rules this out. In that case $n-1$ savings are
optimal, realized by saving a single low bit in each coordinate.

## Context and finite checks

The three-party example and the larger modular sum are from
[Cleve and Buhrman](https://arxiv.org/abs/quant-ph/9704026)
and [Buhrman, van Dam, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9710054).
Their repeated three-party Boolean task asks whether all answers
are one. Here a separate reader must recover the whole vector.
For the phase protocol and generalizations of Mermin's game see
[Boyer](https://arxiv.org/abs/quant-ph/0408090) and
[Gogioso and Zeng](https://arxiv.org/abs/1702.01772).
For the relation to GHZ self-testing see
[Kaniewski](https://arxiv.org/abs/1604.08176) and
[Breiner, Kalev and Miller](https://arxiv.org/abs/1806.04744).
The character corrections in the tree protocol are related to
[instantaneous nonlocal computation](https://arxiv.org/abs/1511.02839).
All results here concern zero error. We make no claim about
robustness or optimal entanglement cost on the tree edges.

Run `./check.sh subgroup_sums`. For 99 inclusions of small
finite groups the check compares direct extension tests with
the orbit lengths of all normalized lists of character lifts.
Other checks cover 27,582 scalar length lists, 177 interval
decoders and 12,117 feasible lists of savings in the vector
problem. In the first three-sender block, 96 deterministic triple
pairings up to message names survive the necessary conditions
and the correctness test. All are simultaneous inversions. The
check verifies all 1,024 equally weighted masked inputs and
their deletion records for one choice of constants.

The phase checks keep the complete set of relative phase and
correction pairs for 1,995 small function and path choices.
They also test cumulative shifts on three branching trees.
For the five-cycle example the check verifies the binary change
of basis, both three-site marginal formulas and the obstruction
for every label permutation. These are finite tests. The general
theorems above have written proofs.

Claude Opus 5.6 suggested returning the other sources intact,
the general criterion for that extraction, the tree version of
the phase procedure, the ceilings in (1) and the extension
of (6) to elements of order dividing four. The five-cycle
construction used to show the effect of an extra source is
due to Diao as credited above.
