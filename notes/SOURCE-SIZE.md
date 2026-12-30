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

**Theorem.** Write $k$ for the largest source size, $n\ge3$ for the
number of senders. On a connected source graph with $k<n$,
$$
     2n-k+1\ \le\ L\ \le\ \min(2n-1,2n-k+\ell-1)
$$
where $\ell$ is the length of any covering list starting at a largest
source, each subsequent source meeting the union so far and adding
at least one sender. In particular if two intersecting sources cover
everyone, one of maximum size, the lower bound is attained.
This includes $k=n-1$. For $k=n$ the answer is $n$.

With five senders the following are exact.

| Independent sources | Total bits |
|---|---:|
| Every pair, no larger source | 9 |
| $\{1,2,3\},\{3,4\},\{4,5\}$ | 9 |
| $\{1,2,3\},\{3,4,5\}$ | 8 |
| A source serving four, plus any connection to the fifth | 7 |
| One common quantum source | 5 |

Thus the largest source size alone does not give the cost.
[The original argument](KNOWLEDGE-COST.md#the-size-of-a-shared-source)
gives the lower bound, the classical cost $2n-1$ on every connected
graph and the cases $k=2,n$. We prove the other upper bound and
the five-sender obstruction.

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

## What four classical symbols can carry

We need two finite-dimensional facts. A reflection is a self-adjoint
unitary. Operators called contractions have norm at most one.

**Lemma 1.** Let $U,V$ be anticommuting reflections on $R$. At
most four positive operators $\tau_t$ on $R\otimes D$ sum to a
positive definite operator. Suppose for each $t$ there are Hermitian
contractions $X_t,Y_t$ on $D$ such that on every vector $\eta$ of
the support of $\tau_t$,
$$
 (U\otimes I)\eta=(I\otimes X_t)\eta,\qquad
 (V\otimes I)\eta=(I\otimes Y_t)\eta .
$$
Then all four operators are nonzero, their supports form a direct
sum and each is the full solution space of its matching equations.
Each has full marginal support on $D$. Every $X_t,Y_t$ pair consists
of anticommuting reflections on $D$. The products $Y_tX_t$ cannot
all coincide.

**Proof.** Let $D_t$ be the marginal support on $D$. It is spanned
by partial inner products of the support vectors against $R$. The
two equations imply invariance of $D_t$, the reflection identities
and anticommutation there. In particular
$(UV\otimes I)\eta=(I\otimes Y_tX_t)\eta$. Any anticommuting pair
of reflections acts as $\sigma_z,\sigma_x$ on a qubit tensored
with an identity, since the second interchanges the eigenspaces
of the first unitarily. Apply this on $R$ and $D_t$. The matching
equations fix the two qubits to the maximally entangled line through
$|00\rangle+|11\rangle$. The support dimension is at most
$\dim R\dim D_t/4$. Full rank of the sum forces four terms, equality
and $D_t=D$ for all $t$, with direct sum of the supports. They need
not be orthogonal. If all products agreed, $UV\otimes I$ would equal
one operator $I\otimes Y_tX_t$ everywhere. The latter commutes with
$U\otimes I$ while the former anticommutes with it.

**Lemma 2.** Let $(\Phi_u)$ be at most four completely positive
maps on states from $D$ to $E$ with
$$
      \sum_u\Phi_u(\rho)=(\operatorname{tr}\rho)\sigma_E
$$
for a positive definite density operator on $E$. Suppose
anticommuting reflections $X,Y$ on $D$ are recovered as
$\sum_u\Phi_u^*(F_u)$ and $\sum_u\Phi_u^*(G_u)$ for Hermitian
contractions on $E$. The adjoints use the trace pairing. Write
$D=\mathbb C^2\otimes L$ with the two reflections acting on the
first factor as $\sigma_z,\sigma_x$. Then every $\Phi_u^*(M)$
acts on that same qubit factor alone. Every $\Phi_u(I_D)$ has
full support on $E$, and all four labels occur.

**Proof.** Take a reference qubit $R$, a maximally entangled
vector $\Omega=(|00\rangle+|11\rangle)/\sqrt2$ on $R$ and the
first factor, and any unit $w\in L$. Define
$$
 \tau_u(w)=(\mathrm{id}\otimes\Phi_u)
    (|\Omega\rangle\langle\Omega|\otimes|w\rangle\langle w|).
$$
They sum to $I_R/2\otimes\sigma_E$. The correlations with
$\sigma_z\otimes F_u$ sum to one by recovery and the same holds
for $\sigma_x\otimes G_u$. Each term is at most the trace of the
corresponding positive operator. Thus each contraction fixes the
corresponding support. Lemma 1 applies with the same equations
for all $w$. The supports are fixed and form a direct sum. Left
multiplication of the fixed total by the projection along the
other summands recovers $\tau_u(w)$ independently of $w$.
Its marginal has full support, giving the rank claim.
Taking matrix entries on $R$ shows that $\Phi_u(A\otimes
|w\rangle\langle w|)$ is independent of $w$. Since rank-one
projections span the matrix space, $\Phi_u(A\otimes B)$ depends
on $B$ only through its trace. This proves the adjoint assertion.

## Why the chain needs nine bits

Use sources $\{1,2,3\},\{3,4\},\{4,5\}$. Suppose eight bits suffice.
No word is empty. The [source bound](KNOWLEDGE-COST.md#from-short-messages-to-a-parity-game)
forces exactly two one-bit words at members $A,B$ of the triple.
The remaining member $C$ and senders 4 and 5 each have two bits,
with words $t,u,v$. The decoder is
$$
               a_A\oplus a_B\oplus h(t,u,v)
$$
by flipping one-bit coordinates. Now condition on any common
classical randomness for correctness, keeping this original
decoder. This conditioning need not preserve privacy.

Set $x_C=0$ and write $d,e$ for the inputs of 4 and 5.
With $d=0$, varying $x_A,x_B,e$ gives the
[three-laboratory game](KNOWLEDGE-COST.md#a-common-source-is-necessary-for-perfect-parity)
at $A,B,T=\{C,4,5\}$. Use the notation $X_i,Y_i$ for reflections
at inputs zero and one, $P=X_AX_BX_T$, $W_i=X_iY_i$ and $\psi$
for the product of independently purified states with private
ancillas. Recall $W_i\psi$ is the same unit vector for all three
laboratories, $W_i^2\psi=-\psi$, $P\psi=\psi$ and
$PW_i\psi=-W_i\psi$.

If $C=1$ or $2$, take $A$ the other and $B=3$. Dilate each local
measurement to projectors separately, with one initialized ancilla
working for either setting. Indeed extend the isometry
$v\mapsto\sum_a\sqrt{M_a}v\otimes|a\rangle$ to a unitary.
Since $C$ has fixed input, the two merged reflections have the form
$$
 X_T=\sum_t P_t\otimes X_T^{(t)},\qquad
 Y_T=\sum_t P_t\otimes Y_T^{(t)}
$$
with $P_t$ the measurement at $C$ and the superscripted operators
acting at 4 and 5. Dilating only the merged result could lose
this property. For nonzero $P_t\psi$ the identity
$W_A P_t\psi=W_T P_t\psi$ has a product state on both sides.
The first factor is the triple with private systems at $A,C$.
The second consists of all other sources and private systems.
On this block one unitary acts on the first factor alone and
one on the second alone. Their common value must be a scalar
multiple of $P_t\psi$ of equal norm. But $P$ commutes with
$P_t$, fixes $P_t\psi$ and negates the common value. Impossible.

Thus $C=3$. On the joint systems $R$ of $A,B$, including their
local dilation ancillas, use
$$
            U=X_A X_B,\qquad V=-X_A Y_B .
$$
These act on the support of the marginal of $R$ since, on $\psi$,
each acts like a reflection on the complement by perfect correlation.
They anticommute on this support since $(X_BY_B)^2\psi=-\psi$.
Restrict $R$ to the support. Now take $x_A=0$, $x_B=d\oplus e$.
For $de=00,01,10,11$ the sign $(-1)^{h(t,u,v)}$ must respectively
match $U,V,V,-U$ exactly, by evaluating $f$.

Let $D$ be sender 4's share of the source $\{3,4\}$ and $E$
sender 5's share of $\{4,5\}$, both restricted to their marginal
supports. Absorb private systems into local measurements.
The unnormalized states $\tau_t$ on $R\otimes D$ after sender
3's measurement sum to a positive definite product, by source
independence and ignoring the measurement. Sender 4's local
measurement on $D$ and its other share gives a completely positive
instrument $\Phi_{d,u}$ from $D$ to $E$ with the sum rule in
Lemma 2, by no signalling. Use the same four labels $u$ for both
settings, allowing zero maps. If sender 5 has measurement
$(M_{v|e})$ put
$$
 F_{tu,e}=\sum_v(-1)^{h(t,u,v)}M_{v|e},\qquad
 L_{t,d,e}=\sum_u\Phi_{d,u}^*(F_{tu,e}).
$$
These are contractions because the adjoints sum to a unital map.
The correlations with the required axis sum over $t$ to one,
so each attains its own bound $\operatorname{tr}\tau_t$.
This gives matching on each support.

Apply Lemma 1 with $X_t=L_{t,0,0}$ and $Y_t=L_{t,0,1}$.
By the repeated axis and full marginal support,
$L_{t,1,0}=Y_t$ on all of $D$. Apply Lemma 2 at $d=0$ with
a fixed $t_0$. All $X_t,Y_t$ act on one qubit factor.
The $X_t$ commute, being sharp signs obtained from the one
measurement with effects $\Phi_{0,u}^*(M_{v|0})$. Each effect
is supported in the eigenspace of the sign assigned to it,
since the effects with that sign sum to the spectral projection.
So every sign commutes with every effect. A qubit reflection
commuting with $X_{t_0}$ and having both eigenvalues is
$X_t=\epsilon_t X_{t_0}$ for a sign $\epsilon_t$.

Let $\Pi_\pm$ be the spectral projections of $X_{t_0}$. Then
$$
 \sum_u\operatorname{tr}(\Phi_{0,u}(\Pi_\pm)F_{tu,0})
       =\pm\epsilon_t\operatorname{tr}\Pi_\pm .
$$
On the support of each output the contraction $F_{tu,0}$ must
be the indicated extreme sign. For each $u$ these supports span
$E$ by Lemma 2. Consequently $F_{tu,0}=\epsilon_t F_{t_0u,0}$
for every word available at $d=1$, since all four occur at $d=0$.
Using the instrument for $d=1$ yields $Y_t=\epsilon_t Y_{t_0}$.
But then all $Y_tX_t$ coincide, contrary to Lemma 1.

This proves the lower bound and the classical protocol gives nine.
The obstruction did not use the length of sender 5's word.
Joining the sources as above gives lengths $(1,1,2,3,2)$.

**Changing one source to classical.** For four senders on
$\{1,2,3\},\{3,4\}$ the quantum cost is six. If the last source
is classical only, seven are needed. Otherwise two one-bit
senders belong to the triple. Condition on classical randomness,
including sender 4's private coins. Keep the remaining triple
member's input fixed and vary sender 4's input in the merged
laboratory. Both merged answers are functions of the same
fixed measurement. Their reflections commute after a common
projective dilation, contradicting $W_T^2\psi=-\psi$.

## Checks and scope

Run `./check.sh knowledge_quantum`. [The check](../checks/knowledge_quantum_check.py)
enumerates initial branches, signs, masks and whole record laws
for the two five-sender networks and three six-sender examples,
including a single lab joining three sources. It checks every
one-word omission. These are finite tests of the protocols. The
lower bounds are written proofs. The exact cost on general source
patterns remains open here.

Claude Opus 5.6 suggested the extension from two sources to a tree
and reviewed the four-label and five-sender arguments. The full
manuscript is `knowledge.tex` in the separate manuscript checkout.
