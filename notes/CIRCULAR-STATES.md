# What a receiver can collect from a circle

Put seven stationary labs at equally spaced points on a unit
circle about a sender. Each gets one carrier. Give a receiver
access to **five consecutive** labs. Compare what a receiver
allowed to pick **any five** could learn.

| Which groups must stay ignorant? | Bits, same possibilities | Bits, same probabilities | Qubits, same possibilities | Qubits, same probabilities |
|---|---:|---:|---:|---:|
| Any five | 3 | 2 | 16 | 8 |
| Five consecutive | 4 | 4 | 16 | 16 |

The entries count messages. All seven together must read the
chosen message without error. The sender can use private randomness
or prepare mixed states. Each test is a separate joint measurement
on the indicated carriers, with no other data. The first row
is proved in [local states](LOCAL-STATES.md). Here we solve the
second problem at **all** lengths. With bits and two omitted
sites, [one graph test](OMITTED-PAIRS.md) gives both rows and
also determines how many fair coins suffice for two messages.

## A deadline

Use speed one in the plane. Every carrier arrives. The sender
launches at zero, and the labs forward at time one to one chosen
stationary receiver. The receiver can choose any location on
the circle. With a common deadline $T$ the sites heard from
are those with chord distance at most $T-1$. Receipt includes
ties. To allow $t$ consecutive sites out of $n$, take
$$
           T=1+2\sin\left(\frac{(t-1)\pi}{2n}\right)
                       \qquad (1\le t\le n).
$$
Every possible set lies in a $t$-site arc, and every such arc
is attained by choosing its midpoint. For $t=0$ take $T<1$.
The full read can use a different receiver at the centre at
time two. These alternatives never require a copy of a qubit.

## Exact numbers

Write $b=n-t$ for the length of the unseen arc.

* Bits give exactly $2^b$ messages under either requirement.
* Qubits give exactly $2^{\min(n,2b)}$ under either requirement
  **except** when $n$ is odd, $n\ge3$ and $b=1$. Then four
  messages can stay possible, but only two give equal states.

With $D$ levels at every site the answers are $D^b$ and
$D^{\min(n,2b)}$. The only exception is the one above,
specific to qubits. The [extension to arbitrary dimensions](#every-local-dimension)
uses the four-party absolutely maximally entangled state in
dimension six.

The same conclusions hold for any family of subsets with the
same maximal arcs. The [rank bound](LOCAL-STATES.md#the-number-of-possibilities)
gives all the upper bounds except the odd case, covered by the
[shadow inequality](LOCAL-STATES.md#the-odd-case). The rank
bound for possibilities on qubits always has an existence
proof. We construct states attaining the asserted numbers
with identical local probabilities. In fact every tested
reduction is maximally mixed. The cases $b=0$ and $t=0$ are
immediate. For the odd exception use parity.

## A matrix for the bits

For $1\le h\le n$ take a binary $h$ by $n$ matrix $C$ such
that any $h$ consecutive columns form a basis, including at
the join. Compare the adjacent independent rows of
[Vaddi and Rajan](https://arxiv.org/abs/1605.08998). Here is
a short existence proof over any field.

For $n=h$ use the identity. When $n\ge2h$, take the matrix
for $n-h$ and duplicate its first $h$ columns in place. New
windows at the join are cyclic shifts of a basis. For
$h<n<2h$ use the orthogonal complement of the row space
for $n-h$ rows at length $n$. A set of $h$ coordinates is an
information set for this complement exactly when the remaining
coordinates are an information set for the original space,
by solving the linear equations on them. The recursion decreases
$(n,h)$ in lexicographic order.

Use $h=b$ and send a uniformly random binary vector $z$ with
$Cz$ equal to the input. Every visible string has exactly one
completion for each input.

## When at most half is visible

Use the matrix with $h=\lfloor n/2\rfloor$ and let $L$ be
its row space. Neither $L$ nor $L^\perp$ contains a nonzero
vector supported in a visible arc. Indeed its complement
contains consecutive bases for both codes. The binary Pauli
labels $(u,v)$ with $u\in L$ and $v\in L^\perp$ give $n$
independent commuting generators. As in the
[sign construction](LOCAL-STATES.md#the-construction), use
the simultaneous eigenstates. They form a basis of $2^n$
states. This is the planar uniform state setting of
[Doroudiani and Karimipour](https://arxiv.org/abs/2004.00906)
and [Wang](https://arxiv.org/abs/2106.12209).

## When at least half is visible

We need $2b$ independent commuting generators such that no
nonconstant product vanishes on a whole unseen arc. A convenient
sufficient condition is a matrix $G$ over
$\mathbb F_4=\{0,1,\omega,\omega^2\}$, $\omega^2=\omega+1$,
with
$$
  G\text{ of size } b\times n,\qquad G\overline G^{\,T}=0,
  \qquad\text{any } b\text{ consecutive columns independent}.
$$
Here $\bar x=x^2$. Use the additive identification
$0,1,\omega,\omega^2\leftrightarrow I,X,Z,Y$, ignoring
phases. The sign of commutation has exponent
$\operatorname{Tr}_{4/2}\sum_i u_i\bar v_i$, as one checks
on a pair of distinct nonzero symbols. Hence the row space
commutes and has binary dimension $2b$. Every nonzero row
combination is nonzero on each unseen arc. Take the simultaneous
sign projectors.

With $n=2m$ use $[C\ C]$ for the binary matrix of size $b$
by $m$. Each column occurs twice. For $n=2m+1$, $b\ge2$,
the following lemma lets us insert **one** column. In
particular for seven sites and $b=2$ one answer is
$$
       \begin{pmatrix}
          1&\omega^2&\omega&1&1&0&1\\
          \omega&\omega^2&1&1&0&1&1
       \end{pmatrix}.
$$

## Inserting one column

**Lemma.** Let a binary $b$ by $N$ matrix have every $b$
consecutive columns independent on a circle, where $N\ge2b$
and $b\ge2$. Replace any block of $b$ consecutive columns by
$b+1$ columns over $\mathbb F_4$ while keeping that property
and preserving the Hermitian product $G\overline G^{\,T}$.
When $b$ is even the original matrix may already have entries
in $\mathbb F_4$.

Call the block $e_1,\ldots,e_b$ and work in this binary
basis. Write $L_i$ for the span of the $i$ preceding outside
columns nearest the block, and $R_i$ for the span of the
$i$ following columns. Both are flags defined over the binary
field. The first $t$ original columns complement $L_{b-t}$,
and the last $t$ complement $R_{b-t}$.

Start with an extra zero column, called the carry, just before
the block. After consuming $j$ directions the current block is
$$
             a_1,\ldots,a_j,\ c,\ e_{j+1},\ldots,e_b ,
$$
where the first $j$ columns span $e_1,\ldots,e_j$ and $c$
belongs to this span. Require for $1\le t\le j$ that the first
$t$ columns complement $L_{b-t}$ and that the columns **after**
position $t$ complement $R_{t-1}$. At $j=b$ these are all
the needed checks, including the two windows internal to the
new block. The outside has at least $b$ columns.

### Two directions

Mix $(c,x,y)=(c,e_{j+1},e_{j+2})$ on the right by a unitary
three by three matrix over $\mathbb F_4$. Fix the first two
outputs and carry the third. This preserves the Hermitian
product. Earlier suffix conditions see all three columns,
and earlier prefixes see none, so they persist.

Use unitary matrices with every entry nonzero. There are nine
possible first lines, represented by $(1,u,v)$ with $uv\ne0$.
Each has norm one, and exactly two such lines orthogonal to it,
represented by $(1,\omega u,\omega^2v)$ and
$(1,\omega^2u,\omega v)$. They are orthogonal to one another.
We can choose their order.

There are four new conditions.

1. Modulo the already fixed prefix and $L_{b-j-1}$, $x$ is
   nonzero and $c$ is zero. Requiring the first output nonzero
   rules out at most three of the nine first lines.
2. The first two outputs span the next two directions modulo the
   fixed prefix. The required two by two minor is nonzero since
   its complementary entry in the inverse is nonzero.
3. Modulo $R_j$ and the directions after $y$, $x,y$ are a basis.
   The map from three coefficients to this quotient has a
   one-dimensional kernel. The last two outputs must span the
   quotient. This fails precisely when the first line is
   orthogonal to the kernel, excluding at most three more choices.
   Indeed any projective line meets our nine points in at most
   three, by solving a nonzero linear equation in $1,u,v$.
4. Modulo $R_{j+1}$ and the directions after $y$, $y$ is nonzero.
   The last output must be nonzero there. Both available last
   lines can fail only if their plane is the kernel of this
   fixed nonzero functional. This excludes at most one first
   line, the orthogonal complement of that plane.

Since $3+3+1<9$ a choice exists. This proves the lemma for
even $b$, starting with zero carry. The order of the partners
was free until the fourth test. The same steps will finish
any odd $b$ after the following start.

### Three initial directions

When $b$ is odd replace $0,e_1,e_2,e_3$ by the columns of
$$
  [e_1\ e_2\ e_3]\operatorname{diag}(1,\omega,s)
  \begin{pmatrix}1&0&1&1\\1&1&1&0\\0&1&1&1\end{pmatrix},
                 \qquad s\in\{\omega,\omega^2\} .
$$
The three displayed rows are orthonormal. Both end triples
span the three directions. The first output is
$e_1+\omega e_2$, so its left test holds by binarity. The
last is $e_1+s e_3$, so its right test holds for the same
reason. The last two outputs span $e_2,e_1+s e_3$ and complement
$R_1$ together with $e_4,\ldots,e_b$, because the projected
first outside column is binary with nonzero first coordinate.

For the remaining left test the intersection of $L_{b-2}$
with the first three directions is a line generated by a
binary vector $(u,v,1)$. The first two outputs span the plane
with equation $x+y/\omega+z/s=0$. At most one choice of $s$
puts $(u,v,1)$ in this plane. This finishes the start and
the proof.

## What equality means for quantum erasures

The same number $2^{2b}$ has a second interpretation. We give
both directions since they concern different uses of the carriers.
Let $0<b\le n/2$. The following equivalence works for any family
of $b$-sets $B$ whose union is all the sites. Test their
complements. Write $d=2^b$.

1. There are $d^2$ orthogonal states with identical reductions
   on every tested set.
2. There is a subspace of dimension $2^n/d^2$ with projection
   $P$ satisfying
   $$
           P E P=\frac{\operatorname{tr} E}{d}P
   $$
   for every operator $E$ on any allowed $B$, tensored with
   identity elsewhere. The trace on the right is local.

Every state in (1) is a normalized projection onto such a
space. In (2) the erased block learns nothing and is maximally
mixed. In particular its location being supplied, it can be
lost with exact recovery of the quantum data on the remaining
sites.

**Proof.** Write $P_x$ for the supports in (1). Average the
Pauli conjugations on one missing $B$. For each message this gives
the same operator
$$
       \Omega_B=\frac{I_B}{d}\otimes\rho_{B^c}
                  =d^{-2}\sum_{E}E\rho_x E^*
                  \ \ge\ d^{-2}\rho_x .
$$
Here the sum uses the $d^2$ Pauli strings on $B$, including
identity. Take the trace against $P_x$ and sum in $x$. The
orthogonal projections cannot receive more than the unit trace
of $\Omega_B$, and the lower bounds already sum to one.
For a positive matrix, zero trace on a subspace implies it
annihilates that subspace. Thus $\Omega_B$ agrees with
$d^{-2}\rho_x$ on each support, and vanishes on their common
orthogonal complement. Consequently $\Omega_B$ is the average
of the states for **every** $B$. Its Pauli expansion is identity
on each such block. The blocks cover all sites, so the average
is maximally mixed. This forces $\rho_x=d^2P_x/2^n$.

Every nonidentity term $E\rho_x E^*$ in the sum has zero
trace on $P_x$. Thus $P_x E P_x=0$ for all nonidentity Pauli
strings on $B$, giving (2) by linearity. Conversely conjugate
$P$ by the $d^2$ Pauli strings on one fixed allowed block. Their
ranges are mutually orthogonal by (2). On each allowed $B$
the corresponding translates of $P$ sum to identity, by
dimension. Twirling $P$ there shows that its reduction to
$B^c$ is proportional to identity. All these reductions stay
so after any product of local unitaries. This proves (1).

For explicit recovery, expand orthonormal code vectors as
$d^{-1/2}\sum_{i=1}^d |i\rangle_B |v_{ix}\rangle_{B^c}$.
Condition (2) on matrix units says all the $v_{ix}$ are
orthonormal. Send them isometrically to $|i\rangle|x\rangle$
and discard the first register. This preserves every superposition.

### Optimality for known missing arcs

If a quantum code corrects every erased arc of length $b$,
it has dimension at most $2^{n-2b}$ even without assuming
maximal mixing of the lost systems. Purify the uniform code
state by a reference $R$. A recoverable erasure of $A$ implies
that $R,A$ are independent. Indeed after a decoding isometry
the pure recovered pair has to factor from the rest. Take two
disjoint such arcs $A,B$, leaving $C$. Then
$$
        S(R)+S(A)=S(BC)\le S(B)+S(C)
$$
and likewise after interchanging $A,B$. This gives
$S(R)\le S(C)\le n-2b$ in bits.

At equality, $S(R)=S(C)$, so the two inequalities force
$S(A)=S(B)$ and $S(BC)=S(B)+S(C)$. With $n>2b$, every
consecutive string of length $n-b$ therefore starts with a
maximally mixed site independent of the rest. Apply the argument
to the partition $A,C,B$ in cyclic order. The same property
holds for shorter strings by tracing out a suffix. Induction
gives maximal mixing on every such string.
Thus all lost arcs are maximally mixed as well. Independence
from $R$ now gives (2) by taking matrix elements. This proves
that the optimum $2^{n-2b}$ for quantum recovery and the
optimum $2^{2b}$ for classical messages with equal local
states are attained together. For $n=2b$ the recovery bound
is one-dimensional and the explicit construction already
attains (1).

In the odd $b=1$ exception the dimension $2^{n-2}$ is therefore
unattainable. We do not use the two-message optimum as the
dimension of a quantum code. See [Rains on distance two](https://arxiv.org/abs/quant-ph/9704043).

## Every local dimension

Let each site have $D\ge2$ levels, all classical or all quantum.
The partial trace rank bound and the equality argument above
change by replacing two by $D$ in the dimensions, and using
the $D^2$ shifts and phases modulo $D$ in the twirl. Where
the upper bound is attained with identical reductions it
also holds for possibilities. For classical sites, apply the
consecutive matrix construction separately at each prime
factor with multiplicities. The same factorization on quantum
sites works for the half-visible construction using shifts
and phases with labels $u,v$. These operators commute for
$u\in L$, $v\in L^\perp$ at every prime. Choose commuting
generators of order the prime, adjusting phases if needed.

For $b\ge2$ the only remaining prime factors are odd primes
$p$, in the case $2b\le n$. Over $\mathbb F_{p^2}$ use the
Hermitian form with conjugation $x\mapsto x^p$. Write each
label in a basis $1,\theta$ over $\mathbb F_p$. The alternating form on the two
coordinates is a nonzero scalar multiple of the coefficient
of the second basis element in $x\bar y$ in this basis. Thus Hermitian orthogonality gives commutation
of the shifts and phases. For even length take $[C\ \lambda C]$
where $\lambda\bar\lambda=-1$. Such elements exist by
surjectivity of the field norm.

For odd length insert a column as above. Now one can consume
**one direction at a time**. The norm map on nonzero elements
has fibers of size $p+1$. Choose a unitary two by two matrix
with no zero entries, by choosing nonzero norms adding to one
for a unit vector and completing it by its orthogonal partner.
Act on the carry and the next direction $x$. The first output
extends the previous prefix because its $x$ coefficient is
nonzero. In the right quotient by $R_j$ and the directions
after $x$, the image of $x$ is nonzero. Multiply the row of the
unitary corresponding to $x$ by a norm-one scalar. At most one
choice makes the second output vanish there. This proves all
the required conditions, at every odd prime.

### A single missing site

For odd $n\ge3$ and $b=1$ an individual prime factor two would
cause trouble. Instead use the whole dimension $D\ge3$. A pure
state on four $D$-level sites, maximally mixed on every pair,
exists in every such dimension. For $D\ne6$ superpose equally
the words $(i,j,L(i,j),L'(i,j))$ from two orthogonal Latin
squares, which exist by [Bose, Shrikhande and Parker](https://doi.org/10.4153/CJM-1960-016-5).
Every pair selects each ordered pair once, as does its complement.
For $D=6$ use [Rather et al.](https://arxiv.org/abs/2104.05122).
Taking one system as reference gives a three-site code of
dimension $D$ with property (2) for every single erasure.
Thus it supplies $D^2$ messages with all two-site reductions
maximally mixed.

For the extension by two compare [Rains, Lemma 5](https://arxiv.org/pdf/quant-ph/9704043#page=4)
on pure distance-two qubit codes. Tensor a state with two maximally mixed
systems and replace one site and the two new ones by the
permutation unitary
$$
                (i,j,k)\longmapsto (i+j,i+k,i+j+k)\pmod D .
$$
The first input equals the first two outputs added together
minus the third. A shift by $a$ and phase of frequency $c$
on the first input becomes the same shift on all three
outputs with frequencies $c,c,-c$. Each nonidentity product
of shifts and phases in the original state's expansion acts
nontrivially on every site, since every proper reduction is
maximally mixed. After the permutation this is still true.
Orthogonality of the states is preserved. Iterate to any odd
length. For even lengths the even construction already works.
Compare [Grassl and Rötteler, Theorem 12](https://arxiv.org/abs/1502.05267).

## Checks and scope

Run `./check.sh circular_states`. The [checker](../checks/circular_states_check.py)
tests all 1024 cases of the two-direction quotient conditions,
64 pairs of binary flags, the binary construction through 32
sites and 241 self-orthogonal matrices in that range. It
checks commutation over the binary Pauli labels as well.
The checker also verifies the odd-prime unitary step for
$p=3,5,7,11$ and the three-system permutation through
dimension 16. These finite checks supplement the argument. The matrix
construction is a written proof. The [upper bound in the odd
case](../papers/LEAN.md) is also formalized.

For a general family, [a linear test](MARGINALS.md)
now decides whether equality forces uniformity for all dimensions.
For the [matroid case](MATROID-ERASURES.md) one can calculate
the optimal rate as well, even when the lost sets all intersect.

The circle imposes a restriction on which sets can be tested.
Arbitrary measurements on the sets are allowed. Unknown
locations of errors, losses in flight and a requirement that
the same qubit be used for two tests are different questions.
The manuscript is `circular-states.tex`.
