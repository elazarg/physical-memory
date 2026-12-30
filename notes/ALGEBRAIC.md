# Exact nonlocal computation and algebraic numbers

A sender choosing a qubit measurement and a second sender holding the
qubit led to a more general question. What exactly can two laboratories
do if they cannot wait for each other's messages before sending their
own? For this question the systems and operations are quantum. The
causal order stays fixed. A single simultaneous exchange is allowed
for a gate. For a measurement only an external reader needs the answer.

For a classical control split between many laboratories, see
[Who can change a quantum measurement?](SWITCHES.md).

Here is an exact criterion, including a converse to the obstruction of
[Folkertsma, Grinko, Muuss and Speelman](https://arxiv.org/abs/2609.40228).
All spaces, lists of outcomes, shared entanglement and messages are
finite. Arbitrarily large finite resources are allowed. No error or
postselection is allowed. A complex number is **algebraic** if it is
a root of a nonzero polynomial with rational coefficients.

**Theorem.**

* A bipartite unitary can be implemented with one simultaneous exchange
  of messages if and only if local changes of input and output bases
  make its entries algebraic. Classical messages suffice even when the
  competing protocols may send quantum messages.
* A bipartite projective measurement can be implemented with local
  measurements and classical decoding of their two records if and only if
  a common local change of input bases makes every projector algebraic.
  This includes arbitrary ranks. The decoder must have the correct
  outcome probabilities on every input. No residual quantum state
  is prescribed.

In both statements the two laboratories share an input-independent
state. They may process their local records before sending, with no
information from the other side. For a gate the decoded quantum
outputs are returned to their respective laboratories. The channel must
be correct even on inputs entangled with an outside reference.
The second statement is about the measurement available to the
reader. There is no restriction on what else its two records reveal.
If only the answer is to be disclosed, see the privacy discussion below.

In particular the controlled phase $\operatorname{diag}(1,1,1,z)$,
$|z|=1$, has a finite exact protocol precisely for algebraic $z$.
The necessary condition is [Theorem 5.1 and the question in
Section 7](https://arxiv.org/pdf/2609.40228). One way to see it
is to take the squared operator Schmidt coefficients. These are
the nonzero eigenvalues, with zeros allowed, of the Gram matrix
of the two rows $(1,1)$ and $(1,z)$, namely $2\pm|1+z|$.
Local changes of bases preserve them, so an algebraic representative
makes $\operatorname{Re}z$ algebraic. This suffices to make $z$
algebraic on the unit circle.

For a measurement example, one laboratory is told which of two
labelled qubit bases to use. The other holds the input qubit. The
overlap probability $\lambda$ of the first vectors must be algebraic,
and every algebraic probability works. Indeed the first laboratory
can append the choice to its record. With a quantum choice register
measure it first in the standard basis. This gives a four-outcome
product basis measurement. Conversely restrict that measurement
to a classical choice. Taking partial traces over the choice
register and then the trace of the product of the two first-outcome
projectors on the qubit gives the invariant $\lambda$. Phases and
a change of qubit coordinates reduce the two bases to the standard
basis and the columns of
$$
   \begin{pmatrix}\sqrt{\lambda}&\sqrt{1-\lambda}\\
          \sqrt{1-\lambda}&-\sqrt{\lambda}\end{pmatrix}.
$$

## The resource for one rotation

For $0<\lambda<1$ put $c=\sqrt\lambda$, $s=\sqrt{1-\lambda}$.
We seek nonzero real rectangular matrices $X,Y$ with
$$
  X^{\mathsf T}Y=XY^{\mathsf T}=0,\qquad
  Y_{ab}\in\{(s/c)X_{ab},-(c/s)X_{ab}\} .                 \tag{1}
$$
For rational $\lambda=p/q$ take the $q$ by $q$ all-ones
matrix $X$. Mark $p$ entries per row and column by cyclic shifts.
Use the first multiplier on marked entries and the second elsewhere.
Every row and column of $Y$ sums to zero.

For example at $\lambda=1/3$ the two arrays are
$$
 X=\begin{pmatrix}1&1&1\\1&1&1\\1&1&1\end{pmatrix},
 \qquad
 Y=2^{-1/2}\begin{pmatrix}
     2&-1&-1\\-1&2&-1\\-1&-1&2
 \end{pmatrix}.
$$
We will prove (1) for every algebraic $\lambda$ in the interval.

Interpret the two arrays as state vectors on the row and column
laboratories. By (1) the two local supports are orthogonal at
**each** laboratory. Prepare the normalized vector proportional
to $X+\mathrm iY$. At the first laboratory apply a Hermitian
Pauli operator $A$ to the data conditional on being in the local
support of $Y$. Do the same with $B$ at the other laboratory.
An identity is allowed. Measure the resource in its two coordinate
bases. For local results $a,b$ the operation on the data is
proportional to
$$
            X_{ab} I+\mathrm iY_{ab} P,\qquad P=A\otimes B.
$$
If $\cos\theta=c,\ \sin\theta=s$, every nonzero branch thus gives
$e^{\mathrm i\theta P}$ or $P e^{\mathrm i\theta P}$ up to a scalar.
For the second case use $(-\mathrm i/s)P(cI+\mathrm i sP)$.
The branch probabilities are independent of the data. The correction
is known from the **pair** of local records. It can wait.

Other quadrants require at most a sign change of $A$ and an irrelevant
global phase. The endpoints are local products. Thus (1) gives a
rotation for every algebraic $e^{\mathrm i\theta}$. For the displayed
three-by-three example, $e^{4\mathrm i\theta}$ has real part $-7/9$.
It is not a root of unity, since twice that real part would then be
a rational algebraic integer.

## Composing before the exchange

The difficulty is that an unknown Pauli correction may reverse the
next rotation. Suppose that, on each branch, the data are correct up to
a product of Pauli operators $E$ on the left. It is a function of
the two histories $u,v$ so far. To apply $e^{\mathrm i\theta P}$
we want to use angle $f(u,v)\theta$ where
$$
              E P E^*= f(u,v)P,\qquad f(u,v)\in\{1,-1\}.
$$
Indeed $e^{\mathrm i f\theta P} E=E e^{\mathrm i\theta P}$.

Extend the sign to all pairs of the finite histories. Write
$f(u,v)=\sum_j r_j a_j(u)b_j(v)$ for rational $r_j$ and local
signs $a_j,b_j$. For instance expand point indicators as half
of one plus a sign. Agree on this expansion in advance. Use fresh
resources for rotations with angles $r_j\theta$, changing the signs
of the two local controls by $a_j(u),b_j(v)$. All these phases are
algebraic, since rational powers of algebraic numbers are algebraic.
Keep $u,v$ fixed inside this step. The rotations and all new errors
commute. Their product is precisely the wanted signed rotation with
at most an extra $P$ up to phase. The resulting Pauli error can
again be calculated from the combined history.

This is a finite induction. Resources for the entire circuit can be
prepared before the inputs. No operation uses a remote history.
For a unitary, exchange all histories simultaneously at the end and
correct. For a measurement, measure the final computational bits still
under the Pauli error. A Pauli just permutes the recorded bits up to
phases. The reader can undo the permutation.

Every algebraic unitary has such a finite circuit up to global phase.
Embed the local input and output spaces in common local qubit
registers. Complete the partial isometry between coordinate subspaces
by a bijection of the unused basis vectors. Scale the determinant to one by an algebraic phase.
A fixed ordered product of rotations in all nonidentity Pauli strings
covers a neighborhood of the identity in the special unitary group.
The derivative at zero is an isomorphism by the Pauli basis.
Thus finite products generate the group by connectedness. For the
resulting finite length the equations for the cosines and sines,
including the circle equations, are polynomial over the real algebraic
numbers. Real closed field transfer gives a solution there. For a
projective measurement, orthonormalize algebraic bases of the ranges
by Gram--Schmidt and use the resulting change of basis. The local
basis changes of the theorem are free. This proves sufficiency
subject to (1).

## From rational effects to the two arrays

Work first on a real Euclidean space with basis indexed by
$G=\mathbb F_2^r$. We will use the standard basis and, for any fixed
nonzero $t\in G$, the basis of normalized sums and differences on
the pairs $\{g,g+t\}$. All products of translations and diagonal
signs $(-1)^{h\cdot g}$ permute every such basis up to signs.
Averaging conjugation by these matrices sends any matrix to its
normalized trace times the identity. Indeed the signs kill the
off-diagonal entries and the translations equalize the diagonal.

Suppose we have a real unit vector $v$, effects $R_j$ (real symmetric
matrices between zero and identity), and positive weights $w_j$
summing to one such that
$$
        v^t R_j v=\lambda\quad\hbox{for all } j,\qquad
        \big(\sum_j w_j R_j\big)v=\lambda v.                         \tag{2}
$$
Each $R_j$ should be diagonal in one of the above bases, with
**rational eigenvalues**. We permit irrational weights.

In the basis for $R_j$, make an array of diagonal projections
$D_{ji}(k)$ with positive row probabilities $p_{ji}$ summing to one
within each $j$, and common positive column probabilities $q_k$,
such that
$$
  \sum_i p_{ji}D_{ji}(k)=R_j\quad(\text{each }k),\qquad
  \sum_k q_k D_{ji}(k)=R_j\quad(\text{each }i).                   \tag{A}
$$
For example, use uniform rows and columns modulo a common denominator
$L$. At an eigenvalue $b/L$ set the corresponding entry to one if
$i+k\bmod L<b$, zero otherwise.

On the direct sum of copies of our space indexed by $(j,i)$ use
these bases as coordinates. Set $a_{ji}=\sqrt{w_j p_{ji}}$ and
$$
 x=(a_{ji}v)_{ji},\qquad Q_k=\bigoplus_{j,i} D_{ji}(k),\qquad
 y_k=(Q_k x-\lambda x)/(cs).
$$
Let $P_0$ project onto the subspace of vectors $(a_{ji}z)_{ji}$.
Then $P_0 Q_k x=\lambda x$ for every $k$ by (2) and the first
part of (A), so $x,y_k$ are unit vectors in opposite subspaces
of $P_0$. The vectors $cx+sy_k=Q_k x/c$ and
$sx-cy_k=(I-Q_k)x/s$ have disjoint coordinate supports.

For each $k$ and each signed permutation in the averaging family
apply the same permutation on every copy. Call the resulting
operator $U$. It commutes with $P_0$ and permutes the coordinates
up to sign. Use $\sqrt{q_k}\,Ux,\sqrt{q_k}\,Uy_k$ as paired
columns of $X,Y$. We have the entry condition and $X^t Y=0$.
For $XY^t$ average $x y_k^t$ over conjugation by $U$.
In block $ji,j'i'$ this gives the identity between copies times
$$
 \frac{a_{ji}a_{j'i'}}{cs\,|G|}
                  \left(v^t D_{j'i'}(k)v-\lambda\right).
$$
Averaging in $k$ kills the scalar by the second part of (A) and
the individual expectations in (2). To find the correction from
the labels, pull the measured coordinate back through the signed
permutation. Only its diagonal entry in $D_{ji}(k)$ matters.

## Getting every algebraic probability

The point of the next argument is to solve **exact** equations by
choosing some of their coefficients in a suitable open set. Some
conjugates of $\lambda$ may be non-real or well outside the interval.

Choose a number field $K\subset\mathbb R$ containing $\lambda$ such
that **every real embedding fixes $\lambda$**. In $\mathbb Q(\lambda)$
choose $b$ positive at the given embedding and negative at every
other real embedding, by polynomial interpolation and rational
approximation of the coefficients. Adjoin $\sqrt b$. If there are
no other real embeddings we can simply take $b=1$.

Use all embeddings $\sigma:K\to\mathbb C$, with the inclusion first.
Write $\lambda_\sigma=\sigma(\lambda)$. We choose a vector
$x\in K^m$ so that the vectors $x_\sigma$ of conjugate coordinates
approximate the following targets $u_\sigma$ simultaneously.

* On disjoint coordinates use a separate unit vector for each real
  embedding, and three fresh coordinates for each pair of complex
  embeddings. On a triple use $(1,\omega,\omega^2)$ and its conjugate,
  for a primitive cube root of unity $\omega$. Other entries are zero.
* Repeat the entire pattern three times on disjoint coordinates.
  This fixes $m$. Each real target now has three ones.

These simultaneous approximations are possible because the matrix of
embeddings of a rational basis of $K$ is invertible. Its real form
uses real and imaginary parts once per complex pair. Approximate
coefficients in this real basis by rationals, independently in each
coordinate. The targets have two useful properties. For non-real
$\sigma$, $u_\sigma^t u_\sigma=0$ with **bilinear transpose**.
Also the rows of entrywise squares of the $u_\sigma$ are linearly
independent even after deleting any two columns. The two rows
on each triple are independent and at least one copy is intact.

For real symmetric $R$ consider the affine equations
$$
             x_\sigma^t R x_\sigma
               =\lambda_\sigma x_\sigma^t x_\sigma
                         \qquad\text{for all }\sigma.               \tag{3}
$$
Call the solution space $\mathcal L$. These are **rational affine
conditions**. Expand the formal expression $x^t(R-\lambda I)x$
in a rational basis of $K$. The coefficient forms on the entries
of $R$ are rational. Multiplication by the embeddings matrix gives
(3), so the forms vanish exactly on $\mathcal L$.

At the targets $\lambda I$ solves (3) by the two types of embeddings.
For nearby $x_\sigma$ all residuals at $\lambda I$ therefore tend to
zero. Split the complex equations into real and imaginary parts once
per pair. On diagonal variables the equations keep full row rank
after deleting any two coordinates. Near the targets we can solve
for a correction by an invertible minor with uniformly bounded
inverse. There are only finitely many deletions to consider.

**An eigenvector.** There exists $A\in\mathcal L$ tending to
$\lambda I$ with $Ax=\lambda x$. Take
$A=\lambda I+\Pi D\Pi$, where $\Pi$ projects onto the real
orthogonal complement of $x$ and $D$ is diagonal. The first
equation is automatic. For the others, at the targets the projection
leaves all the other vectors unchanged by disjointness of supports.
The remaining equations on $D$ have full row rank there. Solve by
a fixed minor near the targets, giving $D$ tending to zero.

**One pair of coordinates.** For each $a<b$ and each sign choose
a rational matrix in $\mathcal L$ whose only nonzero off-diagonal
entries are the equal entries $\pm\eta$ in positions $ab,ba$.
Its two diagonal entries at $a,b$ must equal the same rational
number $q$. Begin with $qI$ and the chosen off-diagonal pair.
Correct the other diagonal positions by the preceding minor argument.
The size of the correction is bounded by a constant times
$$
         \eta+|q-\lambda|+\max_\sigma \|x_\sigma-u_\sigma\|.
$$
Use the rational coefficient forms for the same linear system to
see that the solution on the selected columns is rational. Thus one
can first fix a small rational $\eta>0$ and $q$ close to $\lambda$
and then approximate the targets sufficiently well. All these
matrices have rational eigenvalues strictly between zero and one.
The two on the selected pair are $q\pm\eta$.

For each nonzero $A_{ab}$ with $a<b$ take the matrix of the same
sign with weight $|A_{ab}|/\eta$. Their total weight tends to zero
as the targets are approached with $\eta$ fixed. Subtract the
weighted matrices from $A$ and divide by the remaining weight. This
gives a diagonal member of $\mathcal L$ near $\lambda I$. It belongs
to the bounded rational polytope of diagonal effects in
$\mathcal L$, so is a convex combination of rational vertices.
This expresses $A$ as a convex combination of the required two
types. For $v=x/\|x\|$, the first identity of (2) follows from
the first equation of (3). The second follows from $Ax=\lambda x$.

Finally assign the $m$ indices to the coordinate unit vectors in
$\mathbb F_2^m$ and extend $v$ by zeros. For a matrix with one
off-diagonal pair, use the shift equal to the sum of those two
binary indices. It pairs no other two used indices. Give each
unused index paired with a used one its partner's diagonal value,
and fill remaining unused indices with $1/2$. Then in the paired
basis this extended matrix is diagonal with rational eigenvalues.
Extend diagonal matrices diagonally. Nothing couples used and
unused coordinates, so (2) survives. This proves (1).

If the weights in (2) also had to be rational, the weighted sum
would be a rational symmetric effect. Every conjugate of its
eigenvalue $\lambda$ would have to lie in $[0,1]$. Allowing
irrational weights avoids that restriction.

## A cubic example

On three coordinates let
$$
 R_0=\frac14\begin{pmatrix}1&1&0\\1&1&0\\0&0&0\end{pmatrix},
 \qquad
 R_1=\frac12\begin{pmatrix}1&0&0\\0&1&1\\0&1&1\end{pmatrix}.
$$
Take the maximum $\lambda$ over $0\le w\le1$ of the least eigenvalue
of $A(w)=(1-w)R_0+wR_1$. It is positive in the interior by the
trivial intersection of the kernels, and zero at both ends.
The eigenvalues are simple in the interior since the matrix is
tridiagonal with nonzero off-diagonal neighbors. The first
coordinate determines an eigenvector by recurrence. At a maximum
the derivative is $v^t(R_1-R_0)v=0$ for a unit eigenvector $v$.
Thus (2) holds and $0<\lambda<1/2$ by testing the last coordinate.

Put $F=16\det(A(w)-zI)$. Then
$$
 \begin{aligned}
 F &= w^2(1-w)+16wz^2-8wz-16z^3+8z^2,\\
 \operatorname{disc}_w F
 &=32z^2(2z-1)(148z^3-130z^2+32z-1).
 \end{aligned}
$$
At the maximum $F=F_w=0$, so $\lambda$ is a root of the cubic.
It is irreducible modulo three and has negative discriminant.
Thus the probability has two non-real conjugates.

Index the coordinates by $00,01,10$, adjoining $11$ with
diagonal entries $0$ and $1/2$ respectively. Pair by shifts
$01$ and $11$. Two copies suffice for each effect. Use the same
two columns for both groups in (A), taking the sum of the two
indices modulo two.
This gives arrays of size $16$ by $32$.

## Why the entries have to be algebraic

We give the argument to specify the scope. This is the local rigidity
method of [Folkertsma et al.](https://arxiv.org/pdf/2609.40228),
including the passage to finitely many orbits at fixed dimensions.
We spell out a version for any local dimensions and for localization
of projective measurements of arbitrary ranks.

For a fixed finite choice of registers, purify the resource and all
local operations. A classical message can be copied coherently with
one copy retained. Write $S$ for appending the shared state and
$F=H W G$ for the full isometry, with $G,H$ products of local
isometries before and after the exchange $W$. Include the final
environment among the outputs. Exactness for a target unitary $U$
gives
$$
                            F S = T U,
$$
where $T$ appends a fixed unit environment vector. Indeed a pure
output on each basis vector must factor, and superpositions force
the same environment on every vector. The input and output total
dimensions agree, so $T^*F=US^*$ by taking the adjoint after
multiplying by $F^*$ and $U^*$. The two local dimensions may
change.

Along a differentiable family of solutions, differentiate $FS=TU$
and multiply by $T^*$. The result is
$$
 \dot U = (T^* \dot H H^* T-T^*\dot T) U
                 + U (S^*G^* \dot G S+S^*\dot S).
$$
For example $\dot H W G S=\dot H H^* T U$, and
$T^* H W \dot G S=U S^*G^*\dot G S$. The second parenthesis
is skew-Hermitian. The first must be as well since $U$ is unitary.
For the first, $\dot H H^*$ by itself need not be a sum of
local operators for isometries. Use its **compression**. The range
of $T$ lies in the range of $H$. On that range each extra factor
$H_iH_i^*$ in the product rule acts as identity. Thus after
compression both parentheses are sums of local terms. Appending
a fixed vector and compressing a single local term gives a single
local term. The state derivatives only give scalars. Taking
skew-Hermitian parts term by term, this differential equation
integrates to local changes of bases on both sides.

For a localized measurement let $K_j$ group the joint outcomes
after local projective dilations according to decoder output $j$.
One may absorb all measurement basis changes into local unitaries
before fixed readouts. Exactness for projectors $P_j$ implies
$S^*K_j S=P_j$, hence $K_j S=S P_j$ by the squared norm of the
difference. Along a differentiable family $\dot K_j=[D,K_j]$
with the same local skew-Hermitian generator $D$ for all $j$.
Thus $\dot P_j=[S^* D S,P_j]$. The $S$ derivatives cancel since
$S^*\dot S$ is scalar. This gives a common local change of bases.

The variables, including the targets and the two appended vectors
when applicable, satisfy polynomial equations over the rationals
in real and imaginary parts. Each semialgebraic component contains
a real algebraic point by real closed field transfer, and points in
it are joined by piecewise smooth semialgebraic paths. Apply the
differential argument on compact subintervals of the smooth pieces
and use compactness of the local unitary groups at endpoints.
Hence every implementable target has an algebraic representative.

## How many qubits and bits?

Say an algebraic number has parameters $d,h$ when its degree is at
most $d$ and the coefficients of its primitive integer minimal
polynomial have absolute value below $2^h$. Bound each entry of a
matrix in this way. Shared size means the ceiling of the logarithm
base two of the Schmidt rank of a pure resource. The local dimension
can be reduced to that rank by local isometries.

**Theorem.** For a two-qubit gate with a representative of parameters
$d,h\ge 2$ under the local basis changes above, $O(\log(d+h))$ shared
qubits per side and $O(\log(d+h))$ bits each suffice. Even just for
controlled phases in this class the worst-case minimum shared size
with one classical exchange is $\Theta(\log(d+h))$, allowing arbitrary
finite message lengths. With quantum messages the same worst-case
order holds for shared size plus the larger message length in qubits.

This measures dimension and communication. It leaves out precision
of amplitudes, state preparation, local gates and classical processing.
The lower bound concerns rank. It places no such requirement on
entropy.

### Balanced binary matrices

For $r=a/b\in[1/16,15/16]$ we can find rational probability vectors
$p,q$ and a binary matrix $M$ such that
$$
               Mq=r\mathbf1,\qquad p^t M=r\mathbf1^t
$$
with both dimensions $O(1+\log b)$. The following rounding proof
is due to Claude Opus 5.6.

Let $k=\lfloor\log_2 b\rfloor$ and $v=(1,2,\ldots,2^{k-1},b-2^k+1)$
in positions $0,\ldots,k$. Its coordinates sum to $b$.
Write the last coordinate as $\sum_{i<k}\beta_i 2^i$ using digits
zero or one, allowing two in the highest place. The rows
$$
         A_i=2e_i-e_{i+1}\ (0\le i<k-1),\qquad
         A_{k-1}=e_k-\sum_{i<k}\beta_i e_i
$$
span $v^\perp$ and the sum of absolute entries per column is at most
four. With $H=64$ write
$$
              Hr\mathbf1^t=aH e_0+\sum_i z_i A_i .
$$
This is possible with rational $z_i$ by taking the product with $v$.
Round each $z_i$ to its floor or ceiling, rounding up when a common
uniform point of $[0,1)$ is below its fractional part. This gives
at most $k+1$ rows of integers with rational probabilities. Their
average is $Hr\mathbf1^t$, each has average $Hr$ under $v/b$, and
each entry is within four of $Hr$, hence in $[0,H]$. Replace entry
$n$ by a cyclic binary block of order $H$ with $n$ ones per row
and column. Split all masses uniformly among the copies. This
divides both averages by $H$.

For rational $\lambda$ in that interval just use
$X_{ij}=\sqrt{p_i q_j}$ and $csY_{ij}=(M_{ij}-\lambda)X_{ij}$.
Conversely a rank-one $X$ in (1) implies $\lambda$ rational.
Delete zero rows and columns. The normalized squared factors give
$p,q$ as above. The rational system $Mq=t\mathbf1$,
$\mathbf1^t q=1$ fixes $t$ uniquely by multiplication by $p^t$.

For (A), take one binary matrix for each eigenvalue in each basis.
Within each $j$ couple the row laws by subdividing one unit interval
at the cumulative sums of each distribution. Each subinterval
selects one row per matrix and its length gives its probability.
Do the same for the columns across **all** matrices and all $j$.
Set each diagonal position of $D_{ji}(k)$ to the corresponding
binary entry. Either average in (A) uses only the individual
marginals, and each refinement has size at most the sum of the
individual sizes.

### Upper bound

Subtracting $\pi/4$ if necessary puts the squared cosine of a
rotation in $[1/8,7/8]$, since at least one of $|\cos 2\theta|$
and $|\sin 2\theta|$ is at most $1/\sqrt 2$. The extra rotation
costs a constant with $\lambda=1/2$ and commutes with the other
rotation and both corrections. The new parameter, if changed,
is $1/2\pm\sqrt{\lambda(1-\lambda)}$.

A fixed number of field operations and roots of fixed-degree monic
polynomials over the inputs keep $d,h$ polynomial in their original
values. Take products over all choices of conjugates of coefficients.
These polynomials are rational, with polynomial degrees. Leading
coefficients of the original integer polynomials clear denominators
of the algebraic numbers, making them algebraic integers. Their
conjugates have size at most $1+2^h$. Thus a polynomial number of
such factors clears the rational polynomial with polynomial bit
length, and primitive factors keep polynomial bit length by the
root bound and Gauss's lemma.

Here are details for the arithmetic construction of (2).

* $n=[K:\mathbb Q]\le 2d$ and $m=O(d)$. Conjugate magnitudes and
  inverse root separations are at most $2^{\mathrm{poly}(d,h)}$
  by the root bound and nonzero integer discriminant. In the
  extension step take a dyadic $\delta<1$ smaller than a quarter
  of every separation, of polynomial bit length, and a dyadic
  $u$ within $\delta/4$ of $\lambda$. Use
  $b=\delta^2-(\lambda-u)^2$. This has the required signs and the
  same bounds on conjugate magnitudes and their reciprocals.
  The embeddings matrix in the power basis, doubled by its
  multiples by $\sqrt b$ if needed, and its inverse have the same
  bound by the Vandermonde formula and sums and differences at the
  two square roots.
* The minors at the targets can be block diagonal using one intact
  copy, with inverse norms bounded by an absolute constant. Near
  the targets, the rows of squares and their compressed versions
  are Lipschitz with constants polynomial in $d$ by
  $\Pi=I-xx^t/(x^t x)$ and $\|u_{\rm id}\|=\sqrt3$.
  Residuals introduce at most an extra factor
  $1+\max|\lambda_\sigma|$. Choose $\eta$ and the accuracy of $q$
  as sufficiently small inverse polynomials in
  $d+1+\max|\lambda_\sigma|$. A further inverse polynomial in
  this and $\eta^{-1}$ for the embedding errors makes the total
  pair weight small and puts both the pair effects and residual
  diagonal matrix within $1/32$ of $\lambda I$. All dyadic
  approximations in the chosen rational basis therefore take
  polynomial bit length.
* Reduce the products in the rational forms of (3) by the relation
  for $\sqrt b$ and the minimal polynomial of $\lambda$. Degrees
  before reduction are $O(d)$, and the common denominators divide
  a power of two times a power of the leading coefficient, both
  exponents polynomial. Thus these forms and the rational minor
  solutions have polynomial bit length by determinant expansion.
  Use the smaller box $[1/16,15/16]^m$ for the diagonal polytope.
  Its vertices have polynomial bit length for the same reason.
  At most $m+1$ vertices suffice in the convex combination.
* For the paired bases a group $G$ of size $O(m^3)$ suffices.
  Choose the $m$ indices greedily, avoiding previous indices and
  sums of three previous indices. All unordered pair sums stay
  distinct. Extend effects using $1/2$ for free diagonal positions.
  Now there are polynomially many rational eigenvalues, of
  polynomial bit length and bounded away from the endpoints.
  The binary matrices and common refinements therefore give
  polynomially many rows and columns in (1), even after allowing
  $|G|$ rows per $(j,i)$ and $|G|^2$ columns per $k$.

This proves the logarithmic bound for one rotation. By the
[two-qubit canonical decomposition](https://arxiv.org/pdf/quant-ph/0011050)
any two-qubit unitary has the form
$$
  U=(A\otimes B)\Delta(C\otimes D),\qquad
  \Delta=\xi\prod_{P\in\{XX,YY,ZZ\}}\exp(\mathrm i\theta_P P)
$$
with local special unitaries and a phase $\xi$. Here $XX$ means
$X\otimes X$ in Pauli notation. All three corrections commute with
all three rotations and can be removed before the final local gates.
For $J=YY$, the eigenvalues $\mu_j$ of $JU^t JU$ are those of
$\Delta^2$ since $Y L^t Y=L^{-1}$ on $\mathrm{SU}(2)$. On the
Bell basis the three rows of Pauli signs $s_{Pj}$ are orthogonal
with zero sums. Hence $\prod_j\mu_j^{s_{Pj}}=\exp(8\mathrm i\theta_P)$
for the corresponding ordering. Each $\cos^2\theta_P$ has polynomial
parameters by the preceding size observation.

### Counting phases

At shared rank at most $D$, with any finite classical messages,
there are at most $2^{136 D^4}$ implementable controlled phases.

First, a unitary channel is extreme by its rank-one Choi matrix.
One can pass to a pure component of a mixed resource of bounded
Schmidt number. Use Schmidt coordinates, padded to $D$, and keep
the environments of the local instruments. Each sent letter $a$
gives a linear map $L_a$ on a $2D$-dimensional input. By polar
decomposition take it Hermitian on that space, absorbing the
isometry in the decoder. If there are more than $4D^2$ nonzero
letters, there is a real dependence $\sum t_a L_a^* L_a=0$ with
both signs. Replace $L_a$ by $\sqrt{1+s t_a}\,L_a$ and vary $s$
in the permitted interval, keeping both decoders fixed. The channel
is affine in $s$ since the letters are classical. Both endpoints
therefore implement the same gate, and each removes a letter.
Reduce both sides this way.

One can dispense with decoding variables. For each letter pair put
$J=(L_a\otimes L'_b)S C_z^*$, mapping the ideal output to the
two memories. The pair is known after the exchange. Decoding
is possible exactly when
$$
 \operatorname{tr}_A(J |ij\rangle\langle i'j'| J^*)=
                   \delta_{ii'}\sigma_{jj'},\qquad
 \operatorname{tr}_B(J |ij\rangle\langle i'j'| J^*)=
                   \delta_{jj'}\tau_{ii'}.
$$
The right sides use the left sides at $i=i'=0$ or $j=j'=0$.
Indeed, every corrected branch is a scalar multiple of the identity
channel after this precomposition. Local decoding isometries
therefore leave the two output qubits tensored with a common
subnormalized vector. Taking partial traces gives the equations.
Conversely write $J|ij\rangle=\sum_t u_{ijt}\otimes|t\rangle$.
The first identity gives a Gram matrix for $u_{ijt}$ which factors
as identity on $i$ times a fixed Gram matrix on $(j,t)$. There is
thus a local isometry taking them to $|i\rangle\otimes g_{jt}$.
The second equation gives Bob's isometry. Apply both and the
remainder is independent of both $i$ and $j$, as required.

There are $N=32D^4+D+2$ real variables for the Hermitian maps,
Schmidt coefficients and $z$. Completeness, normalization and
the displayed equations have degree at most eight. By
[Milnor's component bound, Theorem 2](https://www.math.uchicago.edu/~shmuel/QuantCourse%20/Milnor%2C%20betti%20numbers%20of%20real%20varieties.pdf)
there are at most $8\cdot15^{N-1}\le2^{136 D^4}$ connected
components. Each has constant $z$ by algebraicity and continuity.
The same argument at arbitrary fixed input and output dimensions
gives at most $2^{O(D^4)}$ local orbits. The orbit space is
metrizable by minimum distance under the compact local groups,
and the set of reachable orbits is countable.

For $d\ge4$ let $2n$ be the largest power of two at most $d$.
The distinct polynomials
$$
 f(T)=T^{2n}+1+
    2\sum_{j=1}^{n-1} a_j(T^j+T^{2n-j}),\qquad 0\le a_j<2^{h-1}
$$
with integral $a_j$ are irreducible since $f(T+1)$ is Eisenstein at
two. Each has a unit root since $e^{-\mathrm i nt} f(e^{\mathrm i t})$
is real, nonzero as a function and has mean zero. This gives at
least $2^{dh/16}$ different phases. For $d=2,3$ use $aT^2+T+a$
with $1\le a<2^h$. Thus covering all phases needs
$D\ge(dh/2176)^{1/4}$ and $D\ge2$ since a nontrivial controlled
phase entangles a product input. Quantum messages of dimension
at most $M$ can both be teleported in the same exchange, replacing
$D$ by $DM^2$. This proves the asserted orders.

Claude Opus 5.6 also suggested the elimination of the decoders.
The results await independent review.

For the difference between finite rank and finite entropy,
see [the cost of precision](PRECISION.md). Even allowing countably
many classical letters leaves the finite-rank obstruction intact.
At infinite rank every two-qubit gate works exactly with bounded
entropy and expected message length.

For a sharp restriction on the alphabet in just one laboratory,
see [four labels for a qubit](FOUR-LABELS.md). The selector of a
measurement can use three labels at exactly one noncommuting
overlap. Even four fail at every acute angle between the ordered
Bloch vectors.

## Privacy at the reader

With free hidden common randomness the measurement statement also
allows exact privacy. For local records $a,b$ and desired decoder
$f(a,b)$, embed the answers in a finite cyclic group. Choose a
uniform permutation $\pi$ of the second alphabet and independent
uniform pads $r_j$ in that group. The first laboratory sends the
whole table $f(a,\pi^{-1}(j))+r_j$. The second sends
$j=\pi(b)$ and $r_j$. Subtraction gives the answer. The table
is uniform and independent of the uniform index. The remaining
pad is determined by the table, index and answer. Thus the record
law depends on the data only through the answer, and either single
record has a fixed law. This is a private simultaneous message
encoding. A finite shared state can supply the coins. For a
quantum input the same identities apply to probabilities with any
reference test by linearity.

The privacy transformation and the simulation of long circuits
can be expensive. The two-qubit resource bound above is for a
gate, before any additional disclosure restrictions.

[Executable checks](../checks/algebraic_check.py) verify both matrix
identities symbolically for the cubic, rounding and common
refinements, the counting family, the communication pattern
for two anticommuting rotations and the final private encoding.
The circuit calculation is numerical and the other checks are exact.
