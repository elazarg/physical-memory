# Exact nonlocal computation and algebraic numbers

A sender choosing a qubit measurement and a second sender holding the
qubit led to a more general question. What exactly can two laboratories
do if they cannot wait for each other's messages before sending their
own? For this question the systems and operations are quantum. The
causal order stays fixed. A single simultaneous exchange is allowed
for a gate. For a measurement only an external reader needs the answer.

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

Write $R_j$ as the average of $L_j$ projections $D_{jl}$ diagonal
in its chosen basis. This uses a common denominator within a matrix.
On a direct sum of spaces indexed by $(j,l)$ use those chosen bases
as coordinates. Set $a_{jl}=\sqrt{w_j/L_j}$ and
$$
 x=(a_{jl}v)_{jl},\qquad Q=\bigoplus D_{jl},\qquad
 y=(Qx-\lambda x)/(cs).
$$
Let $P_0$ project onto the subspace of vectors $(a_{jl}z)_{jl}$.
Then $P_0Qx=\lambda x$ by (2), so $x,y$ are unit vectors in
opposite subspaces of $P_0$. The vectors $cx+sy=Qx/c$ and
$sx-cy=(I-Q)x/s$ have disjoint coordinate supports.

Apply a common signed permutation from the averaging family on every
copy and also permute the $L_j$ copies cyclically within each $j$.
Use independent uniform choices of the shifts. Write $U$ for the
resulting operation. It preserves $P_0$ and acts by a signed
permutation in the chosen coordinates. Use $Ux,Uy$ as paired
columns of $X,Y$, one column per choice. We have the entry condition
and $X^tY=0$. To see $XY^t=0$, average $xy^t$ under conjugation.
In block $jl,j'l'$ the first average gives the identity times
$$
 \frac{a_{jl}a_{j'l'}}{cs\,|G|}
                  \left(v^t D_{j'l'}v-\lambda\right).
$$
The cyclic average kills this by (2), even if $j=j'$ since the scalar
only depends on the second copy index within its group.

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
$
 R_0=\frac14\begin{pmatrix}1&1&0\\1&1&0\\0&0&0\end{pmatrix},
 \qquad
 R_1=\frac12\begin{pmatrix}1&0&0\\0&1&1\\0&1&1\end{pmatrix}.
$
Take the maximum $\lambda$ over $0\le w\le1$ of the least eigenvalue
of $A(w)=(1-w)R_0+wR_1$. It is positive in the interior by the
trivial intersection of the kernels, and zero at both ends.
The eigenvalues are simple in the interior since the matrix is
tridiagonal with nonzero off-diagonal neighbors. The first
coordinate determines an eigenvector by recurrence. At a maximum
the derivative is $v^t(R_1-R_0)v=0$ for a unit eigenvector $v$.
Thus (2) holds and $0<\lambda<1/2$ by testing the last coordinate.

Put $F=16\det(A(w)-zI)$. Then
$
 \begin{aligned}
 F &= w^2(1-w)+16wz^2-8wz-16z^3+8z^2,\\
 \operatorname{disc}_w F
 &=32z^2(2z-1)(148z^3-130z^2+32z-1).
 \end{aligned}
$
At the maximum $F=F_w=0$, so $\lambda$ is a root of the cubic.
It is irreducible modulo three and has negative discriminant.
Thus the probability has two non-real conjugates.

Index the coordinates by $00,01,10$, adjoining $11$ with
diagonal entries $0$ and $1/2$ respectively. Pair by shifts
$01$ and $11$. Two copies suffice for each effect. One common
cyclic shift of the two copies in both groups suffices in the
averaging argument, since only the second index needs to be uniform.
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

The resource sizes in this argument can grow very rapidly. It
gives an existence criterion, with no efficiency assertion or bound
on communication at fixed error.

[Executable checks](../checks/algebraic_check.py) verify both matrix
identities symbolically for the cubic, the communication pattern
for two anticommuting rotations and the final private encoding.
The circuit calculation is numerical and the other checks are exact.
