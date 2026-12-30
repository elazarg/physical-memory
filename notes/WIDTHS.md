# How many columns does a rank rule need?

A binary example starts with five independent bits $x_1,\ldots,x_5$.
There are $31$ nonzero parity queries. Ask for two distinct parities
at a time. Their span is a plane and any two of its three nonzero
queries determine the third. There are $155$ planes.

We want a linear system of records with the following property.
Each query has one unit of information. Every pair of queries
has two units, except that the pairs in four specified planes
must have just one. Use $e_i$ for the query asking for bit $i$.

| Plane | First generator | Second generator | Required units |
|---|---|---|---:|
| 1 | $e_1$ | $e_2$ | 1 |
| 2 | $e_3$ | $e_4$ | 1 |
| 3 | $e_1+e_3$ | $e_5$ | 1 |
| 4 | $e_2+e_4$ | $e_1+e_2+e_5$ | 1 |
| 5 | $e_1+e_2+e_3+e_4$ | $e_4-e_5$ | 2 |

Here the queries label the records. The bits themselves need
not range freely. Choose a linear space of $5$ by $m$ binary
matrices of dimension $2m$. The record for $x$ at matrix $H$
is the $m$-bit row $x^\top H$. Count the log of the number of
possible record tuples, in units of $m$ bits. Equivalently take
a uniform matrix from the space and use Shannon entropy.
There is no choice of schedule, site or signal delay in this
question. It emerged from asking whether [one measurement](LINKING.md)
could work across different copies and different cuts.

**Six columns work and are necessary.** Treating the rows as
single symbols and using a space linear over $\mathbb F_{2^m}$
fails for *every* $m$. This distinction persists over every
finite base field, with the same five planes, where the
six-column minimum is asserted only for the binary field.

## Four planes force a fifth over scalars

Let $F=\mathbb F_q$. A scalar solution would send each query
linearly to a column of height two over some extension field.
The information in a pair is the rank of its two columns.
For each plane let $p_i$ be the wedge of the generators in
the order shown. Then
$$
                    p_5=-p_1+p_2-p_3-p_4.
$$
A determinant is a linear functional on the exterior square.
Its vanishing on the first four forces its vanishing on
the fifth. This argument works over any field.

## How matrices remove the dependence

Use a block matrix $G$ with five blocks of $m$ columns.
Reshape its row space into the matrices $H$. Now a query $x$
gives a linear combination $G(x)$ of the blocks. The rank of
a list of queries is the dimension of the sum of their images,
divided by $m$.

With square matrices $A,B$, put
$$
 G=\begin{pmatrix}
 I&A&0&0&C\\0&0&I&B&C
 \end{pmatrix},\qquad
 C=B(A-B)^{-1}(I+A).
$$
The first three pairs give rank one. In the fourth the second
block is the first times $(A-B)^{-1}(I+A)$. In the fifth, when
$I+A$ and $A-B$ are invertible, elimination leaves the test
$$
                      AB-BA\text{ invertible}.
$$
For instance, multiplying the Schur complement by
$(I+A)(A-B)^{-1}$ on the left gives
$(A-B)^{-1}(BA-AB)(A-B)^{-1}$.

Over $\mathbb F_8$, with $u^3=u+1$, write $a+bu+cu^2$
as the integer $a+2b+4c$. Take
$$
 A=\begin{pmatrix}0&1\\6&1\end{pmatrix},\quad
 B=\begin{pmatrix}5&1\\3&4\end{pmatrix},\quad
 C=\begin{pmatrix}4&3\\4&5\end{pmatrix}.
$$
The two columns over $\mathbb F_8$ give six binary columns.
The [check](../checks/widths_check.py) computes the ranks
at all $374$ subspaces of $\mathbb F_2^5$.

For general $q$, use variable $t$ by $t$ matrices, $t\ge2$.
The fifth plane passes generically by the commutator test.
For any plane outside the list, specialize to $A=aI,B=bI$
for indeterminates $a,b$. The minors of the scalar matrix
span a space of dimension six over $F$. A basis is
$1,a,b,ab,c,bc$ where $c=b(1+a)/(a-b)$. Thus their kernel
on the ten-dimensional exterior square is the span of
$p_1,\ldots,p_4$. Only the five planes in the table give
decomposable points in this span. Indeed for coordinates
$x,y,z,w$ in this basis of four wedges the Plücker relations
require
$$
       (x-w)y=(x-w)z=w(x-z)=z(w+y)=w(z+y)=0.
$$
Hence every required full determinant is a nonzero rational
function. Clearing denominators by a block Schur complement
keeps the degree at most two per variable for each test.
If there are $N$ planes, $q^d>2N+1$ suffices to specialize
all at once, giving width $td$. In particular all even
widths from $18$ on work. Adding the width $27$ gives every
odd width from $45$ on as well.

## Why smaller widths fail

A $q$-matroid assigns every subspace a rank, increasing and
submodular, between zero and its dimension. A matrix
representation of width $m$ realizes all those ranks by
the rule above. It has scalar width $m$ if one may use a
linear space over $\mathbb F_{q^m}$. The difference at a
fixed width is called *pure multilinearity* by
[Alfarano and Degen](https://arxiv.org/abs/2605.15780).

**Dimension five is minimal over every finite field.** The
proof for dimensions at most four reduces by duality and
removing loops to rank two in dimension four. If a whole
three-space has rank one, inject it into one scalar coordinate
and put the remaining generator in another. Otherwise the
exceptional planes meet pairwise only at zero. If there
are at least three, take two to be the coordinate planes
and the third to be the diagonal. The blocks have the form
$(I,A)$ in each coordinate, with the same $A$ by the diagonal
condition. Any extra rank-one graph is governed by a quadratic
relation on $A$. Either the only graphs are nonzero scalar
multiples of the identity, or $A$ satisfies an irreducible
quadratic. Either pattern has a scalar realization at the
same width. For zero, one or two exceptions the widths are
exactly $m\ge4$, all scalar. See the [paper](../papers/FOLLOWUPS.md)
for the constructions.

A useful counting test applies when all ranks are the
minimum of $k$ and the subspace dimension except for $h$
specified $k$-spaces of rank $k-1$. At width $n-1$ in
dimension $n$ it forces
$$
                     h={n-2\brack k-1}_q,
$$
the number of $(k-1)$-spaces in $F^{n-2}$. Count nonzero
words with trivial left kernel by Möbius inversion. There
can be none, and writing $T=q^{n-1}$ and
$\mu_j=(-1)^j q^{j(j-1)/2}$ gives
$$
        0=\sum_{j<k}\mu_j{n\brack j}_q(T^{k-j}-1)
                         +h\mu_k(T-1).
$$
The two Gaussian Pascal recurrences give the formula for
$h$. This recovers the interior-rank case for one exception
of [Nistal's classification below width $n$](https://conjectures.nist.al/results/alfarano-degen-subcritical/).

The first four coordinates of our example require at least
four columns and width four for all five would require
$q^2+q+1$ exceptions. For binary width five normalize the
first two exceptional planes to the two coordinate blocks.
The third and fourth force the form of $G$ above. Then $B$
must differ by an invertible matrix from zero, identity and
each of
$$
               A,\ A+I,\ A^{-1},\ A^{-1}+I,\
                    (A+I)^{-1},\ (A+I)^{-1}+I .
$$
These are all ordered binary bases of the first pair after
normalizing the first entry. No eigenvalue of $A$ lies in
$\mathbb F_2$. A cubic factor is impossible because on its
three-dimensional summand the eight operators give all
multiplications by $\mathbb F_8$. Its image under $B$ would
have to miss it except at zero, impossible in dimension five.
For irreducible $A$ it suffices to take the companion of
$X^5+X^2+1$. Inversion, adding identity and Frobenius carry
a root through all thirty elements outside the base field.
The first two operations preserve the test, including
invertibility of the commutator, and Frobenius gives conjugacy.

**Finite step.** Build $B$ one column at a time, retaining
injectivity of all eight differences on the span so far.
The counts are $1,24,420,3950,10608,1140$. In every final
case $AB-BA$ is singular. The check also repeats the search
for the other five irreducible and both reducible companion
forms independently.

## Combining arbitrary rank rules

Let $r_i$ be $q$-matroid ranks and let $f_i:E\to E_i$ be
linear. Their union after pulling back to $E$ has rank
$$
 R(W)=\min_{U\le W}\left(\dim W-\dim U+\sum_i r_i(f_i U)\right).
$$
Projections onto summands give the
[direct sum](https://doi.org/10.1007/s10801-023-01283-x).

**Theorem.** If the factors have a common width $t$, then
every sufficiently large multiple of $t$ works for $R$.
Thus a direct sum has a matrix representation exactly when
all the summands do. Its widths agree, up to finitely many
exceptions, with the intersection of their width sets.

Here is the main step. Write a width-$t$ representation
as a map $G_i:E_i\otimes F^t\to V_i$. Form a list of maps
$B_j:E\to\bigoplus_i V_i$ by taking
$u\mapsto G_i(f_i(u)\otimes a)$ in summand $i$ for each
basis vector $a$ and each $i$. Then
$$
                    \dim\sum_j B_j(U)=t\sum_i r_i(f_i U).
$$
Take the maps $M_{j\ell}=B_j\otimes e_\ell^*$ on
$E\otimes F^t$, one per coordinate functional $e_\ell^*$.
For $S\le W\otimes F^t$ let $D\le W$ be the span of all
its coordinate projections. Enlarging $S$ to $D\otimes F^t$
does not change the sum of its images under the $M_{j\ell}$.
Consequently
$$
 \min_{S\le W\otimes F^t}
 \left(t\dim W-\dim S+\dim\sum_{j,\ell}M_{j\ell}(S)\right)
                   =t R(W).
$$
The left side is [noncommutative rank](https://www.mat.univie.ac.at/~slc/wpapers/s52reut.html).
Replace the variables in the linear matrix with coefficients
$M_{j\ell}$ by generic $d$ by $d$ matrices. The ordinary rank
is now $dt R(W)$ as soon as $d\ge\dim E$, by
[Iwamasa, Theorem 1.1](https://arxiv.org/abs/2611.31963).
A product of nonzero minors gives one specialization over
$\mathbb F_{q^e}$ for all $W$ at once for all sufficiently
large $e$. Each variable has degree at most $\dim E$ per
minor. Restrict scalars to get width $tde$.

Widths add by concatenating independent codes. Products $de$
with both factors sufficiently large have gcd one, giving the
claim by the elementary theory of additive sets of positive
integers. For a direct sum, restriction recovers the summands.
The manuscript includes a second proof by counting kernel
lines over finite fields.

## A lower bound for uniform summands

[Borello, Polverino and Zullo, Question 2.34](https://arxiv.org/abs/2509.24409)
ask whether the scalar width of a direct sum of two nontrivial
uniform ranks must be at least the total dimension. **Yes, even
for matrices and any number of summands.** We leave their separate
question about the formal weight distribution aside.

Write $k_i$ for the rank cap on block $E_i$ of dimension $n_i$,
where $0<k_i<n_i$. Sum the caps and dimensions to get $k,n$.
Then every width satisfies
$$
          m\ge\max_i\left\{\frac{kn_i}{k_i},
                       \frac{(n-k)n_i}{n_i-k_i}\right\}\ge n.
$$
The latter inequality is strict unless all ratios $k_i/n_i$
are equal. For instance the sum of two rank-one blocks requires
at least twice the larger dimension.

Here is the proof. For a set $I$ of blocks let $k(I)$ be the
sum of their caps. The union formula above gives
$$
        \dim W-R(W)=\max_I\{\dim(W\cap E_I)-k(I)\}.
$$
For one direction choose $U=W\cap E_I$. For the other take
the blocks whose projections of $U$ reach the cap. The remaining
projections together count at least $\dim U-\dim(U\cap E_I)$.

The kernel of the representing map contains a space of dimension
$m(\dim W-R(W))$ of matrices with columns in $W$. Thus it splits
into independent codes of dimensions $m(n_i-k_i)$ on the blocks.
Every word active on exactly $I\ne\emptyset$ has rank above
$k(I)$ by the [minimum over subsets](LINKING.md#several-helpers-with-unknown-state)
argument. Otherwise truncation to a nonempty minimizing subset
would give a nonzero word in a space of nullity zero.

Fix $i$. On all other blocks take the direct sum of spaces of
dimensions $k_j$ and adjoin a single vector outside the chosen
space in every component. This gives a space of dimension at
most $k$ with positive nullity, and nullity zero on each proper
subsum. Take a nonzero word there, necessarily using every other
block. With no other blocks take the zero word instead.

Enlarge its row span to dimension $k$, possible since any word
using all blocks has rank greater than $k$. Projecting rows to
the quotient must be injective on the code at $i$. A nonzero
word lost there could be added to give an all-block word of
rank at most $k$. Thus $m(n_i-k_i)\le n_i(m-k)$. Duality
replaces all caps by $n_i-k_i$ and gives the other bound.

## A family with an exact answer

Let $Q_a$ give each $F$-subspace of $\mathbb F_{q^2}^a$
the dimension of its span over $\mathbb F_{q^2}$.
For $a,b\ge2$, $Q_a\oplus Q_b$ has no scalar widths. Its
matrix widths are **exactly**
$$
                       2d,\qquad d>\min(a,b).
$$
This includes the [binary counterexample of Gluesing-Luerssen
and Jany, Proposition 3.7](https://arxiv.org/abs/2211.11626),
where the widths are $6,8,10,\ldots$.

Each representation of $Q_a$ gives an action of the quadratic
field on the width space. In coordinates the lines spanned
over that field by $e_i+e_j$ force the same action at all
coordinates. The lines spanned by $e_i+\beta e_j$ force
multiplicativity. The two actions work for the direct sum
exactly when they have no common invariant subspace of
dimension $2u$ for $1\le u\le\min(a,b)$. For scalar
representations both preserve the quadratic subfield.
In general the entire width space gives the lower bound.
For sufficiency write the quadratic as $X^2-sX+c$ and
choose a generator $g$ of $\mathbb F_{q^d}^\times$. Use
the matrices
$$
     A=\begin{pmatrix}0&-c\\1&s\end{pmatrix},\qquad
     B=\begin{pmatrix}g&g(s-g)-c\\1&s-g\end{pmatrix}.
$$
Their product has trace $s^2-2c-g^2$ generating
$\mathbb F_{q^d}$ over $F$. The identity
$AB+BA-s(A+B)=(\operatorname{tr}(AB)-s^2)I$
forces any common invariant subspace to be linear over
$\mathbb F_{q^d}$. A common eigenline would put the trace
in $F$ by simultaneous triangularization.

## Prior work and questions

[Nistal](https://conjectures.nist.al/results/alfarano-degen-pure-nonpappus/)
already proved existence of pure multilinearity over every
finite field, with width 168 for non-Pappus.
For [coordinate lifts](https://conjectures.nist.al/results/coordinate-qmatroid-multilinear/)
we show that the ordinary and lifted widths agree up to finitely
many exceptions, both for matrices and for scalars. Giving
each column block a variable change of basis makes every
variable have degree at most one per determinant. This gives
width 40 for the non-Pappus $q$-matroid over every finite field.
Its minimum is between 9 and 40. What is it? For the
five-dimensional example above, what is the least width
over each larger base field?

Run `./check.sh widths`. In addition to the two finite steps
for the binary example the [script](../checks/widths_check.py)
excludes all 1,302 candidate common invariant spaces for
the pair of quadratic actions in dimension six.

Claude Opus 5.6 reviewed the mathematical arguments, suggested
the two uniform quadratic matrices and reduced the width-five
enumeration. Independent mathematical review and further
priority checks are pending.
