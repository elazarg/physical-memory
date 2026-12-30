# Four labels for a qubit and the cost of private parity

Give Alice a bit and Bob an unknown qubit. A reader wants the
outcome of one of two measurements on the qubit. Alice's bit
selects which. They can share an arbitrary finite-dimensional
state before the inputs arrive. Each sends one classical message
to the reader without hearing from the other.

* With **three labels** for Alice there is just one possible
  overlap between the two ordered bases, apart from commuting
  measurements. It is $1/3$, and Bob needs six labels.
* With **four labels** the geometry of the two measurements matters
  even with unlimited finite entanglement. An acute angle between
  the oriented Bloch vectors is impossible. A right angle forces
  Alice to measure a qubit in one of two mutually unbiased bases
  on each block of her space.
* This local statement determines a global cost in the
  [private parity problem](SOURCE-SIZE.md). Put a source at each
  vertex of a connected simple graph and a sender on each edge.
  The least number of bits is given by a
  [connected vertex cover](#senders-on-edges). On the cone over
  any simple graph $G$, the answer is
  $2n-\alpha(G)$ with $n$ senders and independence number
  $\alpha(G)$. In particular the optimum is NP-hard to compute.

The cost here is classical communication, with exact correctness.
We never discard an outcome. In the parity problem the senders,
readers and routes are fixed, all signals arrive, and we also
specify what the readers must *fail* to learn. The measurement
problem imposes no such privacy condition.

If several labs choose the measurement together, one setting
for a whole block of qubits, the [tree theorem](SWITCHES.md)
prices the messages and the entanglement at the same time.

## Measuring the qubit

Write $e_0,e_1$ for the standard basis and take
$$
     F=(f_0\ f_1)=\begin{pmatrix}c&s\\s&-c\end{pmatrix},
         \qquad c,s>0,\qquad c^2+s^2=1.
$$
Changes of basis and phases give this form. The requested sign
is $(-1)^j$ for outcome $e_j$ or $f_j$ according to the bit.
The two observables are $Z$ and $FZF^*$ with Bloch angle
$2\arccos c$. We count the union of the two alphabets on Alice's
side. She may reuse labels. Swapping the names of the outcomes
of just one measurement changes $c$ to $s$ and can change the
cost. Bob's alphabet is arbitrary and finite.

This is a special case of [localizing a measurement](ALGEBRAIC.md).
For background see [Pauwels et al.](https://arxiv.org/abs/2408.00831).
Here we ask how small one message can be, even when the reader
does not have to learn which measurement was chosen.

### An ensemble and two cancellations

Let $P_a,Q_a$ be Alice's two measurements, with the same set of
labels $a$. Use a common projective dilation and extend her reduced
state $\rho$ by zero. Feed Bob half a Bell pair. His labels specify
positive summands of $I/2\otimes\rho$ on the reference and Alice.
They also specify sign tables $(-1)^{k_a}$. On each summand the
signs applied to $P$ or $Q$ must match the corresponding reference
measurement with certainty. It suffices to test the four eigenstates,
since a positive contraction taking expectations zero and one on an
orthonormal basis is the projection prescribed by these expectations.
Any randomization by the reader can be fixed. Conversely, any such
decomposition works with a purification at Bob. On the purifying
system measure the transposes of the summands conjugated by the
inverse square root of the total state on its support.

Split into vectors $\sum_j e_j\otimes Te_j$. The reference marginal
of each commutes with both observables, since either measurement can
be predicted perfectly on the other system. Thus $T$ is a scalar
multiple of an isometry and the table is nonconstant. With $J=ZX$,
replacing $T$ by $TJ$ complements the table. Choose one orientation
per partition of the labels into two sign classes. Then
$$
  \sum_T TT^*=\rho,\qquad \sum_T TJT^*=0,\qquad
  P_aT=P_aT e_{k_a}e_{k_a}^*,\qquad
  Q_aT=Q_aT f_{k_a}f_{k_a}^*.                         \tag{1}
$$
The first two identities come from the product marginal and survive
the orientation changes. Conversely use both $T/\sqrt2$ and
$TJ/\sqrt2$ to recover an ensemble from (1). Also $P_a\rho Q_a=0$
since $e_j^*f_j=(c/s)e_j^*Jf_j$ for both $j$.

### When every table singles out one label

For $m$ labels on Alice's side, such a protocol exists exactly when
there are $m$ projections on a common nonzero finite-dimensional
space with
$$
               \sum_a R_a=\gamma I,\qquad \gamma=\frac{2}{1-c}.
                                                               \tag{2}
$$
The projections may include zeros. This connects the problem to
[scalar sums of projections](https://doi.org/10.4213/faa201).

Orient each table to have a single one. Within any one class of maps
$T,T'$ with the same table, $T^*T'$ is diagonal in both bases by
(1), hence scalar. Diagonalize this Gram matrix, dropping zero
vectors. This preserves (1). Form two lists of columns $X_1,Y_1$
from $Te_1,Tf_1$. Each list is orthogonal, even across groups, by
the label projections. Their Gram matrices are the same positive
diagonal matrix $D$. The second identity in (1) says
$X_1Y_1^*=Y_1X_1^*$. Thus both lists have the same range, the
support of $\rho$, and $Y_1=X_1 C$ with $C=C^*$ and $CDC=D$.
The Hermitian $D^{1/2} C D^{1/2}$ has square $D^2$, so commutes
with $D$. Thus $CD=DC$ and $C^2=I$. Its label blocks obey
$C_{aa}=-cI$. In the basis $X_1D^{-1/2}$ we have
$$
                     \rho=2D(I+cC)/s^2.
$$

Write $(I+C)/2=W^*W$ with $WW^*=I$. Each block column $W_a$
is $1/\sqrt\gamma$ times an isometry. Thus
$R_a=\gamma W_aW_a^*$ gives (2). Conversely use scaled isometries
onto the ranges of the projections to form $W$, then $C$. Set
$X_1=I$, $Y_1=C$. The maps defined by the two lists are isometries
since their corresponding columns have inner product $-c$.
The $e_0$ columns $(Y_1+cX_1)/s$ are orthogonal to their own
coordinate groups, and the $f_0$ columns $(X_1+cY_1)/s$ to their
own groups of $C$. Use these two projective measurements. Hermiticity
of $C$ gives cancellation, so a common rescaling gives (1).
Both orientations must occur in the original ensemble for every
nonempty group. If $r_a$ maps survive diagonalization in that group,
each orientation contributes rank at most $r_a$. Their combined
rank bounds must all be attained since the total has rank
$2\sum_a r_a$.

Here are some consequences.

* With at most three labels every nonconstant table is of this kind.
  Since $\gamma>2$ at least three projections are needed. With three
  all must be identity by testing any kernel, so $\gamma=3$ and
  $c=1/3$. All six oriented tables are necessary and suffice. In
  suitable bases $C=(2\mathbf1\mathbf1^t/3-I_3)\otimes I_r$ with
  $\mathbf1=(1,1,1)^t$. Commutation gives three identical diagonal
  blocks of $D$. Thus Alice's reduced state on its support is
  $\operatorname{diag}(1/2,1/4,1/4)\otimes\tau$ up to unitary
  change of coordinates, for some density matrix $\tau$.
* With arbitrary finite alphabets and only singleton tables, precisely
  the rational $c$ work. Take traces in (2). For $\gamma=N/r$ in
  lowest terms use the first $r$ rows of a normalized Fourier matrix
  of order $N$ for $W$. The minimum Schmidt rank of a pure resource
  in this class is $N$ and its minimum entropy in bits is
  $1+\tfrac12\log_2(r(N-r))$. Indeed each eigenspace of $D$ reduces
  the construction, so has dimension $kN$ with positive eigenspace of
  $C$ of dimension $kr$. Its normalized state gives each sign half
  the weight uniformly, adding $\log_2 k$ to the displayed entropy.
  Mixing orthogonal blocks only adds the entropy of their weights
  to their average entropy. At three labels the minima are three
  and $3/2$.
* For four singleton labels the list is exactly $c=1/n$ for integers
  $n\ge2$. Complementing the projections changes $\gamma$ to
  $4-\gamma$. Complementing $W^*W$ changes any scalar $\beta>1$
  to $\beta/(\beta-1)$. Both moves are reversible. A sum cannot
  have scalar strictly between zero and one, excluding $(3,4)$ too.
  On $(2,3)$ the two moves successively subtract two from
  $2/(\gamma-2)$. The endpoints three and four are attainable,
  giving the list. Reversing from $(r,N)=(1,3),(1,4)$ replaces
  $(r,N)$ by $(N-r,3N-4r)$, preserving coprimality, so the same
  resource minima are attained with four labels throughout.

### Four labels and the angle

**Theorem.** For $c>s$ even four labels at Alice are impossible.
For $c=s$ four work and force both measurements to be projective
on the support of her state. There is an orthogonal decomposition
into qubits reducing both measurements and $\rho$. On each qubit
$P$ uses two labels and $Q$ the other two, in mutually unbiased
bases. The state is scalar there. Conversely all such pairs and
states work with a purification at Bob. He needs at least four
labels, and four suffice in a single block by teleportation.

Here is the quadratic estimate behind the theorem. Orient the sign
tables as singletons with one exceptional one, or as one of three
balanced sign columns $++--,+-+-,+--+$. Use $b(k)=1$ for a
singleton, zero otherwise. For two maps $T,T'$ with bits $k,h$,
use separately the real and imaginary parts of the following
quantities, keeping the names for the resulting real arrays,
$$
 M=T^*T',\qquad
 l_a=\langle P_a T e_{k_a}, P_a T'e_{h_a}\rangle,\qquad
 r_a=\langle Q_a T f_{k_a}, Q_a T'f_{h_a}\rangle.
$$
By completeness $M_{xy}$ is the sum of the $l_a$ over the cell
$(k_a,h_a)=(x,y)$, and $(FMF)_{xy}$ is the sum of the $r_a$
there. Put $w_k(a,d)=1$ for equal bits and $-b(k)$ otherwise.
Then with $t=c/s\ge1$,
$$
 \begin{split}
 B&=\sum_{a<d} w_k(a,d)w_h(a,d)(l_a l_d+r_a r_d),\\
 D_0&=\sum_a(-1)^{k_a+h_a} l_a r_a,\\
 B-D_0&\le (b(k)+b(h))\det M.                              \tag{3}
 \end{split}
$$

* For identical tables $M=xI$. The difference is
  $(2+2b(k))x^2-\|l+r\|^2/2$. In each class $l+r$ sums to
  $2x$. The bound is then $4x^2/3$ for singletons, strictly
  below $2x^2$ unless $x=0$, and zero for balanced tables.
* For distinct balanced tables each cell holds one label. Here
  $B=0$ and
  $D_0=(c^2-s^2)\|M\|_F^2+s^2((\operatorname{tr}M)^2+
  (M_{01}-M_{10})^2)$. Equality forces $M=0$ if $t>1$ and
  symmetry and zero trace if $t=1$.
* For distinct singletons $M$ has rows $(t(x+y),x),(y,0)$
  since the $11$ cell is empty. Then $FMF=M^t$. With
  $v_a=(-1)^{k_a+h_a}$ we have
  $B-D_0=(t-1)^2(x+y)^2-\|l+vr\|^2/2$ with pointwise
  product $vr$. In $00$ the two terms sum to $2t(x+y)$ and
  the others are $x-y,y-x$. Thus the difference is at most
  $(1-2t)(x+y)^2-(x-y)^2\le-2xy$.
* For a singleton $k$ and balanced $h$ take $h=1$ at the
  exceptional label. Complementing $h$ by $T'\mapsto T'J$
  preserves (3), since $l_a,r_a$ change by opposite signs
  depending just on the old bit $h_a$, and $w_h$ vanishes
  between different bits. The empty $10$ cell forces $M$
  to have rows $(x,y),(0,x+y/t)$, with $FMF$ having rows
  $(x+y/t,-y),(0,x)$. The two labels in $00$ contribute
  $(l_1-r_2)(l_2-r_1)\le y^2/(4t^2)$ to $B-D_0$. Together
  with the other labels this gives at most
  $-(1+1/t-1/(4t^2))y^2-\det M\le\det M$, since
  $\det M\ge-y^2/(4t^2)$. Transpose for the other order.

Sum over ordered pairs and both real and imaginary parts. The sum
of $B$ is nonnegative. For each pair of labels the first terms
sum to the squared Frobenius norm of
$\sum_T w_k(a,d)P_aT e_{k_a} e_{k_d}^*T^*P_d$, and likewise for
$Q$. The sum of $D_0$ is $c^{-2}\sum_a\|P_a\rho Q_a\|_F^2=0$.
Twice the sum of the two determinants is the real Hilbert–Schmidt
inner product of $TJT^*$ and $T'JT'^*$. The right side therefore
sums to zero by (1), even with the indicated weights. Every inequality
must be an equality.

The case $T=T'$ excludes singleton tables. The vanishing norms
now give $P_a\rho P_d=Q_a\rho Q_d=0$ for distinct labels.
So the support reduces both measurements and $\rho$ commutes
with them. On this support $P_aQ_a=0$. For $c>s$, equality for
distinct partitions makes their ranges orthogonal. Orthogonalize
within each class as before. The resulting nonzero $TJT^*$ on
mutually orthogonal ranges cannot sum to zero.

At $c=s$ let $U_i,V_i$ sign $P,Q$ by balanced column $i$. For
distinct $i,j,k$,
$$
 U_iU_j=U_k,\qquad V_iV_j=V_k,\qquad
 I+\sum_i U_iV_i=4\sum_a P_aQ_a=0.
$$
Let $E_i^\pm$ project onto the spans of images of the $\pm\mathrm i$
eigenlines of $J$ under the maps in class $i$. Within one class
the two spaces are orthogonal by the scalar Gram property. With
one sign fixed the spaces across classes are orthogonal by (3),
since symmetric traceless matrices anticommute with $J$.
For either sign (1) gives $\sum_T T p^\pm T^*=\rho/2$ with
$p^\pm$ the eigenprojections of $J$. Thus the corresponding
$E_i^\pm$ partition identity and commute with $\rho$.

The projections $D_i=E_i^++E_i^-$ sum to $2I$, so their
kernels $S_i$ partition the space. On its own class $U_iV_iT=TJ$.
Thus $\sum_i U_iV_iD_i=0$ and $U_kV_k=-I$ on $S_k$.
Each $U_i,V_i$ preserves $S_i$ by construction. In fact all preserve
every $S_j$, since $U_i$ maps $S_j$ into $S_i^\perp$ and also
into $S_k^\perp$ by $U_i=U_kU_j$, and likewise for $V$.
On $S_k$, $U_k=-V_k$ commutes with all the other reflections.
In each of its eigenspaces $U_i,V_i$ anticommute. Pair an eigenbasis
of $\rho$ on the positive $U_i$ space with its image under $V_i$.
This gives the asserted qubits with disjoint label pairs. Conversely
Bob can read the block on his purification and teleport, reporting
the block and correction. In any one block the product state has
rank four and each table allows only proportional maps.

**Obtuse angles.** At $c=1/\sqrt3$ use the standard measurement
in dimension four and the columns of
$$
 \frac{1}{\sqrt3}\begin{pmatrix}
 0&1&1&1\\ -1&0&1&-1\\-1&-1&0&1\\-1&1&-1&0
 \end{pmatrix}.
$$
For each balanced partition the compression of $V_i$ to either
$U_i$ eigenspace equals $-U_i/3$, so the off-diagonal block is
$2cs$ times a unitary. This gives two copies of the desired axes
per partition. The corresponding $TJT^*$ sum in each partition
is $(U_iV_i+I/3)/(2cs)$. Summing gives zero by the zero diagonal
of the matrix. Thus (1) works. The full four-label list in the
obtuse range is open.

## Reading the decoder on many sites

Let $R$ be a qubit with observables $A_j$ cycling through
$X,Y,-X,-Y$ starting at zero. Use two nonempty sets of laboratories
$B,L$. On a fixed joint state each site has a binary setting and
returns one classical label. At $B$ write $d,u$ for the settings
and labels, at $L$ write $z,a$. Each site of $L$ has at most four
labels in total. Suppose

1. the marginal on $R,L$ is $I/2\otimes\omega$, allowing arbitrary
   entanglement among $L$, and
2. the sign $h(u,a)$, without knowledge of the settings, perfectly
   matches $A_{|d|+|z|}$ on $R$ for all settings. Here $|z|$ counts ones.

Let $\chi_1,\chi_2,\chi_3$ be the three balanced sign columns above.
Then every occurring $u$ determines a unique factorization
$$
             h(u,a)=s_u\prod_{i\in L}\chi_{\kappa_i(u)}(a_i)
                \quad\text{for every }a .                      \tag{4}
$$
Fix $d$ and write $U$ for the random record on $B$ and
$K=\kappa(U)$. The law of $K$ is independent of $d$ and
$\Pr(K_i=k)\le1/2$. For any $A\subseteq B$, given an occurring
record $v$ on $B\setminus A$ and any occurring completion $u$,
$$
          \Pr(U_A=u_A\mid v)\le
                2^{-|A|}\Pr(K=\kappa(u)\mid v).                 \tag{5}
$$

**Proof.** Fix all settings except one at $L$ to zero and use the
other outcomes to decompose the product state on that site and
$R$. Apply the right-angle theorem at every such site. Given
$d,u$, project onto any joint tuple of qubit blocks of positive
weight. The perfect matches survive since the effects preserve the
blocks. For fixed $z$ and all but one outcome at $L$, the qubit
$R$ is maximally mixed whenever the event occurs. Either of two
perpendicular axes can still be matched by varying the remaining
setting. Thus at each setting both outcomes there have equal
probability and opposite signs. Moving along the cube gives uniform
probabilities on all $2^{|L|}$ outcomes and the decoder alternates
in every bit.

Use Pauli coordinates $X_i,Y_i$ for the two measurements on each
block and put $\sigma_{i,0}=X_i,\sigma_{i,1}=Y_i$. The state lies
in a prescribed eigenspace of
$G_z=A_{|d|+|z|}\otimes\prod_i\sigma_{i,z_i}$ for each $z$.
Since $A_{j+1}=\mathrm i A_j Z$,
$$
                    G_0G_z=\prod_{i:z_i=1}(-Z_R Z_i).
$$
Thus the signs as $z$ changes are products of the individual
changes. Each site uses all four labels over the two settings,
with disjoint pairs, so its sign column is balanced. This gives
(4) on the full table. Uniqueness by orthogonality gives the
same indices and overall sign for every block and every $d$
where $u$ occurs. Averaging over uniform $z$ makes $a$ uniform
on all tuples given $d,u$.

For fixed other outcomes, summing over $u_j$ at one laboratory
leaves the state of $R$ independent of $d_j$. Before summation
the conditional state is an eigenstate on one of two perpendicular
axes according to $d_j$, so the sum is maximally mixed after
normalization. Hence the probability-weighted signs cancel.
Average over $z$, use the uniformity just proved and compare
coefficients of the orthogonal products in (4). Cancellation over
$u_j$ holds separately for each $K$. Given $K$ and all other
words, each particular $u_j$ has probability at most $1/2$.
The same bound holds on forgetting some of those other words.
Multiplying along an ordering of $A$ gives (5).

To see where the indices are recorded, sign the two measurements
at $i$ by $\chi_k$, giving reflections $U_{i,k},V_{i,k}$. Put
$$
 D_{i,k}=-\tfrac{\mathrm i}2[U_{i,k},V_{i,k}],\qquad
 \Pi_{i,k}^\epsilon=\mathbf1_{\{\epsilon\}}(D_{i,k}),\quad
                       \epsilon=\pm1 .
$$
In each block the three operators $D_{i,k}$ are $0,Z_i,-Z_i$
in some order. For either sign the projections partition identity.
For a given $k$ the two sign projections are orthogonal.
The products of the matching equations from (4) at $z=0$ and
at just $z_i=1$ give $D_{i,\kappa_i(u)}=-Z_R$ on every conditional
support. Indeed the signings at the other sites cancel, giving
$\mathrm i Z_R U_{i,k}V_{i,k}=I$ there, and the reverse product
gives its adjoint.

Each $u$ leaves $R$ maximally mixed by varying $z$. Thus given
$Z_R=-\epsilon$ the law of $U$ is unchanged and $K$ can be read
perfectly on $L$ using the $\Pi^\epsilon$ measurements. In both
cases the state on $L$ is $\omega$. This proves the assertions on
the law of $K$ by orthogonality of opposite signs. Each projection
commutes with $\omega$ since the latter is a sum over $u$ of
operators supported in its eigenspaces.

### A fractional cover

Assume that conditional on either sign of $Z_R$ the laboratory state
is a product over sources. Each source can be entangled across the
sites it serves. The sources touching $L$ are the same for either
sign. All factors on $B$ alone may be combined and can depend on
the sign. Let $\mathcal F_i$ be the list of sources at $i\in L$
also meeting $B$, called crossing sources. Take $I\subseteq L$
and let $A\subseteq B$ contain every neighbor of $I$ across these
sources. For nonnegative weights with $\sum_{i\in I:e\in\mathcal F_i}
w_i\le1$ at each source $e$, and $u,v$ as in (5),
$$
 \Pr(U_A=u_A\mid v)\le
 2^{-|A|}\prod_{i\in I}\Pr(K_i=\kappa_i(u))^{w_i}
 \le 2^{-|A|-\sum_i w_i}.                                     \tag{6}
$$
In particular $\sum_{j\in A}(b_j-1)\ge\sum_i w_i$ for fixed
lengths or expected prefix code lengths. In the latter case bound
conditional entropy from below by (6) and bound it above by the
sum of the single-word entropies. By linear programming duality
the best right side is the minimum fractional cost of covering
$I$ by crossing sources.

Indeed, on local supports each $\Pi_{i,k}^\epsilon$ acts only on
the shares in $\mathcal F_i$. Given the sign and $u$, the local
support is $D_u\otimes H$, with $H$ the full local support from
sources missing $B$, which were untouched. Spans for different
$k$ are orthogonal by the copy property and together fill the
support. Thus the corresponding projection is the projection onto
a span of $D_u$ tensored with identity on $H$. In particular every
$\mathcal F_i$ is nonempty. Also $K_I$ is independent of $v$ by
the product over sources at either sign.

For the event $K_I=\kappa_I(u)$ of probability $p$ use the product
$Q$ of its plus projections and put $\sigma=\omega Q/p$. Label the
tensor factors of $\omega$ by sources, retaining their shares in $L$.
With base-two relative entropy,
$$
 -\log_2 p=D(\sigma\Vert\omega)
 \ge\sum_i w_i D(\sigma_{\mathcal F_i}\Vert\omega_{\mathcal F_i})
 \ge-\sum_i w_i\log_2\Pr(K_i=\kappa_i(u)).
$$
For the first inequality expand in a common order of factors.
Each increment is the cross entropy against the corresponding
reference factor minus the conditional entropy given earlier
factors. It is nonnegative and can only increase with more
conditioning by [strong subadditivity](https://doi.org/10.1063/1.1666274).
The weights charge each increment at most once. For the second
inequality the marginal of $\sigma$ is supported on the individual
event, whose projection commutes with the reference marginal. Use
nonnegativity of relative entropy to the reference conditioned on
that event. Now use (5).

### An integral cover

Let $\tau$ be the fewest crossing sources covering $I$. The trace
of such a source is the set it serves in $I$. If every member of
$I$ lies in at most two distinct maximal traces, then
$$
         |\operatorname{supp} K_I|\ge2^\tau,\qquad
         \sum_{j\in A}(b_j-1)\ge\tau                            \tag{7}
$$
for fixed lengths. The length conclusion follows from (5) and
independence from $v$. The gain can be strict even after rounding.
With six sites served by the six different pairs of four sources
the fractional optimum is two, the integral optimum three.

First enlarge every trace to a maximal one containing it, adding
trivial shares. Group sources with the same enlarged trace. Then
keep one site per distinct inclusion-minimal list $\mathcal F_i$
in $I$. This preserves the covering number and cannot increase the
support size of the index tuple. Write $I$ for the retained sites.
Every list has one or two entries, and distinct sites now share
at most one crossing source. They may share arbitrary sources
internal to $L$.

**Independent choices of source blocks.** At each site set
$F_i=\sum_k U_{i,k}\Pi_{i,k}^+$. On each qubit this is a unitary
exchanging the two $Z_i$ lines and interchanging the two sign
projections for every $k$. The product over $L$ preserves $\omega$.
To see this use (4) at $z=0$. For each $d,u$ the two diagonal
blocks at $Z_R$ are conjugate by $\prod_i U_{i,\kappa_i(u)}$
since $A_{|d|}$ exchanges the $Z_R$ lines. On the block for
$Z_R=-1$ this product equals $\bigotimes_i F_i$ by the copy
property. Sum over $u$. Partial traces give the same invariance
on every subset.

For $J\subseteq I\setminus\{i\}$ let $\mathcal C_i(J)$ be the
unital star algebra generated by the normalized matrix coefficients
$$
 \omega_i^{-1/2}\operatorname{tr}_J
   ((I\otimes X)\omega_{\{i\}\cup J})\omega_i^{-1/2}
$$
for all matrices $X$ on $J$, on local supports. Write $\mathcal C_i$
for the algebra using all other retained sites. Smaller algebras
are included by extending $X$ with identities. Conjugation by $F_i$
preserves each algebra by the invariance just proved. The algebras
factor over sources since product $X$ span, and identity on a
source gives identity in its factor. A source missing $J$ gives
only scalars. Write $\mathcal C_i=\bigotimes_e\mathcal C_{i,e}$.
Each $\Pi_{i,k}^\pm$ commutes with $\mathcal C_i$ by commutation
with $\omega_I,\omega_i$.

Conjugate $\omega_I$ by $\bigotimes_i\omega_i^{-1/2}$ to form
$\Omega$. This preserves which tuples of plus projections have
nonzero weight. It still factors over sources, and
$\Omega\in\bigotimes_i\mathcal C_i$ by taking coefficients one
site at a time. Each source factor thus belongs to its own product
of algebras. In a minimal central block a finite-dimensional star
algebra acts as a full matrix algebra tensored with identity on
a multiplicity space. Hence the support of $K_I$ has the following
exact description.

* For each source $e$ independently choose a tuple $y_e$ of central
  blocks of the $\mathcal C_{i,e}$ in which its factor of $\Omega$
  is nonzero. Every local central block occurs in some such tuple
  by full local support and invertibility of the changes elsewhere.
* At each site independently choose any $k$ whose plus projection
  is nonzero on the resulting sector. These lists depend only on
  crossing sources. Every combination works because the projections
  act on multiplicities and $\Omega$ acts as identity there.

**Forcing a value.** Suppose fixing just $y_e$ forces $K_i=k$
regardless of the other choices. Then another $y_e$ excludes $k$
regardless of the other choices. Indeed the central projection
$E$ at $i$ for that one source, tensored with all other identities,
satisfies $E\le\Pi_{i,k}^+$. Let $J$ be the other sites in $I$
served by $e$. Then
$$
 E'=F_i E F_i^*\in\mathcal C_i(J),\qquad E'\le\Pi_{i,k}^- .
$$
No other crossing source at $i$ reaches $J$. Thus $E'$ acts
trivially on all those other crossing shares. Take a full central
sector where $E'$ is nonzero. Domination forces the minus projection
to be identity there, since it acts on multiplicities and $E'$ on
matrix factors. This persists for every choice of the other crossing
sectors, while the minus projection ignores internal shares.
The new central block of $e$ alone therefore excludes $k$ for the
plus measurement. Choose a tuple realizing it.

**Counting.** Draw each crossing source as a vertex and each site
as an edge on its one or two sources. Select every vertex capable
of forcing a value on some incident edge. Two vertices cannot do
this on the same edge. Their independent choices would have to
force the same value, and then one could exclude it while the
other forced it. Use one witnessing edge per selected vertex,
recording one independent bit by forcing or excluding the value.
Remove all incident edges.

Any remaining singleton edge has at least two possible labels even
at a fixed profile. Pay for its vertex by that bit. Singleton edges
are isolated by minimality. In each remaining component of pairs
fix a profile at a root and traverse a spanning tree outwards.
With the parent fixed, at least two labels are possible on the
edge to a new child by choosing its profile and a list entry.
Otherwise the parent could force a value. This choice does not
affect previously recorded bits. Thus every non-root vertex gives
another bit. All these selected vertices together cover the edges,
so at least $2^\tau$ tuples occur.

For a single laboratory at $B$ with a Bell pair to $R$ the upper
bound $1+\tau$ is attainable for $I=L$. Assign each site to one
of the covering sources. Use a GHZ state per source on its assigned
sites and $B$. Measure $X,Y$ according to the setting at each
assigned site and report setting and outcome. At $B$ measure the
Bell share and the other shares in the basis
$(|0,p\rangle+(-1)^q(-\mathrm i)^d|1,\bar p\rangle)/\sqrt2$
and send $p,q$. Here $p$ lists one bit per assigned source and
$\bar p$ is its complement. For $x_i$ the bit of $p$ assigned to
site $i$ and $a'_i$ its outcome sign, the remaining amplitude
ratio on $R$ is $(-1)^q\mathrm i^d\prod_i a'_i(-\mathrm i)^{z_i}
(-1)^{x_i z_i}$. Dividing by $\mathrm i^{d+|z|}$ gives the
required sign as a function of the messages alone.

## Private parity

Take $n\ge3$ senders, every even-weight input $x$ possible.
Require that the joint word distinguish exactly
$f(x)=\frac12\sum x_i\bmod2$ by its support, and that deleting
any word leave all allowed inputs possible. Messages are simultaneous
and have fixed lengths. Sources are independent finite-dimensional
states on prescribed subsets of the senders. Private randomness is
free. Even an extra hidden common coin is allowed for the lower
bounds. See [source patterns](SOURCE-SIZE.md) for the background.

### Getting a qubit from the one-bit words

Every sender needs at least one bit by the deletion condition.
Suppose there is no common quantum source and at least two senders
use one bit. Call these senders $S$ and all others $T$. For each
short word either completion must occur given the others, with
opposite answers. Thus on every occurring record the decoder is
the product of all short signs and a function of the long words.
Only now fix the common coin for correctness on all inputs.
Purify each source on its own senders and dilate measurements using
private ancillas. Write $\psi$ for the product of pure sources.

Merge the long senders into one site with their decoder sign.
Use all zeros or one specified one there. If there are no long
senders, absorb the constant sign in a short measurement. There are
at least three sites. For their two reflections $X_j,Y_j$ put
$W_j=X_j Y_j$, $P_0=\prod_j X_j$. Correctness gives
$$
      P_0\psi=\psi,\qquad W_i W_j\psi=-\psi\quad(i\ne j).
$$
Comparing against a third site shows $W_j\psi=\xi$ independent
of $j$ and $W_j^2\psi=-\psi$. Conjugating by $P_0$ gives
$P_0\xi=-\xi$, so $\xi$ is a unit vector orthogonal to $\psi$.
Call a source **active** if projecting its factor to the initial
pure state changes $\xi$. At least one is active and each active
source serves every site used here, since $W_j$ leaves all factors
missing $j$ unchanged. Thus $T$ is nonempty and every active source
contains $S$ and some long sender. Let $P$ be the union of the
long members of all active sources.

On the joint support of the short side, for any $i\in S$ put
$$
        X_R=\prod_{j\in S}X_j,\qquad
        Y_R=-Y_i\prod_{j\in S\setminus\{i\}}X_j.
$$
Both preserve the support by matching on the long side.
They anticommute there by $X_RY_R=-W_i$ and $W_i^2\psi=-\psi$.
Thus they give a qubit factor $R$, keeping all multiplicities.
Then $Z_R\psi=\mathrm i\xi$. The long signs match $A_j$ for
all long settings of weight $j$, by using its parity at $i$ and
zeros at the other short sites. The four required answers are
$0,1,1,0$ as $j$ runs modulo four.

### Conditioning on other words

Partition $T=B\sqcup L\sqcup M$ with $B,L$ nonempty and each
member of $L$ using two bits. Use setting zero and condition on
any occurring word tuple at $M$. Merge sources linked through
senders in $M$, taking transitive closure. Assume no merged group
touching $L$ includes an active source.

The matching property on $R,B,L$ survives and $R$ is maximally
mixed. Before the conditioning each $Z_R$ sign leaves the inactive
factors unchanged by $(I\pm Z_R)\psi=\psi\pm\mathrm i\xi$.
The active ones may now be correlated. After tracing the short
side and conditioning at $M$, each conditioned measurement acts
in just one merged group. The two normalized diagonal states on
the remaining laboratories therefore have the form
$\alpha_\pm\otimes\bigotimes_e\omega_e$. All sign dependence is
on shares at $B$ alone. The other factors, indexed by groups
meeting $L$, are unchanged between signs.

To exclude coherence on $R,L$, fix any occurring labels of $L$ at
zero settings. They occur equally under either sign and leave states
$\alpha_\pm\otimes\beta$ on $B$ with the same $\beta$. At settings
zero and one specified one, the two signed reflections $H_0,H_1$
on $B$ match $X_R,Y_R$ with those fixed words in the decoder.
Thus $H_1H_0$ agrees with $X_RY_R=\mathrm i Z_R$ on the conditional
support. Taking partial inner products at $R$ gives orthogonal
supports for the two diagonal states at $B$, hence for $\alpha_\pm$.
This already holds before measuring $L$. Positivity supports the
off-diagonal block between these orthogonal factors on $B$, so its
trace over $B$ vanishes. The product marginal on $R,L$ and all
other hypotheses of (6) follow.

**A cut.** Join long senders sharing a source. For nonempty
$B\subseteq T$ take the $g$ components after deleting $B$ which
miss $P$, with union $D_0$. Let $g'$ of them contain a two-bit
sender. Then
$$
 \sum_{j\in B}(b_j-1)\ge g',\qquad
 \sum_{j\in B}(b_j-1)+\sum_{i\in D_0}(b_i-2)\ge g .            \tag{8}
$$
If $g'>0$ take one two-bit sender from each such component as $L$
and all other long senders outside $B$ as $M$. Merging cannot
link distinct chosen components or reach active sources from them.
Use unit weights in (6). Each remaining component already pays an
extra bit. Whether $B$ alone must pay for all $g$ in general is
[still open](SOURCE-SIZE.md#separating-several-groups-at-once).

In particular one source on $k\ge3$ original senders and $r\ge1$
outsiders each linked by pairs to any nonempty subset of the originals,
with no other sources, costs exactly $\min(2n-1,k+3r)$ for **all**
$r$, where $n=k+r$. To improve on $2n-1$ only the original source
can be active. Take $B$ to be all long originals and use (8).
Each outsider forms its own component. Count one per original,
two per outsider, and at least $r$ extra. Both upper bounds follow
from the next construction.

## Connected covers

Assume the network is connected. A connected cover consists of
sources whose union contains all senders and whose intersection
graph is connected. For a source $H$, let $t_H$ be the minimum
number of *other* sources in such a cover containing $H$. Set
$$
                D=\max(1,\max_H (|H|-t_H)).
$$
Contained and repeated sources may be discarded. They can be
distributed as independent tensor factors of larger sources, and
replacing members of a connected cover by larger sources keeps
it connected and cannot lower the saving.

**Upper bound.** The total cost is at most $2n-D$. First use
independent pads modulo four on a spanning tree of the sender
graph, adding at one endpoint and subtracting at the other.
Solving successively at leaves shows that the new inputs $y_i$
are uniform subject to sum $2f$ modulo four. At cost $2n-1$
send the high bit of $-y_1$ and all other residues in full.
XOR with the high bit of the sum of these other residues gives
$f$. The law and every deletion have the required privacy.

Alternatively order a minimum cover from $H$ so each new source
meets the union so far. Each must add a sender or it could be
deleted. Use a GHZ state at $H$ and one at each new source on
the new senders and just one earlier sender. The parent of this
source is the first source of that earlier sender. Apply phase
$\mathrm i^{y_i}$ on the one component of sender $i$'s first qubit,
then measure all its qubits in the basis
$(|0,p\rangle+(-1)^q|1,\bar p\rangle)/\sqrt2$. Send $p,q$
and, outside $H$, the low bit $m_i$ of $y_i$. Each non-root
source costs one $p$ bit. Write $\pi_j$ for the XOR of these
bits along the path from $H$ to source $j$ and $a(i)$ for the
first source of $i$. The two contributing initial strings at fixed
$p$ are distinguished by the root bit. Comparing phases gives
$$
              \bigoplus_i q_i=f\oplus
                    \bigoplus_{i\notin H}\pi_{a(i)}m_i .
$$
At fixed pads all records satisfying this equation are equally
likely. The $m_i$ are independent fair bits. Deleting any word
loses a $q_i$ and erases the constraint. The length is
$n+t_H+n-|H|$.

**Matching lower bound.** For each $H$ call the other senders
outsiders. Record each nonempty trace on outsiders of a source,
including a marker $*$ if the source also meets $H$. Take the
distinct maximal sets including the marker in the inclusion test.
Write $\mathcal C_H$ for this list. For example, with
$H=\{1,2,3,4\}$ and sources $\{4,a\},\{a,b\}$, both
$\{*,a\},\{a,b\}$ are needed. Their actual representatives suffice
for $t_H$, since enlarging a set preserves links via outsiders and
links via original senders can go through $H$.

The optimum is $2n-D$ if, after discarding contained sources,

1. each pair of sources shares at most $D$ senders, and
2. for each $H$ with $|H|>D+1$ every outsider lies in at most two
   sets of $\mathcal C_H$.

For a common source the result is immediate. Improving on $2n-D$
would require $|S|>D$ short senders. By the first condition there
is a single active source $H$, of size at least $D+2$. Take $B$
to be the long members of $H$, $L$ the two-bit outsiders and $M$
all other outsiders. Each member of $M$ costs at least one extra
bit above two. We show
$$
                         t_H\le |M|+\sum_{j\in B}(b_j-1).        \tag{9}
$$
This suffices since the remaining baseline is $2n-|H|$.

Make the maximal sets vertices. Each $i\in M$ is an edge on its
two vertices, or a loop if there is only one. Assign each source
serving outsiders to a dominating maximal set, giving trivial shares
to additional outsiders. After conditioning at $M$ the merged groups
meeting $L$ stay inside the corresponding components of this graph.
None contains $H$. Combine their states within each component.
The crossing components must contain a marked vertex and cover
$L$. Each member of $L$ still lies in at most two of them. By (7)
there is a cover by $t\le\sum_{j\in B}(b_j-1)$ such components.
For $L$ empty take none.

Take all vertices in each selected component. This costs at most
one plus its edge count and reaches $H$ through a marked vertex.
An unselected component either has a marked vertex or shares an
outsider in $L$ with a selected component. Indeed all components
are linked to the root by marks and links through $L$, and each
such link has a selected end. Choose an entry vertex with such
a connection. In a component with as many edges as vertices or
more, take all vertices. In a nontrivial tree take all but a leaf
other than the entry. For an isolated vertex without loops take
none. The chosen vertices are connected to the root, cover all
remaining members of $M$ and cost at most the number of edges in
these remaining components. Use the actual source representatives.
The total is at most $t+|M|$, proving (9).

### Senders on edges

Put a source at each vertex of a connected simple graph with
$n\ge3$ edges and a sender on each edge, served by its endpoints.
Both conditions hold. If $c_v$ is the least size of a connected
vertex cover containing $v$, the cost is exactly
$$
              2n-\max\{1,\max_v(\deg v+1-c_v)\}.
$$
Indeed $t_v=c_v-1$. Only maximum-degree vertices need to be
considered. The $c_v$ differ by at most one, since a vertex
outside a minimum connected cover has a neighbor in it.

Make a cone by adjoining a new vertex adjacent to every vertex of
a simple graph $G$ on $p$ vertices. The new vertex has maximum
degree $p$. A cover containing it needs exactly $\tau(G)$ other
vertices, the vertex cover number of $G$. Connectivity is automatic.
Omitting it requires all $p\ge1+\tau(G)$ vertices. Thus the cost is
$$
               \boxed{2n-\alpha(G)},\qquad n=p+|E(G)|\ge3 ,
$$
since complements of vertex covers are independent sets.
For $K_{3,3}$ and the triangular prism the source sizes are identical,
one six and six fours. Both networks have fifteen senders. The first
costs 27 bits since a full side is independent. The second costs 28,
since each triangle contributes at most one and a nonadjacent pair
is available.

The threshold problem on simple graphs belongs to NP by the cover
formula and is NP-complete even on cones over cubic graphs. For a
cubic base the cost is $4p+\tau(G)$. The
[cubic vertex cover gap of Chlebík and Chlebíková](https://doi.org/10.1016/j.tcs.2005.11.029)
gives NP-hardness of distinguishing cost at most $b$ from cost
greater than $(1+1/891-\eta)b$ for every $0<\eta<1/891$ under
this promise. Indeed start with threshold $h$ for vertex cover and
gap $100/99-\delta$. We may assume $h\ge p/2$ by counting edges,
sending smaller thresholds to a fixed no instance. Then
$b=4p+h\le9h$. Take $\delta\le9\eta$ sufficiently small.

## Evidence and scope

Run `./check.sh four_labels knowledge_quantum source_size`.
The [four-label checks](../checks/four_labels_check.py) verify
(3) using all principal minors of six symbolic quadratic forms
in $t\ge1$, and test equality restrictions at two rational values.
They verify Bell ensembles exactly, try all qubit labelings, and
count index supports on a triangle. They compare connected joining
orders to covers on 767 connected labeled simple graphs through
five vertices with at least three edges, check 3,554 instances of
the component count with loops or ordinary edges, and test every
simple base graph through six vertices with at least three edges
in its cone. These are finite or symbolic checks of parts of the
proof. They do not optimize over quantum devices.

The arguments are written proofs. The unrestricted connected-cover
question and the full list of obtuse angles remain open. Claude
Opus 5.6 reviewed the mathematics, corrected the mixed-table bound,
and suggested the short argument using $I-D_i$, the multiplication
of the $G_z$, the expected length bound and the marker example.
The review also prompted the explicit degree-tie argument on cones.
Independent mathematical review is pending.
