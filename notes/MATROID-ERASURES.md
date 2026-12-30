# How much can be stored when the possible losses are matroid bases?

On $n$ sites of equal dimension $D$, suppose one must recover
an encoded quantum state after losing **any** $a$ sites, or
one of a given nonempty family $\mathcal B$ of $b$-sets,
where $0\le a<b\le n$. The receiver knows the lost set.
There is no restriction on recovery from other sets. A code
has dimension $K$ if it stores a $K$-dimensional quantum
system, including its entanglement with a reference. Maximize
$x=\log_D K$, allowing a choice of $D\ge2$.

For example require recovery after any one loss and also
after losing **any two of the first three** sites, with
$n\ge4$. Then
$$
                       x_{\max}=n-4+\frac23 .
$$
One lost pair and a disjoint singleton give only $x\le n-3$.
This gap already needs a different converse. We give a formula
for every family of matroid bases. No representation of the
matroid over any field is required.

## The formula

If $a+b\ge n$, a $b$-set and its complement are correctable,
so $x=0$. Otherwise write
$$
                  \delta=b-a,\qquad s=n-b-a>0 .
$$
For each pool $H$ of sites put
$$
 r(H)=\max_{A\in\mathcal B}|H\setminus A|,\qquad
 t(H)=|H|-2r(H).
$$
Thus every allowed large loss contains at least $|H|-r(H)$
of these sites. When $\mathcal B$ is the set of bases of a
matroid $M$, $r$ is the rank function of its dual $N$.

For every $H$ with $t(H)\ge0$ mark the point
$$
                   (t(H),\,\min(r(H),s)).
$$
Include the origin. In their convex hull take
$$
        u_*=\max\{u:(u,v)\text{ belongs to the hull for some }
                                v\le 2(\delta-u)\}.                 \tag{1}
$$

**Theorem.** A rate $n-2b+u_*$ is attainable. For matroid
bases this is the maximum, even among arbitrary quantum codes.
The construction uses qubit stabilizer codes with the same
number of qubits per site. At most two marked points are needed.
For every fixed alphabet the same value is the capacity in
symbols per use if the same lost set applies throughout a block.
Allowing error tending to zero gives the same answer.
See [coherent information](#coherent-information-and-approximate-recovery).

The lower bound works for every nonempty family. The point
from the full set when $2b>n$ ensures $n-2b+u_*\ge0$.
The [general intersecting-family criterion](MARGINALS.md#when-can-one-store-strictly-more)
can give a strict improvement over this bound outside matroids.
For example take the seven three-point lines of the Fano plane.
Here $a=2$. No pool has $t>0$, since the average intersection with a line
is $3|H|/7$. Yet the rate is [exactly $1+2/3$](#the-seven-fano-lines).

### One extra layer

When $a=b-1$ and $2b\le n$, put
$$
     T=\max_H t(H),\qquad
     z=\max\left(\frac{T}{n-2b+1},\
                 \max_{H:t(H)>0}\frac{t(H)}{r(H)}\right).
$$
A missing maximum in the second slot contributes zero.
A positive numerator over zero gives infinity. Then
$$
                  u_*=\frac{2z}{1+2z},
$$
with value one at infinity. Indeed the steepest ratio $u/v$
is $z$, and each positive first coordinate is an integer at
least one. Its segment from the origin reaches the line
$2u+v=2$. For the three pairs of a triangle $T=1$ and $z=1$.
When a common site occurs in every allowed large loss the
gain is one. When the bases include a disjoint pair it is zero.

### Group quotas and unrestricted smaller sizes

Partition the sites into classes of sizes $h_i$ and require
recovery for all $b$-sets taking **at least** $l_i$ sites
from class $i$, in addition to the $a$-sets. Assume
$0\le l_i\le h_i$ and $\sum l_i\le b$. The complementary sets
are bases of the partition matroid with bounds $h_i-l_i$
truncated to rank $n-b$. For classes $C_i$,
$$
 r(H)=\min\left(n-b,\sum_i\min(|H\cap C_i|,h_i-l_i)\right).
$$
For the hull it suffices to take
prefixes of the classes with $2l_i>h_i$, sorted by decreasing
$h_i/(h_i-l_i)$, with ties in any order. Include the empty prefix, and the full set if $n<2b$.
This also covers
exact quotas when $\sum l_i=b$. For a single class of interest
of size $h$ with minimum $l>h/2$, taking $a=b-1$, $n\ge2b$,
gives
$$
        u_*=\frac{2(2l-h)}{2(2l-h)+\min(h-l,n-2b+1)} .
$$

At the opposite extreme, when $a=0$, every point has
$2t(H)+\min(r(H),s)\le2b$ because $t(H)+r(H)\le b$.
The gain is $T$. For bases this says
$$
                 x_{\max}=n-\max_{A,B\in\mathcal B}|A\cup B|.
$$
The rank formula for the maximum union follows from matroid
union, or from the proof below.

## The construction

We use the [paired subspace lemma](MARGINALS.md#a-pair-of-linear-codes).
It is convenient to record its coding consequence. Let every
site have $L$ coordinates over a field of size $q$, so
$D=q^L$, and add a reference of $Lx$ coordinates with
$x=n-2b+u>0$. Take $L$ sufficiently divisible. On the physical
sites choose two orthogonal linear spaces $E,E'$ such that
their dimensions supported on $S$ both equal $L e(S)/2$ for
every physical $S$. Suppose $0\le u\le\delta$ and
$e([n])\le 2b-u=n-x$. The same dimensions hold on $RS$,
obtained by adjoining the reference. Since $x>0$ the
dimension hypothesis of the lemma holds.

Use the pure state of that lemma over a sufficiently large
field of characteristic two. By the [entropy calculation](MARGINALS.md#from-the-codes-to-a-state),
in base $D$ the entropy deficits
from maximal mixing on $S$ and $RS$ are
$$
 \begin{aligned}
  &\max(e(S),\,2|S|-n-x+e(S^c)),\\
  &\max(e(S),\,2|S|-n+x+e(S^c)).
 \end{aligned}                                                     \tag{2}
$$
Complements here and below are physical. For $u\le\delta$
the reference is uniform since $e([n])\le 2b-u$.
Thus the state gives a code. For any code with a pure
encoding and a uniform reference, a physical set $S$ is
correctable if and only if $\rho_{RS}=\rho_R\otimes\rho_S$,
equivalently the two deficits agree. The [erasure criterion](MARGINALS.md#erasure-patterns)
uses only orthonormality of the encoding and holds for all
dimensions and all sizes of $S$. Since
$x>0$, this is equivalent to
$$
               e(S)-e(S^c)\ge 2(|S|-b)+u.                         \tag{3}
$$

It suffices to give one function $e_H$ per marked point
$(t,v)$ that guarantees
$$
 \begin{array}{ll}
    e_H(A)-e_H(A^c)\ge t        & (A\in\mathcal B),\\
    e_H(C^c)-e_H(C)\le t+v      & (|C|=a).
 \end{array}                                                       \tag{4}
$$
Let $H_0$ maximize $t$ with value $T$. For $r(H)>s$ and
$t(H)>0$, scaling the point of $H_0$ by $t(H)/T$ gives
the same first coordinate and second coordinate at most
$s$. For $t(H)=0$ use the origin. Thus we may solve (1)
with just the pools of rank at most $s$, the pool $H_0$,
and the origin. We will use a pool of rank greater than
$s$ only if $t=T$.

Write $h=|H|$, $r=r(H)$, $l=h-r$, $k=b-l$, $w=n-b-r$.
All are nonnegative and $t=l-r$. Write $i=|S\cap H|$,
$j=|S\setminus H|$, and $y_+=\max(y,0)$.
Use
$$
     e_H(S)=(i-r)_+ + {\bf1}_{r>s}(j-w)_+ .                        \tag{5}
$$
For the origin use zero. When $i\ge l$ and $i+j=b$ the
inside contribution to the difference in (4) is $i-r$.
The outside contribution when present is at least $-(k-j)$,
so the first bound follows. For $i+j=a$ the inside contribution
in the other direction is at most $l=t+r$. This suffices
for $r\le s$. If $r>s$, the reverse difference is
$$
             (l-i)_+-(i-r)_++(k-j)_+-(j-w)_+.
$$
For $j\ge k$ and $i<l$ it is at most
$l-i-(a-i-w)_+\le l-a+w=t+s$.
For $j\ge k$ and $i\ge l$ it is nonpositive.
For $j<k$ it is at most $l-i+k-j=\delta$, using
$(l-i)_+-(i-r)_+\le l-i$ also when $i>l$.
Here $t=T\ge2b-n$ by using the full set, so
$\delta\le t+s$. This proves (4).

Each term $(i-r)_+$ is the dimension supported on the specified
$i$ sites in a length-$h$ code of dimension $h-r$ obtained by
evaluating polynomials of degree below $h-r$ at distinct
points. A supported polynomial vanishes at the other $h-i$
points. Use the same construction on the complement for
$(j-w)_+$. Together they use at most one coordinate per
site, with total dimension at most $l+k=b$.

Take a rational maximizing mixture of the points in (1).
One can use at most two by linear programming with one
inequality and one normalization. A point of coefficient
$\alpha$ gets $\alpha L/2$ disjoint copies in $E$, and just
as many on separate coordinates in $E'$. Thus $e$ is the
corresponding mixture in (5), with $e([n])\le b\le2b-u$.
Inequalities (4) give (3)
simultaneously for the required sets. There is no requirement
that any one constituent alone should correct the losses.
The subspaces are combined **before** the extension in (2).
If the answer is zero, a one-dimensional code suffices.
The coefficients are either integral or given by intersecting
a segment with $2u+v=2\delta$. They have a common denominator
at most $2b$ since $2t+v\le2b$ on every point. Taking $L$
twice this denominator suffices, and $q=2^{n+3}$ suffices
in the extension lemma. This uses at most $4b(n+3)$ qubits
per site.

## A converse from entropy

For a code with a uniform reference $R$, let
$f(S)=|S|-S_D(\rho_S)$ denote the entropy deficit in base
$D$ on a physical set. Write $x=n-2b+u$. Subadditivity and
strong subadditivity say that $f$ is nondecreasing and
supermodular. In particular gains increase when the same
sites are added to a larger set. For a correctable $S$,
purity and independence give
$$
          f(S)-f(S^c)=2|S|+x-n.                                  \tag{6}
$$
For disjoint $X,Y,Z$ we also have
$$
 f(XY)-f(X)+f(ZY)-f(Z)\le2|Y|,                                   \tag{7}
$$
using concatenation for disjoint union. This is weak
monotonicity of entropy, obtained by purifying and applying
strong subadditivity to the two complementary conditional
entropies. In detail $S_D(Y|Z)=-S_D(Y|XP)$ for purifier $P$
of $XYZ$, and $S_D(Y|X)\ge S_D(Y|XP)$.

For $A\in\mathcal B$ and $Q\subseteq A^c$ with $|Q|\le s$,
extend $Q$ to size $s$, giving $U\supseteq A$ of size $n-a$.
Subtract (6) for $A$ from its reversed form for $U^c$.
Since $U^c\subseteq A^c$ we have
$$
 \begin{aligned}
 f(AQ)-f(A)&\le f(U)-f(A)\\
           &=2(\delta-u)+f(U^c)-f(A^c)\le2(\delta-u).
 \end{aligned}
$$
Consequently
$$
      f(XQ)-f(X)\le2(\delta-u)                                   \tag{8}
$$
whenever $|Q|\le s$ and some large allowed loss contains $X$
and avoids $Q$. The case $Q=\varnothing$ gives $u\le\delta$.

## Decomposing the matroid

Assume the allowed large losses are the bases of $M$, and
let $N$ be its dual. We describe the parts of the principal
partition of $N$ that we need. Take all loops first, as a
single part if present. Among remaining nonempty sets take
the largest maximizer of size divided by rank. It exists
since submodularity of rank makes the maximizers closed
under union. Such a set contains its closure, so contracting
it creates no new loops. If the ratio is at most two stop. Otherwise take
that set as the next part, contract it, and repeat. Use
$H_i$ for the parts of size $h_i$ and rank $r_i$ in their
respective minors, including the loop part with $r_i=0$.
Write
$$
           l_i=h_i-r_i,\qquad t_i=h_i-2r_i>0 .
$$
The densities $h_i/r_i$ strictly decrease. Indeed the union of a
chosen part with any set of at least as high a density after
contraction would contradict the choice, by the rank formula
for contraction. The restriction to each part is uniformly
dense, so every subset $Y$ there has rank at least
$|Y|r_i/h_i$. Write $O$ for the sites left when the procedure
stops. In its minor each subset has rank at least half its
size.

A union of bases from the successive minors is a basis.
This follows by induction using restriction and contraction.
Thus for an allowed $A$ we are free to use, in each part,
the complement of any such basis. In $O$ choose two disjoint
options $J,J'$ for these complements. To see existence, the
remaining minor of $N$ can be partitioned into two independent
sets by the [matroid partition theorem](https://doi.org/10.6028/jres.069B.004).
Extend each to a basis. This also follows from the cyclic
interval theorem below with weight one and two positions.

The prefixes $P_j=\bigcup_{i\le j}H_i$ have ranks
$\sum_{i\le j}r_i$. For any $H$, the sum of the minor
ranks of its separate portions is at most $r(H)$, by
submodularity. In particular $t(H)\le\sum_i t_i$ and equality
holds at the full prefix. Taking bases on the parts with
the two complementary options on $O$ and disjoint bases
on each dense part (available from the next construction)
gives two losses intersecting in exactly
$\sum_i t_i$ sites. No pair can have smaller intersection,
by the definition of $t(H)$.

### Windows with ties

For $r_i>0$ put $g_i=\gcd(h_i,r_i)$. There is a cyclic list
of $h_i/g_i$ blocks of $g_i$ sites each on which any $r_i/g_i$
successive blocks form a basis of the corresponding minor.
Use [van den Heuvel and Thomassé, Theorem 2.1](https://arxiv.org/pdf/0912.2929#page=5)
with $h_i/g_i$ cyclic positions and constant interval length
$r_i/g_i$. Its rank condition follows from uniform density.
Each position is covered by an independent set. Its mean
coverage is $r_i$, so all coverages equal $r_i$. Comparing
neighbours, the counts of interval starts agree at distance
$r_i/g_i$. Coprimality makes each count $g_i$. Use the groups
starting together as blocks. For the loop part take a single
block of size $h_i$. We do not need to order sites within
blocks to make arbitrary windows of $r_i$ sites into bases.

In each part choose an independent uniform starting position.
Use nested windows, in whole blocks, of sizes
$r_i,l_i$ from that start, calling them $B_i,A_i$.
Thus $B_i$ is a basis, $A_i$ a complement of a basis,
and $Y_i=A_i\setminus B_i$ has size $t_i$. There is a
second pair
$$
       B_i'=H_i\setminus A_i,\qquad A_i'=H_i\setminus B_i .
$$
This is the same nested-window experiment read backwards
from a shifted starting position, with the same $Y_i$.
Both $A=J\cup\bigcup A_i$ and $A'=J'\cup\bigcup A'_i$
are allowed losses. Write $B=J\cup\bigcup B_i$ and
$B'=J'\cup\bigcup B'_i$. Then $B\subseteq(A')^c$ and
$B'\subseteq A^c$, so (6) gives
$$
      f(A)-f(B)+f(A')-f(B')\ge 2u.                               \tag{9}
$$

### A price for each part

Go from $B$ to $A$ by adding the sets $Y_i$ in order. Let
$\lambda_i^+$ be the expected gain in $f$ at step $i$ divided
by $t_i$. Go from $B'$ to $A'$ in reverse order, obtaining
$\lambda_i^-$. In the coupled choices the sets before the
two additions of $Y_i$ are disjoint. By (7) and (9),
$$
   \lambda_i=\tfrac12(\lambda_i^++\lambda_i^-)\in[0,1],
        \qquad \sum_i t_i\lambda_i\ge u.                          \tag{10}
$$

**Key estimate.** For all integers $0\le q_i\le r_i$ with
$\sum_i q_i\le s$,
$$
                  \sum_i q_i\lambda_i\le2(\delta-u).              \tag{11}
$$

First consider the forward path alone. With all other parts
fixed at their stage just before step $i$, the expected value
of $f$ on a window in this part is convex in its number
of blocks. Indeed the last increment of a window is no
smaller than the last increment after deleting its first
block, by supermodularity. The shifted start is still uniform.
Thus the expected last block increment ending at $A_i$ is at
least $g_i\lambda_i^+$ after averaging over the other parts.
Further block increments are at least as large.

Write $q_i=p_i g_i+z_i$ with $0\le z_i<g_i$. Use $P_i^+$
for the $p_i$ blocks just **after** $A_i$. Remove a uniformly
chosen $z_i$-subset $Z_i$ of its final block. Write $P^+$
and $Z$ for their respective unions. Then
$$
       f(A\cup P^+)-f(A\setminus Z)\le 2(\delta-u).               \tag{12}
$$
Indeed $Z_i\cup P_i^+$ is contained in at most $r_i/g_i$
successive blocks, hence is independent in the minor of
$N$. Its complement therefore spans the dual of that
minor. The set $A_i\setminus Z_i$ is independent in this
dual. Extend it to a basis within that complement. Doing
this in each part and retaining $J$ gives an allowed loss
containing $A\setminus Z$ and avoiding $Z\cup P^+$. Now use
(8). This is the step that permits $q_i$ to split a block.

For a lower bound on the expected left side, add back the
$Z_i$ in the original order, then add the whole blocks of
$P^+$. When $Z_i$ is put back the earlier parts are full
$A_j$ and the later ones still contain $B_j$, since the last
block is in $Y_j$. The gain is at least the corresponding
gain with the other parts at their original step-$i$ values.
Removing a uniform $z_i$-subset of the last block loses on
average at least $z_i/g_i$ times the full last-block gain.
Indeed the average increments of a random ordering within
one block are nondecreasing by supermodularity. Thus restoring
$Z_i$ gains at least $z_i\lambda_i^+$ in expectation.
All the whole blocks are added with the other parts already
containing their step-$i$ sets. They contribute at least
$p_i g_i\lambda_i^+$ by the window inequality. This proves
(11) for $\lambda^+$, and the reversed argument proves it
for $\lambda^-$. Average.

### Back to the hull

Suppose $u>0$. The largest left side in (11) is the sum
of the $s$ largest entries in the list containing $r_i$
copies of $\lambda_i$ for each part, padded with zeros.
Sort the list decreasingly, cut it again into lengths
$r_i$ in the original order, and average each group to give
$\mu_i$. Use the unpadded list for this operation. For a loop
part set $\mu_i=1$. Averaging cannot increase the sum of
the largest $s$ entries. The quantity $\sum_i t_i\mu_i$
cannot decrease since each distinct group had reward
$t_i/r_i$ per copy and these rewards are in decreasing order.
This is the rearrangement inequality followed by averaging
within equal rewards.

The $\mu_i$ decrease weakly. With a final value zero appended,
give weight $\mu_i-\mu_{i+1}$ to prefix $P_i$ and the
remaining weight to the origin. The first coordinate of the
mixture is $\sum t_i\mu_i\ge u$. The second is the sum of
the largest $s$ entries after averaging, at most $2(\delta-u)$.
Scale this point towards the origin to have first coordinate
$u$. It satisfies (1), proving the upper bound. The argument
uses only prefix points, which proves the stated reduction
for quotas as well. In a truncated partition matroid the
density maximum is obtained either at a densest class
before truncation or on the entire remaining set. This follows
from the rank formula, the sum of the class ranks capped by
the remaining total rank. The same description holds after
contracting a prefix of whole classes. Whenever the full
remaining set wins with density greater than two, the full
original set has density greater than two, hence $n<2b$.

### How many losses are really needed?

Let $P_i$ be the dense prefixes for $N$. The conclusion
still holds with the same rate for **any** family $\mathcal F$
lying between
$$
 \mathcal B\ \subseteq\ \mathcal F\
 \subseteq\ \{A:|A|=b,\quad |P_i\setminus A|\le r(P_i)
                                      \text{ for every }i\}.
$$
The converse uses only the original bases. The construction
needs only the quotas on the prefixes. These two bounds also
show that the number of relevant points in (1) is at most
$n+1$ for a matroid. The principal partition plays the same
role as in [Soto's decomposition](https://arxiv.org/abs/1007.2152).
This extension of the theorem was suggested during review.

## Coherent information and approximate recovery

Write $\mathcal L$ for the required erasures (all $a$-sets
and the specified $b$-sets). For a joint input state $\rho$
write
$$
         I_S(\rho)=S_D(\rho_{S^c})-S_D(\rho_S).
$$
This is the [coherent information](https://arxiv.org/abs/quant-ph/9604022)
of the channel retaining $S^c$. For the families where the
upper bound applies let $x_*$ denote the optimal rate. We have
$$
       \min_{S\in\mathcal L}\sum_j p_j I_S(\rho_j)\le x_*          \tag{13}
$$
for any probability mixture of states and **any** $D$.
Indeed the proof uses only the lower inequality in (6),
with $x$ replaced by the left side of (13) and $f$ by the
averaged deficit. The equality sign in the displayed
calculation before (8) becomes an upper bound.
For $a+b\ge n$ use a required $b$-set and its complement,
enlarging the latter to an $a$-set. Coherent information
cannot increase as the loss grows, by (7). A set and its
complement have opposite scores.

Equality in (13) is possible with an ensemble of **classical
linear distributions** over any field of size at least $n$.
For each selected point take the uniform law on the dual of
the evaluation space giving (5), with unconstrained positions
uniform. Its entropy deficit is precisely $e_H$, by the rank
of the corresponding projection. For the origin use independent
uniform sites. The mixture in (4) gives (13) with equality.
Here mixture means averaging the scores, with the same weights
for every $S$. By taking tensor products with the indicated
multiplicities one obtains a single diagonal state at a larger
alphabet. For zero capacity use any constant input.

Consider even a general encoding channel on half a maximally
entangled state of dimension $K$, producing a joint state
of $R$ and the physical sites. Take any decomposition of
this state into pure states with weights $p_j$, and let
$\rho_j$ be their physical marginals. By concavity of
conditional entropy and data processing, for every required
loss and decoder output $O$,
$$
     \sum_j p_j I_S(\rho_j)\ge -S_D(R|S^c)\ge -S_D(R|O).
$$
Suppose the overlap of $RO$ with the original pair is at
least $1-\epsilon$ for every required loss, $0\le\epsilon\le1/2$.
Average $RO$ over conjugations by $U\otimes\bar U$, where
$U$ ranges over the $K^2$ shift and phase operators.
This preserves overlap, makes $O$ uniform and can only
increase conditional entropy. The entropy of the average
is at most $h_D(\epsilon)+2\epsilon\log_D K$ by dephasing
in a basis containing the target vector. Here $h_D$ is
binary entropy in base $D$ (the case $K=1$ is immediate).
Consequently (13) gives
$$
            (1-2\epsilon)\log_D K\le x_*+h_D(\epsilon).            \tag{14}
$$
This proves the exact upper bound for mixed encoders too.

Fix a carrier dimension $D_0$ and let each site hold $m$
carriers for $D=D_0^m$. The lost set is the same throughout
the block, known to the receiver. Then $\log_D K$ is the
rate per use in base $D_0$. Taking $\epsilon\to0$ leaves
the bound unchanged. Conversely, for each prime $p$ dividing
$D_0$, the construction works with $q=p^{n+3}$, using the
same $L$ at every prime. Tensor with multiplicities according
to the factorization of $D_0$. Thus $m=L(n+3)$ attains the
bound **exactly**, and one may repeat the code and leave a
bounded final remainder idle. This gives the capacity in this
[compound channel](https://arxiv.org/abs/0808.1007) model
directly. There is no claim about losses allowed to change
at each use.

## Beyond matroids

### A short obstruction to high rate

Suppose $a=b-1$, $2b\le n$. Take $m\ge2$ allowed $b$-sets
$A_1,\ldots,A_m$ with empty common intersection, such that
every two have union of size at most $n-b+1$. Then the gain
over $n-2b$ satisfies
$$
                    u\le\frac{2(m-2)}{2m-3}.                     \tag{15}
$$
To see this, put a set of minimum deficit last. Start with
$A_1$ and intersect successively with $A_2,\ldots,A_{m-1}$.
Each step loses at most $2(1-u)$ in deficit by (8), taking
$X$ to be the new intersection and $Q$ the sites just removed.
Indeed $A_j$ contains $X$ and avoids $Q$, whose size is at
most $n-2b+1$. The final intersection lies in $A_m^c$.
By minimality and (6) the total drop is at least $u$.
This argument works also with the one-sided bounds of (13).

If the entire large family consists of these $m$ sets
and every proper subfamily has a common site, (15) is sharp.
For each $j$ choose a site common to the others and thus
outside $A_j$. These $m$ distinct sites form a pool with
$r=1$ and $t=m-2$. The corresponding point and the origin
attain (15). Even the pairwise union condition may be
dropped here when $n\ge3b-2$ and $m\ge3$, since then every
two members intersect.

### The seven Fano lines

Take the seven nonzero vectors of $\mathbb F_2^3$ as sites,
and any nonempty selection of the triples $\{x,y,x+y\}$ of
distinct sites as the allowed large losses. Require all
pairs as well. A common point gives rate two by (1) and
(8). If there is no common point, take two of the lines
and a third avoiding their intersection. The three lines
meet pairwise in different sites, and each pair has union
of size five. Equation (15) gives rate at most $5/3$.

For equality, take $L=3$ and five field coordinates at
the reference. Each physical site uses one coordinate per
line through it, including the unselected lines. Use (2)
and (3), giving $E$ one row per selected line, with ones
on its three assigned coordinates. Use precisely the same
coordinates in $E'$ with three nonzero coefficients summing
to zero. Such coefficients exist over every sufficiently
large field. The two spaces are orthogonal and different
lines have disjoint assigned coordinates. Thus
$$
            e(S)=\tfrac23\#\{\text{selected lines in }S\}.
$$
Here $u=2/3$ and $e([7])\le14/3<16/3=2b-u$.
Every pair is disjoint from exactly two lines of the full
plane, since three lines pass through each point and one
through both. Each selected triple contains one line and is
disjoint from none. Inequality (3) therefore holds for all
the required losses. On an unselected triple the left side
is nonpositive. Every four-set contains at most one line,
since the union of two has five sites, so (3) fails for
all four-sets too. Thus we attain even the exact pattern.
For the full plane the pair requirement is automatic,
as each pair lies on a line.

This is a different choice of losses from the arithmetic
problem of [Song and Cao](https://arxiv.org/abs/2610.18905)
on seven sites. Their requirement includes larger erasures.

## Scope and comparisons

The two elementary bounds on $f$ are the entropy method
behind the [quantum Singleton bound](https://arxiv.org/abs/2010.07902).
The matroid specifies only the large erasures that **must**
be correctable. Additional sets may be correctable. For
$a=b-1$ and $n>2b$ one may also ask for the **exact**
pattern of correctable sets with nothing larger. The supremum
is unchanged. Tensor increasingly many copies of a maximizing
code with a single copy having exactly the desired pattern,
available by [the arbitrary layer construction](MARGINALS.md#any-selection-of-erasures-at-the-boundary).
Correctability of a product is the intersection, by tracing
out either factor in the reference test. The supremum need
not be attained, as explained below.

### Attaining the upper limit with prescribed failures

Let $a=b-1$, $n\ge2b$. Form a graph on the required
$b$-sets by joining two if their union has at most $n-b+1$
sites. Suppose it is connected, as holds for matroid bases
by basis exchange. Put $C=\bigcap_{A\in\mathcal B} A$.

**Theorem.** There is a code at rate $n-2b+1$ whose
correctable sets are exactly the required $b$-sets and all
smaller sets if and only if $|C|\ge2$ or $\mathcal B$ is
the full family of $b$-sets containing one specified site.
Whenever $C$ is nonempty this rate is the supremum, even
at $n=2b$.

For a subspace code at this rate, (8) has right side zero.
For every large loss $A$ the calculation before (8) gives
$f(B)=f(A^c)$ for every $(b-1)$-set $B\subseteq A^c$.
Equality in subadditivity and the entropy bound gives a
product of the marginal on $B$ with a uniform factor on
the rest. Since each site of $A^c$ can be omitted, $A^c$
is uniform and $f(A)=1$. For adjacent $A,A'$ apply (8)
with $X=A\cap A'$, $Q=A\setminus A'$ and large loss
$A'$ to get $f(A\cap A')=1$. Thus each reduction on $A$
or $A'$ equals the reduction on the intersection tensored
with a uniform factor. Their sites that fail to split off
individually are identical. This nonempty set is common
to all vertices by connectivity, so lies in $C$. If $C$
is a singleton then $f(C)=1$. The site is pure and
independent of the rest including the reference. Recovery
from each smaller loss implies recovery when this site is
also lost.

For a general channel encoder, every vector in the support
of the joint state of reference and sites can occur after
normalization with positive weight in a pure decomposition.
Subtract a sufficiently small multiple of its projection.
Each decoder must produce the pure target pair on every
such vector, since it does so on the mixture. Thus each
vector has uniform reference and gives a subspace code.
When $C$ is a singleton every vector in the support is a
product across that site and the rest. A linear space of
product vectors has a fixed factor on one side. Otherwise
take two products independent on both sides. Their sum
would have Schmidt rank two. More explicitly if two first
factors are independent, their second factors must be
proportional and comparison with both forces the same
for every other product. The mixed state is therefore also
a product across the site, so the missing marginal of that
site can be supplied locally.

For sufficiency let $C\ne\varnothing$ and let $\mathcal F$
be the unlisted $b$-sets containing $C$. Take
$$
 e(S)=(1-\eta){\bf1}_{C\subseteq S}
          +\theta\sum_{F\in\mathcal F}{\bf1}_{F^c\subseteq S},
 \qquad u=1-\eta .
$$
Take $\eta=0$ for $|C|\ge2$ or $\mathcal F=\varnothing$.
Otherwise use any rational $0<\eta<1/2$. Choose rational
$\theta>0$ with $\theta|\mathcal F|<1/2$ and at most $\eta$
when $\eta>0$. The first support and all others are on
disjoint groups of sites. Their coefficients times $L/2$
therefore fit as multiplicities on distinct coordinates
for sufficiently divisible $L$, with two copies. Also
$e([n])\le2b-u$ (if $b=1$ the list is empty).

For any $b$-set containing $C$, $e(S)=1-\eta$ and
$e(S^c)=\theta$ precisely when $S\in\mathcal F$, zero
otherwise. A $b$-set missing part of $C$ has $e(S)<1/2$.
For a $(b-1)$-set we have $e(S^c)\le1$ when $\eta>0$.
This still holds at $\eta=0$, since when $|C|\ge2$ a
$(b-1)$-set disjoint from $C$ fits in no $b$-set containing
$C$. Every larger loss of size at least $b+1$ fails since
$e([n])<3/2$. Apply (3). Thus if only the pairs $12,13$
are listed and every singleton must be recoverable, the
supremum for this exact profile on $n\ge4$ sites has no
maximizer.

This leaves the optimal rate for arbitrary nonmatroid
families open. The manuscript is `matroid-erasures.tex`.
Run `./check.sh matroid_erasures`. The check enumerates
every labelled matroid through five sites. For one example
per isomorphism class and threshold it independently tests
whether monotonicity, supermodularity, (6) and (7) allow a
larger answer. It checks actual linear extensions for the
triangle, a mixture of two positive points, a half-size
loss and a majority loss. It also verifies (3) for the construction
with prescribed failures on all $6\,211$ nonempty uniform
families with a common site through $n=6$, $2b\le n$.
It tests the incidence formula on all 92
nonconcurrent selections of Fano lines and actual matrices
on selected examples. These finite tests supplement
the written proof.
