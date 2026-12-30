# How many balls cover the unit sphere?

The [test for pooling](POOLING.md#the-metric-test) asks whether a
single relay can approach several triangle equalities at once.
In a normed space the same question asks how many balls it takes
to cover the unit sphere. It has a sharp quantitative answer.

Let $X$ be a nonzero real Banach space with unit ball $B$ and
sphere $S$. Define the least radius, as an infimum, by

$$
 T_m(X)=\inf_{v_1,\ldots,v_m\in S}\sup_{z\in S}
                  \min_{1\le i\le m}\|v_i+z\|.
$$

Centres $-v_i$ must be on the sphere. Balls are closed and centres
may repeat. The infimum over all $m$ is
[Whitley's thickness](https://doi.org/10.4153/CJM-1968-041-1).
We keep track of the number of balls. A [related problem](BIT-COST.md)
asks whether every sufficiently long list of centres contains a
sublist of a prescribed size still requiring radius two. This
controls the cost of serving individual readers in bits.

**Covering theorem.** If $2\le k<m$ and $T_k=2$, write
$r=\lfloor k/2\rfloor$. Then

$$
          T_m\ge 1+\frac{\max(2k-m,r)}{m}.
$$

For each $k$ one separable space attains equality for *every*
$m>k$, with an actual cover. Each individual bound, and any finite
list, is sharp among equivalent norms on $\ell_1$. Thus for
$1<\rho<2$ the least possible number of balls of radius $\rho$
in this class is

$$
       \max\left(\left\lceil\frac{2k}{\rho}\right\rceil,
                  \left\lceil\frac{r}{\rho-1}\right\rceil\right).
$$

For example, if two balls require radius two, three require at
least $4/3$ and four at least $5/4$. When $k=6$, the lower bound
is $12/m$ through $m=9$ starting at $m=6$, and $1+3/m$ thereafter.
The limit is one, the minimum thickness in infinite dimension.
Indeed norming functionals of any finite list of centres have a
common unit vector in their kernels, at distance at least one
from each centre. The case $k=1$ is different since $T_1=2$
always and $T_2(\mathbb R)=0$.

The two terms come from using $k$ directions separately and in
opposite pairs. Controlling averages is easy. The issue is to
make every distance large **on the same vector**.

## A minimax identity for dual slices

Use weak-star slices of the dual ball
$S_i=S(v_i,\eta_i)=\{f\in B_{X^*}:f(v_i)>1-\eta_i\}$,
where $\|v_i\|=1$ and $0<\eta_i<1$. Write
$h_i(z)=\sup_{f\in S_i} f(z)$. For nonnegative weights $a_i$
let $R_X(a)$ and $D_X(a)$ be respectively the infima over
choices of slices of

$$
      \sup\{\|f\|: f\in\sum_i a_i S_i\},\qquad
                     \operatorname{diam}\left(\sum_i a_i S_i\right).
$$

These are Minkowski sums with independent choices from each
slice. The radius is measured from zero. The two infima are
respectively 1- and 2-Lipschitz in the $\ell_1$ distance on
weights. For fixed slices the displayed supremum equals
$\sup_{z\in B}\sum_i a_i h_i(z)$.

**Minimax.** For every nonempty compact convex set $A$ of
nonnegative weight vectors in $\mathbb R^m$,

$$
       \inf_{S_1,\ldots,S_m}\ \sup_{z\in B}\ \min_{a\in A}
               \sum_i a_i h_i(z)=\min_{a\in A}R_X(a).
$$

The upper bound follows by fixing a weight vector. For the other
direction we need a refinement. Given $S(v,\eta)$ and $\epsilon>0$,
choose $t,\delta>0$ with $2t+\delta<\eta$ and
$\delta<t\epsilon/2$. For any $z\in B$ put

$$
 b=\max\{-1,\ \sup_{f\in S(v,\delta)} f(z)-\epsilon/2\}.
$$

The dual-ball condition $g(v+tz)>1-\delta+tb$ defines a nonempty
slice after normalization. The threshold is positive and
$\sup_{S(v,\delta)}f(z)>-1$ by scaling a norming functional of $v$.
This new slice lies inside $S(v,\eta)$ and forces
$g(z)>b-\delta/t$. The inner width $\delta$ was chosen before $z$.

Take a finite $\epsilon$-net of $A$ in $\ell_1$ and put
$d=\min_A R_X$, $M=1+\max_A\sum_i a_i$. Start with arbitrary
slices. For each net weight in turn take the inner slices and
choose $z$ with weighted support above $d-\epsilon$ there.
Refine each current slice as just proved. Every choice of
functionals from the new slices has weighted evaluation above
$d-M\epsilon$ on this $z$. Earlier inequalities persist.
Choose one $f_i$ from each final slice. The net gives
$\|\sum_i a_i f_i\|\ge d-(M+1)\epsilon$ for all $a\in A$.
Bilinear minimax on $A$ and the compact convex closure of
$\{(f_i(z))_i:z\in B\}$ gives

$$
     \sup_{z\in B}\min_{a\in A}\sum_i a_i f_i(z)
                       =\min_{a\in A}\left\|\sum_i a_i f_i\right\|.
$$

The original supports dominate these evaluations. Let
$\epsilon\downarrow0$. Applying bilinear minimax directly to
the original supports would have been unjustified, since those
functions are convex in $z$.

## The two sharp bounds

$T_k=2$ is equivalent to $\sup_{z\in B}\min_i h_i(z)=1$ for
every list of $k$ slices. Indeed a norming functional of
$v_i+z$ with $\|v_i+z\|>2-\epsilon$ evaluates above
$1-\epsilon$ on both summands. Conversely use slices of width
$\epsilon$ and normalize the common vector, increasing the
positive evaluations. The same condition is the
[metric test](POOLING.md#the-metric-test). Take radius one,
centre zero and sites $-v_i$ for necessity. For sufficiency
apply a norming functional as above to the direction
$(b-c)/\|b-c\|$ and to $z$, then rescale by $\|b-c\|$ and
the desired radius. Equal sites $c=b$ impose no direction.

Let $W=\sum_i a_i$ and $A_l$ be the sum of the largest $l$
weights or all weights if there are fewer. Under $T_k=2$,

$$
          R_X(a)\ge L=\max(2A_k-W,A_r),\qquad D_X(a)\ge2A_r.
$$

Make the $k$ largest summands evaluate near one and bound the
others by minus one. This gives $2A_k-W$. Then take both signs
of the $r$ heaviest slices, using repetitions if needed. Two
choices give opposite evaluations near one in absolute value.
Keep the remaining summands fixed. Their difference proves the
diameter estimate and hence the other radius bound.

Take $A$ to be the probability simplex in the minimax identity.
For $m>k$ its top $l$ weights sum to at least $l/m$ when $l\le m$.
Thus, on some vector, every support is at least
$\max(2k-m,r)/m$ up to arbitrary error. The bound is positive.
Use arbitrarily thin slices at the prescribed unit vectors and
normalize as above. This proves the covering inequality.

## Equality constructions

Delete zero weights. For the radius use $m$ scalars $s_i$ and
$m$ tails $x_i\in\ell_1$ with $u_i=\|x_i\|_1$ and
$\sum_i a_i s_i=0$. Take the norm

$$
        \max\left\{\max_i(|s_i|+u_i),\ \frac1L\sum_i a_i u_i\right\}.
$$

It is an equivalent norm on a space isomorphic to $\ell_1$.
Call $\pm s_i+u_i$ signed rows and the last expression the
weighted row. One can make the weighted row and any $k$ selected
signed rows equal to one on the ball.

* Let $A$ be the total weight at selected indices counted once.
  Those selected with both signs have weight $E\le A_r\le L$.
  Set all selected $u_i=1$ and the other $u_i=0$.
* If $A\le L$, fill tails up to total weight $L$, leaving
  scalars zero. Otherwise remove weight $A-L$ from the tails
  selected with just one sign. This is possible since $A-E\ge A-L$.
  Replace each removed amount by a scalar with that sign.
* The scalar imbalance has absolute value at most $A-L$.
  The unused indices have capacity $W-A\ge A-L$. Put a common
  scalar there to restore balance.

For any $k$ given unit vectors select one active row per vector.
Use the prescribed scalars and the tails $u_i e_n$, with $e_n$
the $n$th unit coordinate. Since
$\|x+u e_n\|_1\to\|x\|_1+u$ for $u\ge0$, all the chosen rows
on the sums tend to two.

To bound the slice radius, expose each positive row alone.
Take $s_i=t$ small and positive, $s_l=-a_i t/(W-a_i)$ elsewhere
and only tail $i$ nonzero of norm $1-t$. The weighted row is
strictly below one because $L\ge a_i$. For a single entry use
ordinary $\ell_1$. Whenever one row $P$ attains the norm alone
at $v$ with a uniform gap to the others, it stays active at
$v+d z$ for all $z\in B$ and some fixed $d>0$. Evaluating
there and using subadditivity yields
$h_{S(v,\eta)}(z)\le P(z)+\eta/d$. Summing these estimates
cancels the scalars and gives at most $L+W\eta/d$.

For the diameter drop the balance constraint and take $L=A_r$.
Set the tails at double signs to one and fill the rest up to
weight $L$. At single signs set $s_i=\pm(1-u_i)$, elsewhere
zero. The same argument gives $T_k=2$. Expose the positive
rows at the pure scalar vectors. On $z$ and $-z$ the scalar
terms cancel and the total weighted width is at most
$2A_r+2W\eta/d$.

**Actual covers.** Take the balanced block with all weights one,
$m>k$ and $L=\max(2k-m,r)$. For $v_i$ take $s_i=1-1/m$,
other scalars $-1/m$ and just one tail $x_i=e_1/m$.
For any ball vector $z$ some $s_i(z)+u_i(z)\le L/m$.
At $v_i+z$ the positive row there is at most $1+L/m$,
the negative one at most $2/m$, the other indices at most
$1+1/m$ and the weighted row at most $1+1/(mL)$.
Thus balls about $-v_i$ at the sharp radius cover the whole ball.

Take the $c_0$ sum over both kinds of blocks for positive rational
weight lists. Every unit vector attains its norm in a block. For
$k$ vectors group the choices by block and use witnesses there,
zero elsewhere. This preserves $T_k=2$. Both the covers and the
slice estimates persist on supporting their defining vectors in
one block. For the slice estimate use $d<1/2$. Continuity gives
both sharp weighted formulas for every real list.

## One equivalent norm on the sequence space

The two weighted formulas can hold with equality for *all* lists
under a single renorming of $\ell_1$ for each $k$.
Here is a family showing that even both entire functions $R_X,D_X$
together do not determine $T_m$.

Use the same countable list of blocks. In each use vectors
$b_i\in\ell_1$ in place of scalars and set $B_i=\sum_n b_i(n)$.
In the balanced blocks put
$s_i=B_i-\sum_l a_l B_l/W$,
$c_i=\max(a_i/W,1-a_i/W)$. Otherwise put $s_i=B_i$, $c_i=1$.
Take the ordinary $\ell_1$ sum of all coordinates plus one more
tail $y$. For $M\ge4k^2$, take the supremum of the earlier block
expressions and the extra term $P/M$, where

$$
      P=\|y\|_1+\sum_{\text{blocks}}\sum_i(c_i\|b_i\|_1+\|x_i\|_1).
$$

This is equivalent to the usual norm since $1/2\le c_i\le1$ and
$P$ dominates all the rows. To prove $T_k=2$ choose active rows
as before. Block expressions tend to zero, so each choice exists.
For each of at most $k$ chosen blocks the earlier construction
can use $\sum_i u_i\le2k$, by filling from the selected and $k$
heaviest indices. In the balanced version set $B_i=s_i-c$ where
$c$ is the common unused scalar or zero when there are no unused
indices. Thus $B$ vanishes off the selection and
$\sum_i|B_i|\le2k$. The free blocks satisfy the same bound.
Put the remaining budget into $y$ so that $P=M$. Use
$b_i=B_i e_n$, $x_i=u_i e_n$ and the same fresh coordinate in $y$.
Now even the extra term is asymptotically additive on the sums.

The positive rows are still exposed as before. In the balanced
case take only $B_i=tW/(W-a_i)$ nonzero and $t$ small. In the
free case take $B_i=1$ alone. The new term stays below one.
Thus the same sharp weighted estimates hold.

Yet on this space $X_M$, for $m>k$,

$$
                   T_m(X_M)=1+\max\{1/M,(2k-m)/m,r/m\}.
$$

Indeed every unit vector has $P\ge1$ and a unit vector supported
on $y=M e_n$ asymptotically increases $P$ by $M$. Conversely
the earlier equal-weight centres lift with $B_i=1$ alone and
$x_i=e_1/m$. As $c_i=1-1/m$, their $P$ is one. The extra term
on the sums is at most $1+1/M$.

## Timing from the same dual quantities

For [the scheduling problem](POOLING.md#keeping-only-a-few-dates)
put $K_j=D_{p,j}(1)$ for $j\ge1$, independent of $p$ by translation.
Use the probability simplex $\Delta_j$ with $j$ entries. Then

$$
 K_j=\sup_{S_0,\ldots,S_j}\inf_{z\in B}
         \frac{1-\min_{i>0}h_i(z)}{1+h_0(z)}
     =\min\{q\in[0,1]:R_X(q,\lambda)\ge1-q\
                              \text{ for every }\lambda\in\Delta_j\}.
$$

Here $c_0=p$ and the other $c_i$ are external excluded sites.
Choose a common width $\eta$ by shrinking the slices, which can
only raise the ratio. On $B$ each denominator is at least $\eta$
by scaling a norming functional. The infimum is at most one by
$z=0$. Write $b-c_i=R_i v_i$ with $v_i$ unit, arbitrary if
$R_i=0$. For a unit $z$ put
$\Delta_i(u)=\|R_i v_i+uz\|-R_i$. A relay at $b+uz$ is eligible
for $u\ge0$ when $u+\Delta_0(u)\le1$. Its loss is
$1-\Delta_0(u)-\min_{i>0}\Delta_i(u)$.

* For the upper bound take slices at $v_i$. Unless the bound is
  one we can use a unit $z$ with ratio near its infimum. A ratio
  below one decreases on scaling out. Solve $u+\Delta_0(u)=1$
  by continuity. Since $\Delta_i(u)\ge u h_i(z)-\eta R_i$,
  the loss is at most the ratio times $1+\eta R_0$, plus
  $\eta\max_i R_i$. Take $\eta$ to zero with the sites fixed.
* Conversely fix the slices and take $R_i>2/\eta^2$.
  For $u\le1/\eta$ any norming functional of $R_i v_i+uz$
  belongs to the slice, so $\Delta_i(u)\le u h_i(z)$.
  Put $a=\min_{i>0}h_i(z)$. The loss is at least
  $\max(u,1-u h_0(z))-ua$, bounded below by the smaller of
  one and the ratio by minimizing the two linear pieces.
  For $u>1/\eta$ use monotonicity of $u-\Delta_i(u)$. The
  loss is at least $(1-a)/\eta$, hence at least the ratio.
* At fixed slices the ratio infimum is at most $q$ exactly
  when $\sup_B(qh_0+\min_{i>0}h_i)\ge1-q$, since the denominator
  is bounded above and away from zero. Use the minimax identity
  for $\{q\}\times\Delta_j$.

In particular $K_j=0$ exactly when $T_j=2$. This gives $K_1=0$.
If $K_k=0$ for $k\ge2$, the sharp upper bound at $j>k$ is

$$
             K_j\le\min\left(\frac{j-k+1}{j},
                                 \frac{j+1-r}{2j}\right).
$$

Indeed write $L=\max(2k-j-1,r)$ and $q_*=(j+1-L)/(2j)$.
The weighted radius bound using the sender weight and the
largest $k-1$ or $r-1$ others gives
$R_X(q,\lambda)\ge q+(L-1)/j$, equal to $1-q$ at $q_*$.
On $X_M$ or the $c_0$ sum, $R_X(1,\ldots,1)=L$ at length $j+1$.
For $1/j\le q<q_*$ the Lipschitz bound gives
$R_X(q,1/j,\ldots,1/j)\le q+(L-1)/j<1-q$.
This interval is nonempty since $L\le j-2$. Thus both spaces
attain the largest timing losses for every $j>k$.

**Actual sites.** In the equal-weight block of length $j+1$,
use $v_i$ with scalar one at $i$, $-1/j$ elsewhere, all tails
zero. On $X_M$ lift with just $B_i=(j+1)/j$. Set $b=0$ and
$c_i=-3jv_i$ including $p=c_0$. For $0\le u\le j$ the indicated
positive row stays maximal, so $\Delta_i(u)=u(s_i+u_i)$
using the scalars and tail norms of $z$. Their sum is at most
$uL$. Since $\Delta_0(u)\le\min(u,1-u)$ for eligible relays,
the loss is at least $1-(uL+(j-1)\min(u,1-u))/j\ge q_*$.
For $u>j$, monotonicity gives loss at least
$j-\min_{i>0}\Delta_i(j)\ge j-L-1\ge1$.
Use $u=1/2$, all scalars zero and tail norms one at index zero,
$(L-1)/j$ elsewhere for equality.

## The entire range at fixed roughness

Write $2\alpha$ for the infimum of diameters of weak-star slices.
This is the [roughness of the norm](https://doi.org/10.1017/S0004972700004214).
Indeed at a unit $v$ the limit superior as $x\to0$, $x\ne0$, of
$(\|v+x\|+\|v-x\|-2)/\|x\|$ is bounded above by every slice
diameter at $v$, using norming functionals of $v\pm x$.
Conversely take two functionals within $t$ of the diameter of
$S(v,t^2)$ and a unit direction nearly norming their difference.
At step $t$ the quotient is at least that diameter minus $4t$.

For every $j\ge2$ and for $\sup_j K_j$,

$$
                    \frac{1-\alpha}{1+\alpha}\le K_j
                              \le\frac1{1+\alpha}.
$$

Vary just the first summand to get $R_X(q,\lambda)\ge q\alpha$.
For the other inequality take the first two slices identical
and the third their negative. Use weights
$(q,(1-q)/2,(1+q)/2)$ and pad by zeros. The sum is
$(1+q)(S-S)/2$, so $K_j\le q$ requires
$1-q\le(1+q)\alpha$.

**Every value $q$ in this interval occurs simultaneously for all
$j\ge2$** under a suitable equivalent norm on $\ell_1$.
At $\alpha=0$ use $\mathbb R\oplus_\infty\ell_1$. At $q=0$
use ordinary $\ell_1$. Otherwise take $a=(q,1/2,1/2)$,
$L=(1-q)/\alpha$, $\beta=(1-q)/(1+q)$. Then
$\max_i a_i\le L\le\sum a_i$ and $\beta\le\alpha$.
Use the balance constraint, add a tail $y$, and take
$0<\kappa<1$ sufficiently close to one that $a_i(1-\kappa)<\alpha L$.
Use the norm

$$
 \max\left\{\max_i(|s_i|+\alpha u_i),\
             \frac1L\sum_i a_i u_i,\
             \frac{\max_i|s_i|}{\kappa}+\alpha\|y\|_1,\ \|y\|_1\right\}.
$$

A perturbation by $d z$ of a slice direction, $2d<\eta$ and
$\|z\|\le1$, has its norming functional in the slice.
For the first row use a fresh unit coordinate in that tail.
For the weighted row take all three tails $(\beta/\alpha)e_n$,
and for the other two use $y=e_n$. Either sign increases the
chosen active row by at least $d\alpha$ in the limit. Thus every
slice diameter is at least $2\alpha$. The direction
$(\kappa,-q\kappa,-q\kappa)$ with all tails zero exposes just
one signed row of the third term, giving equality in the limit.

For a whole list use the three equal tails and $y=e_n$ at
once. Every active row gains at least $d\beta$ in the limit.
Hence $K_j\le(1-\beta)/(1+\beta)=q$. For the converse expose the
positive rows of the first term. At index $i$ take $s_i=t<\kappa$
close to $\kappa$, other scalars $-a_i t/(\sum_l a_l-a_i)$
and only tail $i$ nonzero of norm $(1-t)/\alpha$. The other
scalars have smaller absolute value since $0<q<1$.
Summing the support estimates cancels the scalars. Decreasing
the sender coefficient to $q'<q$ can increase the resulting
bound by at most $(q-q')\kappa$ since $s_0+\alpha u_0\ge-\kappa$.
Thus $R_X(q',1/2,1/2)\le\alpha L+(q-q')\kappa<1-q'$.
This forces $K_2\ge q$ and completes the proof.

## Background and scope

At all finite sizes $T_j=2$ characterizes an octahedral norm.
See [Haller, Langemets and Põldvere, Proposition 2.4](https://arxiv.org/pdf/1311.2177#page=6)
and [Haller and Langemets on covers](https://arxiv.org/pdf/1401.3612#page=2).
Compare the [diameter-two characterization](https://arxiv.org/pdf/1309.3866#page=2),
[thickness and the almost Daugavet property](https://arxiv.org/abs/0902.4503)
and [thick coverings of the unit ball](https://arxiv.org/abs/1307.4385).
The finite question fixes just one $k$. The argument gives no
priority claim.

The manuscript is `slices.tex`. These are written proofs. Run
`./check.sh covers` for [finite evidence](../checks/covers_check.py)
including signed row selections, prescribed roughness and loss,
and linear real arithmetic checks of small covers and timing
configurations. Can a single equivalent norm on $\ell_1$ attain
every sharp covering radius for a fixed $k\ge2$?
