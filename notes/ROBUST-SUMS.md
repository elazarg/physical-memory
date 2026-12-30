# Does a small error still force a common state?

Take the [subgroup sum problem](SUBGROUP-SUMS.md). Write $A$
for the finite abelian input group, $H$ for the subgroup of
answers, $q=|H|$, and
$$
 D=\min\{|L|:L\le H,\ H\to H/L\text{ extends to }A\}.
$$
The input is **uniform on the entire promise**
$\mathcal X=\{x\in A^n:\sum_i x_i\in H\}$, with $n\ge3$.
The senders have a fixed finite-dimensional quantum state and
can also share independent classical randomness hidden from
the reader. After the inputs they make one simultaneous
release of classical words. No postselection or communication
between senders is allowed. The physical layout can stay fixed
with all signals arriving as in the exact problem. We use
only the reader seeing everything.

Prescribe a set $S$ of $s\ge2$ senders with at most $q$
symbols each. The remaining senders $T$ can use arbitrary
finite words. Merge $T$, if nonempty, into one laboratory
for extraction and let $m=s+\mathbf1_{\{T\ne\varnothing\}}$.
Thus $m\ge3$. Let
$$
 N_*=1+\max(3,q)(4q+1),\qquad
 C=c^2(8(q-1)N_*^2+1),
$$
where $c=1+5q(\sqrt2+\sqrt{q+1})$. For $q=2$, or if
the decoder is already addition of $H$-valued answers, take
$c=1$. The case $q=1$ is immediate with $D=1$, so take $q\ge2$.

**Theorem.** If the reader recovers the sum with average error
at most $\epsilon$, there are local isometries at the $m$
laboratories giving registers with state $\tau$ such that
$$
      \langle\mathrm{GHZ}_D|\tau|\mathrm{GHZ}_D\rangle
                                           \ge1-C\epsilon .
$$
All other registers are discarded. The laboratories in $T$
may have to act jointly in extraction. No privacy assumption
is needed. The constants depend only on $q$, uniformly in
the number of senders, input group size, state dimensions
and other word lengths. For an additive strategy the bound
with $c=1$ holds with $m=n$, irrespective of word lengths.
Any input distribution dominating a fraction $\xi>0$ of
uniform gives the conclusion with $\epsilon/\xi$.

For $q=2$ the [sharp binary theorem](BINARY-SUMS.md) improves
the extraction constant to $2a_m<3.46$. This improvement
concerns the state bound. Use the displayed $C$ for the
network result below.

**Network consequence.** Suppose the state is a product of
independent quantum sources on specified sets of laboratories,
allowing also shared classical coins. For $D>1$ and fixed $n,S$,
the [exact incidence criterion](SUBGROUP-SUMS.md#which-senders-can-use-the-minimum-alphabet)
is also the criterion for arbitrarily small error. If it fails,
$$
                             \epsilon\ge1/(mC).
$$
The required incidences are one source meeting every merged
laboratory and, for $T\ne\varnothing$, connectivity of the
graph on $T$ before merging. Join two members of $T$ when a
source touches both, even if it also touches $S$. Sufficiency
allows choosing arbitrary finite-dimensional states on the
specified sources and follows from the exact criterion.
The dependence on $m$ matters. [Coherent voting](MAJORITY.md)
gives error tending to zero without a source reaching everyone
as $m$ increases.

A shared hidden uniform input mask of total zero leaves
average error unchanged. It makes the law of the whole record
depend only on the sum, with every proper subrecord independent
of the allowed input by no signalling. Different sums may still
have overlapping supports. No norm estimate on the original
devices is claimed.

## From an arbitrary decoder to additive answers

**Reversal lemma.** Suppose a target $g$ takes values in $H$.
At each site of a nonempty set $S$ of senders with $q$ symbols,
$H$ acts locally by shifts. Assume their product preserves
the input law and
$$
      g(x+h)=g(x)+\sum_{i\in S}h_i .
$$
Then any decoder of average error $\epsilon$ gives local
$H$-valued answers whose sum equals $g(x)$ with average error
at most $c^2\epsilon$. Here all sites outside $S$ supply one
joint answer computed from their separate words and coins. The
latter property will be needed for connectivity.

Fix the original coins and any randomness in the decoder for
average success. Complete unused entries arbitrarily in $H$
and pad the alphabets at $S$ to size $q$. Purify the state
with an untouched reference and dilate each local measurement
to a projective one, using common initialized ancillas for
all the inputs. Indeed for effects $E_a$ the isometry
$v\mapsto\sum_a\sqrt{E_a}v\otimes|a\rangle$ extends to a
unitary with this initialization.

Fix an input $x$. Give site $i\in S$ an independent
uniform shift $h_i\in H$ and run its measurement for $x_i+h_i$.
The decoder $d$ must now return $g(x)+\sum_{i\in S}h_i$.
Write $\epsilon_x$ for the error in this experiment, so
$\mathbb E_x\epsilon_x\le\epsilon$. We show how to exchange
the roles of the shift and the symbol. The estimate is
simultaneous in all $s$ sites.

### Reversing a local measurement

Temporarily omit the index $i$. Let $P_h(a)$ be the projection
for symbol $a$ at $x_i+h$. Define
$$
 S_a v=\sum_h|h\rangle P_h(a)v,\qquad M_a=S_a^*S_a=\sum_h P_h(a).
$$
Choose the polar decomposition $S_a=L_a\sqrt{M_a}$, extending
$L_a$ to an isometry on the whole input space. There is room
since the codomain contains $q$ copies of that space.
Compare the two isometries
$$
 Vv=q^{-1/2}\sum_a|a\rangle S_a v,\qquad
 V'v=q^{-1/2}\sum_a|a\rangle L_a v .
$$
The first is the original experiment, retaining both $a,h$.
The second selects a uniform symbol $a$ first, then measures
to obtain $h$. Define
$$
 R=V^*V'=q^{-1}\sum_a\sqrt{M_a},\qquad
 \Delta=q^{-1}\sum_a(M_a-I)^2.
$$
Since $\sum_a M_a=qI$, we have $0\le R\le I$ and
$$
 I-R=(2q)^{-1}\sum_a(\sqrt{M_a}-I)^2\le\Delta/2.
$$
The squared cost of replacing all the $V_i$ by $V'_i$ on
the input vector $\psi$ is exactly
$2\langle I-\bigotimes_{i\in S}R_i\rangle_\psi$.
We need to charge this cost to the single error event.

### A simultaneous test

Let $U_\eta$ multiply the shift register by $\eta(h)$ for
$\eta\in\widehat H$. On the output of $V$ put
$$
 K=\bigoplus_a(S_a S_a^*-I),\quad K_\eta=U_\eta^*K U_\eta,\quad
 D_0=\mathbb E_\eta V^*K_\eta^2 V.
$$
All these tests preserve the symbol. Direct multiplication gives
$$
 V^* K V=\Delta,\qquad V^*K^2 V\le q\Delta,\qquad
                   \mathbb E_\eta V^* K_\eta V=0.
$$
Indeed $KS_a=S_a(M_a-I)$ in block $a$, and averaging over
characters leaves diagonal blocks $P_h(a)-I$, which kill
$P_h(a)$. All eigenvalues of $K_\eta$ lie in $[-1,q-1]$.

Choose $\eta$ uniformly and measure $K_\eta$, obtaining $r$.
For each character $\chi$ score this trial by
$$
 X^\chi=(q\mathbf1_{\eta=\chi}-1)b(r),\qquad b(r)=r-r^2/(2q).
$$
The $q$ scores sum to zero pointwise. For the trivial character
write $X=X^1$. In the following local expectations the effects
of this random measurement are pulled back through $V$, so
the expectations are operators on the input. Then
$$
 B=\mathbb EX=\Delta-(V^* K^2 V-D_0)/(2q)
                 \ge(\Delta+D_0/q)/2 .
$$
Also $|X|\le q^2$ and
$$
 \mathbb EX^2\le(25/16)(q V^*K^2 V+D_0)\le(25/8)q^2 B,
$$
since $|b(r)|\le5|r|/4$. With $t=4/(25q^2)$,
$e^{-u}\le1-u+u^2$ for $|u|\le1/2$ gives
$$
  N=\mathbb E e^{-tX}\le I-tB/2\le I-t\Delta/4,\qquad
                        \mathbb E e^{-2tX}\le I.                  \tag{1}
$$

Apply these local tests independently after the original
isometries at all sites of $S$. Write $\Psi$ for the joint
vector including the original records of $T$. For the total
scores $Y^\chi=\sum_{i\in S}X_i^\chi$ use the bounded statistic
$$
                      f(y)=\max(1-e^{-ty},1-q).
$$
We always have $\sum_\chi f(Y^\chi)\le0$. Without clipping
this follows by concavity and zero total score. If a term is
clipped, its value $1-q$ cancels even $q-1$ terms of value one.

Let $F$ be the observable for the expected statistic $f(Y^1)$
on the output space. Set $d_*=1-\langle\bigotimes_i N_i\rangle_\psi$,
where products here run over $S$. The joint effects for the
tests are products, even on an entangled input. Thus (1) gives
$$
 \langle F\rangle_\Psi\ge d_*,\qquad
 \|F\Psi\|^2\le\mathbb E f(Y^1)^2
             \le\mathbb E(1-e^{-tY^1})^2\le2d_* .
$$
The first squared-norm inequality follows by averaging
projective measurements over the random settings.

Let $\Pi$ project onto records with
$d(a_S,u)=g(x)+\sum h_i$, where $u$ are the words of $T$.
On this subspace $\bigotimes_i U_\chi$ acts by the phase
$\chi(d(a_S,u)-g(x))$. That phase commutes with $F$,
which preserves $a_S,u$. On the other hand conjugating the
test by $\bigotimes_i U_\chi$ relabels each setting $\eta$
as $\eta\chi$, giving the statistic $f(Y^\chi)$.
Averaging the pointwise inequality on the vector $\Pi\Psi$
therefore gives $\langle\Pi\Psi,F\Pi\Psi\rangle\le0$.
With $\xi=(I-\Pi)\Psi$, the difference of the expectations
on $\Psi$ and $\Pi\Psi$ is
$2\operatorname{Re}\langle\xi,F\Psi\rangle-\langle\xi,F\xi\rangle$.
Since $\|\xi\|^2=\epsilon_x$ and $\|F\|\le q-1$,
$$
 d_*\le 2\sqrt{2d_*\epsilon_x}+(q-1)\epsilon_x,\qquad
 d_*\le(\sqrt2+\sqrt{q+1})^2\epsilon_x .
$$

Finally $0\le N\le (1-t/2)I+(t/2)R$. Tensor these bounds
and use the scalar inequality
$1-\prod_i(1-v+v r_i)\ge v(1-\prod_i r_i)$ for $v,r_i\in[0,1]$,
by concavity in $v$. The local $R_i$ act on distinct factors.
The simultaneous replacement thus costs squared norm at most
$4d_*/t$. Project onto incorrect records and use the triangle
inequality. Under the reversed isometries the error is at most
$c^2\epsilon_x$ with $c=1+5q(\sqrt2+\sqrt{q+1})$.

### Reporting the answers

Choose the uniform symbols $a_i$ as shared coins in advance.
Report $-h_i$ from the reversed measurements at $S$ and
$d(a_S,u)$ at the merged laboratory. When $T$ is empty add
$d(a_S)$ to one local answer. This gives additive answers
with the required average error.

For $q=2$ take $c=1$. Identify $H$ with the two bits and
write the sign of the decoder, for fixed $u$, in the Fourier
basis of the $s$ binary symbols. In its correlation with
$(-1)^{g(x)+\sum h_i}$ every term missing any site of $S$
vanishes. Indeed the remaining marginal is independent of that
site's uniform shift. The surviving term is parity of all
symbols times a number in $[-1,1]$ depending only on $u$.
Use the original shifted symbol plus $h_i$ as each local
answer and sample a sign of this mean at the merged laboratory,
using a shared coin. For $T$ empty add this random bit at one
site. The correlation and hence the success probability are
unchanged.

## Making the estimates uniform

Return to the subgroup sum. Dilate the new measurements again.
In particular extend each $L_a$ to a unitary on an initialized
ancilla and the original space, pulling back the projections
of the shift register. At $T$ use the joint projectors
coarsened from the separate measurements.

Take an additional shared uniform shift $r\in\mathcal X$, play
on $x+r$ and subtract $\sum_i r_i$ at one site of $S$.
The additive error is now at most $\delta=c^2\epsilon$ on
each input separately, averaged over the remaining coins.
When $T$ is nonempty put its merged input at one fixed
member and zero at the others before adding $r$. We can also
use any other split, with the same coins and decoder.

Use the direct sum $\bigoplus_\omega\bigotimes_i\mathcal H_i$
over the remaining coins, weighting vectors by square roots
of probabilities. Use block diagonal operators. Products at
distinct sites commute blockwise. All local statements hold for this vector $\psi$
with the reference untouched. Isometries constructed below
act separately for each choice of coins. The output overlap
is an average, so one fixed choice gives at least that overlap
on the original state.

Use the notation of the [character argument](SUBGROUP-SUMS.md#what-a-perfect-additive-strategy-contains) and set
$$
 U_i(x,\chi)=\sum_{a\in H}\chi(a)P_i(a\mid x),\qquad
 W_i(x,\chi)=U_i(x,\chi)U_i(0,\chi)^*
$$
for the projective additive measurements. Write $a_0=2\sqrt\delta$
and $e=2a_0$. Then
$$
 \left\|\left(\prod_i U_i(x_i,\chi)-\chi(\sum x_i)I\right)\psi\right\|
                         \le a_0 .
$$
Only the error part contributes. The same inequality for
$W_i$ holds with $e$, by using the all-zero setting as well.
Thus $U_i(0,\eta)$ on $\psi$ can be replaced by a unitary on
the other sites with error at most $a_0$. Also
$$
 \|(W_i(x,\chi)-W_j(-x,\chi)^*)\psi\|\le e\qquad(i\ne j).
$$
The same bound holds with both operators adjointed, since
they commute. Comparing two sites with a third gives agreement
of $W_i(x,\chi)$ and $W_j(x,\chi)$ within $2e$. For $h\in H$,
$W_i(h,\chi)$ agrees with $\chi(h)I$ within $e$.

We need one more observation. A block $L$ of sites may be
treated as a single site in these estimates, provided at least
two sites remain outside it. Put
$W_L(y,\chi)=\prod_{i\in L}W_i(y_i,\chi)$ and
$\bar y=\sum_{i\in L} y_i$. Its counterpart on an outside
site $j$ is $W_j(-\bar y,\chi)^*$, at cost $e$. Suppressing
$\chi$, we have
$$
 \begin{aligned}
 W_L(y) W_j(-\bar x)^*\psi &\simeq W_L(y+x)\psi,\\
 W_L(y) W_j(-\bar x)\psi &\simeq W_L(y-x)\psi,
 \end{aligned}
$$
both within $2e$. For the first use the inputs
$y+x,-\bar x,-\bar y$ on $L,j,k$ and compare $W_L(y)\psi$
with $W_k(-\bar y)^*\psi$. For the second use
$y,-\bar x,\bar x-\bar y$ and compare with $W_L(y-x)\psi$.
Here $j,k$ are distinct outside sites. The costs only refer
to action on $\psi$. We cannot place arbitrary operators on
the right of these estimates.

## Exact operators on an enlarged space

Let $B$ be the direct sum of copies of $A$ indexed by the
nontrivial characters of $H$. Write $b_\chi(x)$ for putting
$x$ in coordinate $\chi$, with $b_1(x)=0$. Define
$$
 \alpha_\eta b_\chi(x)=b_{\eta\chi}(x)-b_\eta(x).
$$
These are automorphisms because composition gives
$\alpha_\eta\alpha_\nu=\alpha_{\eta\nu}$ and $\alpha_1=I$.
Use the semidirect product $G=B\rtimes\widehat H$ with
$(b,\eta)(c,\nu)=(b+\alpha_\eta c,\eta\nu)$.

At each site write $T_i(b)$ for the ordered product of
$W_i(x_\chi,\chi)$ over nontrivial characters, for
$b=(x_\chi)_\chi$. Use any fixed order. Define the isometry
$$
  (J_i v)(b,\eta)=|G|^{-1/2} T_i(b) U_i(0,\eta)v .
$$
In the new register let $R(g)$ be right translation,
$(R(g)f)(t)=f(tg)$. This is an exact representation.
Write $X_i(x,\chi)=R(b_\chi(x),1)$ and
$Y_i(\eta)=R(0,\eta)$ at site $i$. We have
$$
 Y_i(\eta)J_i=J_i U_i(0,\eta),\qquad
 \|(X_i(x,\chi)J_i-J_i W_i(x,\chi))\psi\|
                          \le(4q+1)e .                            \tag{2}
$$

For a block $L$ as above use $T_L(b)=\prod_{i\in L}T_i(b_i)$.
When all $\eta_i$ in the block equal $\eta$, the same bound
holds for the component in (2) with the tensor products
on $L$, after removing the common normalization.
Here are the details. A factor $W_L(x,\gamma)$ or its
adjoint can be absorbed on the right of $T_L(b)$ by adding
$b_\gamma(x_i)$ or its negative at each site, at cost at most
$(2q-1)e$ on $\psi$. For $\gamma=1$ there is nothing to do.
Otherwise move the new factor to a second site $j$ at cost
$e$. Move the suffix after $\gamma$ to a third site $k$ in
reverse order, the rightmost factor first. Combine with the
$\gamma$ column at cost $2e$ by the block estimates, then
return the suffix. There are at most $q-2$ suffix factors,
giving $1+2(q-2)+2$ units of cost.

The character identity
$$
   U_i(0,\eta)W_i(x,\chi)U_i(0,\eta)^*
                   =W_i(x,\eta)^*W_i(x,\eta\chi)
$$
is exact by multiplication of characters of a single
measurement. Use this identity simultaneously on the block. We must
absorb its two factors and allow a suffix
$\prod_{i\in L}U_i(0,\eta)$. Transfer that suffix temporarily
to the complement and back, costing $2a_0=e$. In its absence
move the rightmost new factor away and back to absorb the
first, costing another $2e$ besides the two absorptions.
The change to $b_i$ is exactly $\alpha_\eta b_\chi(x_i)$.
This proves the component bound $2(2q-1)e+3e$ and hence
(2) by averaging squares.

Now consider a full component of the tensor product of the
$J_i$. Partition the laboratories by $\eta_i$, splitting
any class with fewer than two laboratories outside it.
At most $\max(3,q)$ blocks suffice. If a class needs
splitting, it has size $m$ or $m-1$ and three blocks suffice. Replace the
factors one block at a time in this component. Other blocks
act by unitaries and hence do not affect the distances.
With $\Phi=(\bigotimes_i J_i)\psi$, averaging squares gives
for every valid merged tuple
$$
 \left\|\left(\prod_i X_i(x_i,\chi)-\chi(\sum x_i)I\right)\Phi\right\|
       \le N_* e,\qquad N_*=1+\max(3,q)(4q+1).                        \tag{3}
$$
Using a separate estimate for every site would lose
uniformity in the number of senders.

## Projection onto exact lists

The commuting operators $X_i(x,\chi)$ have joint labels
$\lambda=(\lambda_\chi)_{\chi\in\widehat H}$ at each site,
with $\lambda_\chi\in\widehat A$ and $\lambda_1=1$.
Call a list valid if each entry extends its character on $H$.
Average the square of (3) over all merged inputs with sum
in $H$. The two phases in a joint sector are characters on
this group of tuples. They coincide exactly when the entries
for $\chi$ agree across all laboratories and extend $\chi$.
Indeed test pairs $x,-x$ and a single input $h\in H$.
Distinct characters have mean squared distance two. Summing
over nontrivial $\chi$, the probability that the lists fail
to agree or are invalid is at most $(q-1)N_*^2 e^2/2$.

The group average of the products of $Y_i(\eta)$ projects
onto their invariant subspace. By (2) this projection costs
squared norm at most $\delta$. Indeed the character average
before applying the $J_i$ projects onto the event that the
answers sum to zero at the all-zero input. The invariant
projection commutes with the good-list projection because
$Y_i(\eta)^*$ takes list $\lambda$ to
$$
              (\lambda^\eta)_\chi=\lambda_{\eta\chi}/\lambda_\eta .
$$
Consequently the two projections together retain squared norm
at least $1-C\epsilon$.

On this intersection apply the exact
[orbit extraction](SUBGROUP-SUMS.md#what-a-perfect-additive-strategy-contains).
Indeed the stabilizer $K$ of any valid list has index
divisible by $D$, since evaluation on $K$ extends the quotient
by $K^\perp$ and the minimum divides every such size by primary
decomposition. Split each orbit into groups of $D$ sectors,
coherently record the position within the group and undo
the group action to its base sector. All sites choose the same
bases and representatives. Changing a representative acts by
a stabilizer on the base component, which it fixes under the
diagonal action. Invalid sectors use a fixed label and a
separate orthogonal residual space. Every vector in the
intersection maps into $\mathrm{GHZ}_D$ tensored with a
residual space. The pulled-back GHZ projection is a positive
contraction equal to the identity on this intersection, so it
dominates its orthogonal projection. This proves the stated
overlap without postselection.

## A bound from which laboratories a source can reach

For any network of independent quantum sources, give the $m$
laboratories nonnegative weights $w_i$ summing to one. Put
$\theta=\max_E\sum_{i\in E}w_i$, maximizing over the source
sets and the singletons. The overlap $F$ of any local output
with a $d$-level GHZ state, $d>1$, satisfies
$$
 F\le
 \begin{cases}
     1/2+\theta^2/(8(1-\theta))&\theta\le2/3,\\
     \theta&\theta\ge2/3 .
 \end{cases}                                                       \tag{4}
$$
In particular, for $m\ge3$ if no source reaches all laboratories, use
uniform weights and $\theta\le1-1/m$ to get $F\le1-1/m$.
One can also optimize the weights by linear programming.

Fix classical coins and purify the sources independently.
Implement the local channels by unitaries on enlarged spaces
with initialized private ancillas, retaining the environments.
On the output of laboratory $i$ let $Z_i$ be diagonal with the
$d$th roots of unity in order. Write $V=\sum_i w_i Z_i$ and
$z=\langle V\rangle$. Pull the observables back through the
unitaries to the original product vector $\psi$. Decompose
the centered vectors $(Z_i-\langle Z_i\rangle)\psi$ according
to the nonempty sets of source factors perpendicular to their
initial lines, including the private ancillas as singleton
sources. On any one component, only laboratories served by
all its changed factors can contribute. Their total weight
is at most $\theta$. Weighted Cauchy--Schwarz on each component
gives
$$
  \langle V^*V\rangle-|z|^2
    \le\theta\sum_i w_i(1-|\langle Z_i\rangle|^2)
    \le\theta(1-|z|^2).
$$

In the output picture let $t$ be the probability that all
$d$-ary outcomes agree. Let $z_0$ be the contribution of
this event to the expectation of $V$. On it $V$ is unitary.
By Cauchy--Schwarz on its complement,
$$
 t+\frac{|z-z_0|^2}{1-t}-(1-\theta)|z|^2\le\theta .
$$
Minimize over $z$ by completing the square. This gives
$$
         (t-\theta)(t+\theta/(1-\theta))\le |z_0|^2 .
$$
For $t=1$ use $z=z_0$ directly and for $\theta=1$ there
is nothing to prove.

Suppose $F>1/2$. Within the agreement subspace normalize
the state vector to $\xi$, and its projection onto the GHZ
line tensored with the remaining space to $g$. Then
$|\langle g,\xi\rangle|=a=\sqrt{F/t}$ and $g$ is orthogonal
to $Vg$ since the roots sum to zero. Thus
$r=|\langle g,V\xi\rangle|\le\sqrt{1-a^2}$. Resolving along
$g$ gives
$$
 |z_0|/t\le ar+\sqrt{1-a^2}\sqrt{1-r^2}\le2a\sqrt{1-a^2}
$$
because $a\ge1/\sqrt2$. Combining the last two inequalities,
$$
           (2F-t)^2\le\theta^2(1-t)/(1-\theta).
$$
For $t\le\theta$ use $F\le t$. For $t\ge\theta$ maximize
$(t+\theta\sqrt{(1-t)/(1-\theta)})/2$ over the interval.
The answer is (4), which also covers $F\le1/2$ and survives
averaging over the coins. This proves the first obstruction.

## Excluding disconnected remaining senders

Let the remaining senders split into two nonempty groups
with no quantum source touching both. Use the uniformly
shifted additive strategy. Choose the fixed placement of
the merged input in the first group. At the merged laboratory
write $F=U_T(x,\chi)$ for this placement, $G$ for the same
character and total input placed in the second group, and
$Z=U_T(0,\eta)$. We claim
$$
                        \|[F,Z]\psi\|\le 7 a_0 .                   \tag{5}
$$

At fixed coins the state on the two groups is a product.
Write $P_a,Q_b$ for their projectors at zero inputs before
merging outcomes, so $Z$ is diagonal in $P_a\otimes Q_b$.
The shifts are part of the fixed coins. Since the original
measurements at $T$ remain separate, $F$ is diagonal on the
second side, and $G$ on the first. Choose completing inputs at $S$ with sum $-x$. Then
both $F\psi$ and $G\psi$ are within $a_0$ of $F'\psi$, with
$F'=\prod_{i\in S}U_i(x_i,\chi)^*$.
All distance estimates are in the direct sum over coins.

For clarity consider the space of vectors obtained from
$\psi$ by arbitrary operators on the two groups at fixed coins.
Its inner product on operators is
$\operatorname{tr}(\rho X^*Y)$ for their marginal $\rho$,
identifying vectors of norm zero. This space factors as a
Hilbert tensor product since $\rho$ is a product. The
orthogonal projections onto vectors from operators diagonal
on the first side or the second side therefore commute.
Here diagonal means a linear combination of the corresponding
measurement projections, with arbitrary operator coefficients
on the other side. Extend both projections by zero on the
orthogonal complement since $F'\psi$ need not lie in this
space. Use the direct sum over coins.

The vector $F'\psi$ is within $a_0$ of each of these subspaces,
hence within $\sqrt2 a_0$ of their intersection. Its projection
there is $J\psi$ for an operator $J$ diagonal in the joint
measurement and of norm at most one. Indeed its diagonal
coefficients are conditional expectations of $F'$ given
$a,b$, since $F'$ acts on other systems. Use zero for a
zero-probability cell. Thus $\|(F-J)\psi\|\le(1+\sqrt2)a_0$.
Replace $Z\psi$ by a unitary on $S$ acting on $\psi$ with
error at most $a_0$. Since $[Z,J]=0$, we get
$$
 \|[F,Z]\psi\|\le2\|(F-J)\psi\|+2a_0\le7a_0 .
$$

As $U_T(0,\chi)^*$ commutes with $Z$ and can also be
transferred to $S$, the identity
$[W_T,Z]=[F,Z]U_T(0,\chi)^*$ costs a further $2a_0$ since
the commutator has norm at most two. This gives
$\|[W_T(x,\chi),Z]\psi\|\le9a_0$. Apply (2) at $T$.
To put $Z$ on the right of the second estimate of (2),
transfer it to $S$ and back at cost $2a_0$. Thus
$$
    \|[X_T(x,\chi),Y_T(\eta)]\Phi\|
              \le 2(4q+1)e+11a_0\le N_*e .
$$
Multiply the commutator on the left by $Y_T(\eta)^*$.
Averaging the squared norm over $x$ gives twice the probability
that $\lambda_{\eta^{-1}\chi}/\lambda_{\eta^{-1}}\ne\lambda_\chi$
at $T$, by character orthogonality and the exact conjugation
rule with $\alpha_{\eta^{-1}}$.

Averaging over $\eta$ and summing over nontrivial $\chi$
bounds the probability that the random group element moves
the list by $p=(q-1)N_*^2e^2/2$. Invalid lists have at most
the same probability by (3). Every valid list moves with
probability at least $1-1/D\ge1/2$. Hence
$$
  (1-p)/2\le p,\qquad 1/3\le p\le C\epsilon .
$$
Thus $\epsilon\ge1/(3C)$, uniform even in the number of
laboratories. The obstruction uses both the product marginal and the
original separation of the measurements at $T$.

## Evidence

[Finite tests](../checks/robust_sums_check.py) compare the
local operators on noncommuting measurements, the coherent
costs and clipped test for every binary decoder at two sites,
and the action and orthogonality tests for cyclic and
noncyclic groups. The matrix estimates in those examples are
numerical checks. The proof of the theorem is independent
of these checks.
