# The price of privacy for remotely chosen measurements

Put a switch at every vertex of a graph with no isolated vertices.
The graph describes **which two switches may be on together**.
There is one other possible setting, all switches off. A separate
laboratory holds $n$ qubits in an arbitrary unknown joint state.
An external reader wants the $X$ measurement of every qubit if
all switches are off and the $Z$ measurement of every qubit if
two are on. No lab knows another's input when sending.

Require the reader to learn only the outcome. Even the setting
is hidden. Every observer missing any word must learn nothing.
Supply a common quantum state before the inputs arrive. Allow
each switch half a shared qubit per input qubit. Hidden shared
classical randomness is free.

**Triangle rule.** In bits per input qubit every vertex on a
triangle needs $3/2$ and every other vertex needs one. These rates
are simultaneously attainable. The input lab needs two. With
independent pairs from the input lab to the $k$ vertices the same
vertex rates hold, and the input rate becomes $1+k/2$.

A square needs one bit at each switch. Add one diagonal to the
permitted settings. All four prices rise by half a bit per qubit.
The apparatus and the arrival order stay fixed.

## The general rule

Use the [remote measurement experiment](SWITCHES.md) with
controllers $\mathcal V$ and one input lab 0. Each sends a
classical word to the reader. No one hears another word before
sending. All signals arrive. The set of controllers on is
either empty (base), or one of a fixed family $\mathcal H$ of
nonempty sets covering $\mathcal V$. One setting applies to
the whole block. Prices are upper limits per input qubit.

For a partition of $\mathcal V$ into groups, an independent
source supplies each group and 0 with a finite-dimensional state
of our choice. Write $x_i$ for the quantum budget at controller
$i$ and $x(T)=\sum_{i\in T}x_i$. Charge log dimension or share
entropy on pure sources. For mixed sources one can also charge
average share entropies in a single pure ensemble per source,
conditioned independently across sources. No price is imposed
on quantum storage at the input. Assume
$$
                 x(J)=1\qquad (J\in\mathcal H).                   \tag{1}
$$
Every set has exactly the necessary total budget, so no individual
budget can decrease with the others fixed. Other allocations can
have smaller sum.

Let $N_i$ consist of all controllers in any switching set with
$i$, including $i$. Define
$$
 h_i(B)=\min\big(\{x_i\}\cup
  \{x((J\cap B)\setminus N_i): i\notin J\in\mathcal H\}\big),
 \qquad h_i=h_i(\mathcal V).
$$
Thus each $J$ omitting $i$ is tested for the weight of those
members that never switch together with $i$.

**Theorem.** For a single common source the complete word
requirements are
$$
           r_0\ge2,\qquad r_i\ge1+x_i-h_i.
$$
With independent pairs the only change is
$r_0\ge1+\sum_i x_i$. In particular if all sets of size $t$
out of $k$ are allowed and $x_i=1/t$, the controllers cost
one each for $t=1$ or $t=k$, and $1+1/t$ for $2\le t<k$.
For graph edges an edge omitting $i$ lies inside $N_i$ precisely
when it completes a triangle at $i$.

**Independent groups.** The minimum input rate is
$$
                1+\sum_B \max_J x(J\cap B).
$$
It equals two precisely when every group contributes the same
total $b_B$ to each switching set. In this case at input rate
two the complete controller requirements are
$r_i\ge1+x_i-h_i(B)$ for $i\in B$.

**Two groups.** Suppose $B,C$ give fixed contributions $b,c$.
For any chosen $i\in B$ the exact projection onto its rate and
the input rate is
$$
 r_0\ge2,\quad r_i\ge1+x_i-h_i,\quad
 r_i+(r_0-2)/2\ge1+x_i-h_i(B).                                \tag{2}
$$
Every such point is attainable with the other controllers staying
within their budgets at input rate two. No simultaneous improvement
of several controllers is claimed by (2).

For example take $B=123$, $C=45$, with $124,134,235$ the allowed
switching sets, and one third of a qubit at each controller.
Controller 1 never switches with 5, which belongs to $235$
but is outside $B$. Thus $h_1=1/3$ and $h_1(B)=0$. Every bit
saved at 1 on the segment from $(2,4/3)$ to $(8/3,1)$ costs
two bits at 0.

The upper bounds are exact on all inputs including those entangled
with a reference. A simulator given the answer alone samples the
whole record, and every proper subrecord has a fixed law. Words
are fixed length with a constant additive overhead. The lower
bounds require only vanishing error on each uniform eigenbasis
test, $o(n)$ bits of mutual information about its index after
deleting any word, and expected prefix lengths on the base
test alone. Include any reader coins in the observed record.
All the formulas also hold for the standard and character bases
of any fixed nontrivial finite abelian group $G$, normalized by
$n\log_2|G|$.

## Tight budgets force conditional independence

Here is the converse in qubit units. Inject half a maximally
entangled pair at 0 and call the reference $R$. Read it in
$X$ or $Z$ for the corresponding uniform test. Write $K$ for
the coins and pure ensemble labels used in the analysis, $A_0$
for the input word and $W=(K,A_0)$. Each controller has system
$E_i$, off word $A_i$ and on word $A^+_i$. Use each site's
measurement indexed by its actual transmitted word, with private
ancillas absorbed into the measurement. Let $s_T=S(E_T\mid K)/n$
before the input lab is measured. All the small terms below are
for a fixed network as $n$ grows.

By Fano's inequality $H(X\mid W A_{\mathcal V})$ and
$H(Z\mid W A_{\bar J} A^+_J)$ are $o(n)$. Apply
[entropic uncertainty](https://doi.org/10.1103/PhysRevLett.60.1103)
to both full records, always considering the two possible
measurements of the same reference. This gives
$H(Z\mid W A_{\mathcal V}),H(X\mid W A_{\bar J} A^+_J)\ge n-o(n)$.
Now drop the words at $J$ in each conditioning to obtain
$$
 I(X:A_J\mid W A_{\bar J}),\qquad
 I(Z:A^+_J\mid W A_{\bar J})\ \ge n-o(n).                       \tag{3}
$$
Here $\bar J=\mathcal V\setminus J$. The state of $R W A_{\bar J}$
is the same under both continuations.

Expand either information in any order, grouping sites at will.
Each term for $T\subseteq J$ is bounded by the entropy of
$E_T$ given earlier classical data, hence by $nx(T)+o(n)$.
By (1) each term reaches this upper bound within $o(n)$.
Take $T$ last in the first expansion. Then
$$
 S(E_T\mid W A_{\bar T}),\quad
 H(A_T\mid W A_{\bar T})\ \ge nx(T)-o(n).
$$
Take $T$ first in the second and bound the information by
$S(E_T\mid W A_{\bar J})-S(E_T\mid Z W A_{\bar J})$. It follows
that
$$
                   S(E_T\mid Z W A_{\bar J})=o(n).               \tag{4}
$$

For any $i$, taking $T=\{i\}$ last gives
$I(A_i:A_{\bar T}\mid W)=o(n)$ by data processing on $E_i$.
Hence the conditional total correlation of $A_{\mathcal V}$
(the sum of individual entropies minus the joint entropy)
is $o(n)$ given $W$, and also given $ZW$ since
$I(Z:W A_{\mathcal V})=o(n)$.

**Intersect the records.** If two sets of base words in addition
to $ZW$ each leave $o(n)$ entropy on $E_i$, their intersection
also does. Write $F$ for the common data and $L,D$ for disjoint
remainders. Strong subadditivity gives
$$
 S(E_i\mid F)\le S(E_i\mid F L)+S(E_i\mid F D)+I(L:D\mid F).
$$
It even allows subtracting the nonnegative $S(E_i\mid F L D)$.
The last information term is bounded by the conditional total
correlation. Intersect (4) over all $J$ containing $i$ to get
$$
           S(E_i\mid Z W A_{P_i})=o(n),
                \qquad P_i=\mathcal V\setminus N_i .             \tag{5}
$$
This uses only one experiment, measuring the reference in $Z$,
leaving $i$ untouched and reading the other controllers at the base.

## Entropy of each group and the input word

Keep a single square-root Kraus operator at 0 for each word,
so its residual $R_0$ purifies $RE$ given $W$. Just for these
bounds refine all controller base measurements into rank-one
outcomes $A'_i$. The above predictions and hence the estimates
still hold. We charge only the original word lengths.

For any group of controllers $B$, put $T=J\cap B$. Measuring
$B\setminus J$ in the refined base leaves $E_T$ pure together
with $R E_{\bar B} R_0$. Thus
$$
\begin{aligned}
 I(A_{B\setminus J}:R E_{\bar B}\mid W)
 &\le I(A'_{B\setminus J}:R E_{\bar B} R_0\mid W)\\
 &= S(E_B\mid W)-S(E_T\mid W A'_{B\setminus J})\\
 &\le n(s_B-x(T))+o(n).                                         \tag{6}
\end{aligned}
$$
In particular $s_B$ is at least the largest contribution of
$B$ up to $o(1)$.

Given $W A'_{\bar J}$, the remaining $R R_0 E_J$ are pure together.
The [uncertainty relation with memory](https://arxiv.org/abs/0909.0950)
gives $n+S(R\mid E_J W A'_{\bar J})\le o(n)$ by the two successful
predictions. Since $S(E_J\mid W A'_{\bar J})\le n+o(n)$, we get
$S(R_0\mid W A'_{\bar J})=o(n)$. Intersect these complements as
in (5). They have empty intersection. Hence $S(RE\mid W)=o(n)$.
Before learning the input word $R$ is maximally mixed independent
of all controllers, so
$$
        H(A_0\mid K)\ge I(A_0:RE\mid K)
                     \ge n(1+s_{\mathcal V})-o(n).
$$
For independent groups $s_{\mathcal V}=\sum_B s_B$. The sum of
the maxima in the theorem equals one precisely when every
switching set attains every group maximum.

## The price of an omitted word

Take $J$ omitting $i$, let $D=\mathcal V\setminus(J\cup\{i\})$
and write $L$ for the actual record missing $i$. The base alone
forces $r_i\ge1$. In setting $J$ the off word at $i$ still has
the base marginal by no signalling. Omitting $i$ leaves almost
all $n$ bits of the answer to be supplied by that word. Even if
the observer knows the answer, some uncertainty can remain.
$$
\begin{aligned}
 H(A_i\mid L)
 &= I(Z:A_i\mid L)+H(A_i\mid Z L)\\
 &\ge n+H(A_i\mid Z W A_D A^+_J)-o(n)\\
 &\ge n(1+x_i)-I(A_i:A^+_J\mid Z W A_D)-o(n).
\end{aligned}                                                     \tag{7}
$$
Use (3) with $i$ last at the base in a set containing it and
$I(Z:W A_{\mathcal V})=o(n)$. For each $j\in J\cap N_i$ all
members of $J$ and $i$ lie in $N_j$. Hence $P_j\subseteq D$ and
$S(E_j\mid Z W A_D)=o(n)$ by (5). The information subtracted in
(7) is at most $S(E_J\mid Z W A_D)\le n x(J\setminus N_i)+o(n)$.
This proves the general controller bound.

For (2) take $i\in B$ and $a=x((J\cap B)\setminus N_i)$. The
same information is at most
$$
                 n(a+\min(s_B-b,s_C-c))+o(n).                    \tag{8}
$$
There are two separate estimates.

* First take the switched words inside $C$. Their information
  about $A_i$ given $Z W A_D$ is at most
  $I(A_{B\setminus J}:R E_C\mid W)$ by the chain rule and
  data processing, hence at most $n(s_B-b)+o(n)$ by (6).
  The contribution from $J\cap B$ is at most $na+o(n)$ by
  (5) even given the extra classical words.
* Instead measure $i$ last. The information is at most
  $S(E_i\mid Z W A_D)$. Keep just the conditioning words in
  $D\cap P_i\cap B$. Adding the missing words in $P_i\cap B$
  reduces entropy by at most $na+o(n)$, the cost of their quantum
  shares. Indeed purify the measured systems by enlarging the
  other side and refine to rank-one outcomes to bound their
  information by their initial entropy, conditionally on each
  classical record. Now add $A_{P_i\cap C}$, reducing entropy by
  at most $I(A_{C\setminus J'}:R E_B\mid W)$ for any $J'$
  containing $i$, since $P_i\subseteq\bar J'$. By (6) this costs
  at most $n(s_C-c)+o(n)$. The resulting entropy is $o(n)$ by (5).

The minimum in (8) is at most $(s_B+s_C-1)/2$, hence at most
$(r_0-2)/2+o(1)$. This gives (2) and works for a group against
the union of the others at input rate two.

## A phase between sites that never switch together

First take qubits and rational parameters. Pick $d$ with
$m_i=d x_i$ integral. Write $m=\sum_i m_i$. Matrices on the
controllers use blocks of $m_i$ rows. Choose an $m$ by $d$
matrix $M$ whose selected rows $M_J$ are invertible for each
$J$. Take a symmetric matrix $\Gamma$ with blocks $\Gamma_{ij}$
zero whenever $j\in N_i$, including the diagonal.

For independent source groups choose $H_B$ with $l_B$ columns,
$M_B=H_B D_B$, and require
$\Gamma_{BC}=H_B F_{BC} H_C^\top$ for distinct groups. Internal
blocks need only obey the restriction to pairs that never switch
together. Put $u_B=H_B t_B$. For independent uniform $p$ of length
$d$ and $t_B$ of lengths $l_B$, steer the following vectors on
reference and controllers from the input lab.
$$
 2^{-m/2}\sum_a
 (-1)^{u\cdot a+\sum_{i<j}a_i^\top\Gamma_{ij}a_j}
           |X_{p+M^\top a}\rangle_R |a\rangle_E .               \tag{9}
$$

Averaging over $t_B$ retains coherences only between indices with
identical $H_B^\top a_B$ in each group. Then the cross-group phases
cancel and the reference indices agree. Averaging over $p$ gives
the maximally mixed reference and independent states at the
groups. In each group mix the equal superpositions within the
fibers of $H_B^\top$ twisted by internal phases, weighted by
fiber sizes. This needs rank at most $2^{l_B}$. Supply a
purification at 0, independently for each group. The input lab
can realize (9) with word $(p,t)$ by the
[ensemble measurement](https://doi.org/10.1016/0375-9601%2893%2990880-9).
For an average $\rho=\sum_w\tau_w$ measure the transposes of
$\rho^{-1/2}\tau_w\rho^{-1/2}$ on its purifying system in
Schmidt coordinates on the support.

The off controller measures its index $a_i$ in the standard
basis. On controllers use Fourier measurements with outcomes
$b_i$. There is no quadratic term internal to $J$. Summing Fourier
signs leaves just the standard reference index shown below.
The base and switched answers are
$$
             y=p+M^\top a,\qquad
             y=M_J^{-1}(b_J+u_J+\Gamma_{J\bar J}a_{\bar J}).
$$
Given any input word in the Bell test all controller outcomes
are equally likely. Each full record therefore has effect a
fixed multiple of the answer projector. On any input and
conditional on the answer, the raw words $w_v$ are uniform on
one relation $\sum_v L_{\sigma,v} w_v=y$ with setting $\sigma$.
The input matrix has a common right inverse
$U\kappa=(\kappa,(D_B\kappa)_B)$. At controller $i$ the rank is
$m_i$ in the base and when active. Otherwise it is the rank of
$\Gamma_{Ji}$.

For a square in cyclic order use $d=2$, rows
$(1,0),(0,1),(1,0),(0,1)$ and unit phases on 13 and 24.
With one common source take $H=M$. For setting 12 decode
$(b_1+t_1+a_3,b_2+t_2+a_4)$. Site 3 still contributes to
coordinate one and site 4 to coordinate two.

## Hiding the setting with a fixed table

If the minimum coefficient rank at $i$ is $r$, append $d-r$
uniform pad bits $k_i$ to the controller word. Add
$U\sum_i T_i k_i$ to the input word using hidden common
randomness, where the columns of $T_i$ complete every
$[L_{\sigma,i}\ T_i]$ to full row rank. Uniformity on the
augmented relation persists. In the square example each site
uses one pad bit in the other coordinate.

Repeat the same code for all blocks, stacking words in matrices
$W_v$ by columns. For each lab use a shared uniform invertible
row transformation $G_v$, independent across labs. Send
$\widehat W_v=G_v W_v$. The controllers jointly convey the list
$Q=(L_{\sigma,v}G_v^{-1})_v$. Use fresh
[private simultaneous messages](SENDERS.md) on just the switch
bits, with arbitrary table entries outside the promise. Permute
each bit independently. Have one controller send the table
in those coordinates masked at each cell by independent uniform
pads, one from each controller. Each reports its permuted index
and pads for its slice. Only the chosen cell opens. Every other
cell lacks a fresh pad. Even conditioned on all original data,
the transcript of this step depends only on $Q$. It costs a
constant independent of block count, with $2^k$ table cells.

For any setting, $Q_v$ are independent uniform full row rank
matrices. Conditional on them and the answers $Y$, the words
are uniform on $\sum_v Q_v\widehat W_v=Y$. This proves full
simulation. With one word missing all the others are uniform
even given $Q$, since the missing coefficient is onto. The
same holds after the table step.

## Choosing the matrices

All ranks below are attainable at once. For each test exhibit a
nonzero minor polynomial in the free entries, multiply them and
choose the field large enough. If a field extension is used,
expand the block size as explained below.

* For a common source take $H=M$, and for independent pairs take
  identity matrices $H$. Choose generic $M$ and free phase blocks
  on all pairs that never switch together. Each $M_J$ can separately
  be set to the identity. For $i$ off in $J$ the rows of $\Gamma_{Ji}$
  on $J\setminus N_i$ are free, so its rank can reach
  $d\min(x_i,x(J\setminus N_i))$. With pads the controller cost is
  $d(x_i+1-h_i)$.
* For arbitrary independent groups take $l_B=d\max_J x(J\cap B)$.
  The selected rows of the block diagonal matrix of $H_B$ can be
  made independent for each $J$. Choose the stack of $D_B$ as a
  right inverse for these rows for that test. Thus $M_J$ is
  generically invertible. Use phases within groups only. Rates
  $1+x_i-h_i(B)$ follow.
* For two groups with fixed contributions, use $db,dc$ separate
  input columns in the two parts of $M$. Start with those restricted
  matrices for $H_B,H_C$. For $0\le\delta\le h_i-h_i(B)$ append
  $d\delta$ columns $U_B$ supported at $i$ to $H_B$ and as many
  $V_C$ supported on $C\setminus N_i$ to $H_C$, ignoring them
  when forming $M$. Put $\Gamma_{BC}=U_B V_C^\top$. In $J$ omitting
  $i$, its cross rows can carry the lesser of $d\delta$ and
  $d x((J\cap C)\setminus N_i)$ distinct coordinates. The free
  internal rows can carry further coordinates. This gives rank
  at least $d(h_i(B)+\delta)$, reducing the word at $i$ by
  $d\delta$ bits at input rate $2+2\delta$. Other controllers
  retain their internal ranks.

For the five-controller example use three qubits per block.
The rows of $M$ are $100,010,110,001,001$. Use phase 45.
For the second row below add phase 15 and append the corresponding
coordinate columns at both groups. The entries include the pads
and omit the fixed table cost across repetitions.

| Phase pairs | Input | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| 45 | 6 | 4 | 4 | 4 | 3 | 3 |
| 45 and 15 | 8 | 3 | 4 | 4 | 3 | 3 |

## Alphabets and rounding

For an arbitrary finite abelian $G$ use the symmetric
nondegenerate character pairing $\chi$ from cyclic factors,
with matrices over the integers modulo the exponent of $G$.
Use $|F_v\rangle$ proportional to $\sum_z\chi(v,z)|z\rangle$
on the reference, so the base input vectors are their conjugates.
In (9) replace the sign by
$\chi(a,u)\prod_{i<j}\chi(a_i,\Gamma_{ij}a_j)$ and replace
$X$ by $F$. On controllers measure in the $F$ basis.
The switched answer is
$M_J^{-1}(b_J-u_J-\Gamma_{J\bar J}a_{\bar J})$.
Use $U\kappa=(\kappa,(-D_B\kappa)_B)$ and subtract the $U$ image
of the sum of pad contributions at the input.

For each prime divisor choose generic matrices in a large finite
extension of that prime field with a common extension degree.
In a basis $\omega$ use ordinary multiplication matrices $R$
for linear maps. For phases let
$S_{ab}=\lambda(\omega_a\omega_b)$ with any nonzero linear
functional to the prime field. This is nonsingular and $S R(z)$
is symmetric. Use $(I\otimes S)R(\Gamma_{ij})$ for phase blocks.
Transposes then reverse correctly, and ranks multiply by the
extension degree. For the cross block use $(I\otimes S)R(U_B)$
and $R(V_C^\top)^\top$ as the two appended matrices.
Combine free entries by the Chinese remainder theorem, forming
the products over the full ring. Full row rank modulo every
prime gives right inverses over the ring by selecting a unit
minor at each prime power. Invertible row masks still act
transitively on all such coefficient matrices.

For pad columns use a second extension after fixing the code.
Each rank test has a nonzero completion minor, so the same
extra columns work for all settings over a large enough field.
This is just a number of parallel copies of the first code
plus ordinary linear maps on the pads.

Complete any partial block with independent maximally mixed
systems. The dummy outcomes are uniform and independent of the
setting and other answers. For irrational parameters fix the
choices of sets attaining all maxima and minima. On each such
bounded rational polyhedron all target prices are affine.
Time share its rational vertices, rounding block sizes within
a constant. The effect identities persist on entangled inputs.

## Allowing some leakage

If the **setting is public**, permit the observer missing word
$i$ to learn up to $\lambda_i n+o(n)$ bits about the uniform
test answer. With one common source or independent pairs at (1),
the input price stays unchanged, and the exact controller rates
are
$$
                x_i+\max(0,1-h_i-\lambda_i).
$$
In (7) replace the first $n$ by $(1-\lambda_i)n$, retaining
also the bounds $1-\lambda_i$ from the base and $x_i$ from
correctness alone. Conversely use just
$d\max(0,1-h_i-\lambda_i)$ pad letters and complete to rank
at least $d(1-\lambda_i)$. On the uniform test the words are
independent uniform tuples, since the input coefficient is onto.
With one word missing the answer is uniform on a translate of
its coefficient image. The rank bound gives the required image
size, also on each primary component of a finite abelian group.
The missing-word record depends on the answer only through this
coset, so the same leakage bound holds under arbitrary answer
distributions. At positive leakage we do not assert hidden settings.

For groups at input rate two replace $h_i$ by $h_i(B)$. In (2)
retain the input price and require
$
 r_i\ge x_i+\max(0,1-h_i-\lambda_i),\qquad
 r_i+(r_0-2)/2\ge1+x_i-h_i(B)-\lambda_i .
$
Use (8) and reduce the same controller's pad at each point on
the original segment, keeping its length nonnegative.

## More storage

Write $q_i$ for arbitrary controller budgets. From (3) each
$\Delta_J=q(J)-1$ is nonnegative. Put
$$
 \Delta_i^*=\min_{J\ni i} \Delta_J,\qquad
 \omega_{JL}=\min\left(\Delta_J,\Delta_L,\sum_{u\in L\setminus J}\Delta_u^*,
                         \sum_{u\in J\setminus L}\Delta_u^*\right).
$$
For $i\notin J$ let $c_{iJ}$ be the fractional cover cost of
$J\cap N_i$ by singletons costing $q_j$ and by $J\cap L$
for $i\in L\in\mathcal H$, costing $\Delta_J+\Delta_L+\omega_{JL}$.
Then
$$
         r_i\ge 1+q_i-\Delta_i^*-q(J\setminus N_i)-c_{iJ}.
$$
Indeed in (3) take $i$ last for least surplus. This leaves
at least $q_i-\Delta_i^*$ bits of word entropy per qubit given all
other base words and $W$, and bounds its dependence on the
other base words by $\Delta_i^*$ per qubit. Conditioning also on $Z$
changes the bounds by $o(1)$. For any $T\subseteq J$ take it
first in the switched chain. Its entropy given $ZW$ and base
words outside $J$ is at most $\Delta_J$ per qubit asymptotically.
Intersect the records for $J,L$ as before. For every subset of
$J\cap L$ the same entropy given $Z W A_D$ is bounded by
$\Delta_J+\Delta_L+\omega_{JL}$ per qubit. Use the chain rule on either
disjoint remainder to get the last term. Also, put the whole
remainder $T=J\setminus L$ last in (3), getting
$S(E_T\mid W A_{\bar T})\ge n(1-q(J\setminus T))-o(n)$.
Thus the dependence of that remainder on the other words costs
at most $\Delta_J$ per qubit. Exchange sets for $\Delta_L$.

Trim any fractional cover to exact unit coverage by splitting
weights over subsets at the same cost. Expand all set entropies
in the same order. Each conditional entropy given all earlier
systems is at most that given just the earlier ones of its set.
Exact unit coverage makes the comparison valid even with negative
quantum conditional entropies. Thus the cover cost bounds the
entropy on $J\cap N_i$. Repeat (7) with these estimates.

For all $t$-sets with $2\le t<k$ and $q_i=1/t+\eta$, this gives
$1+1/t-(t-1+3t^2/(t-1))\eta$ by using all single replacements
of a member of $J$ by $i$ at weight $1/(t-1)$ each. The exact
tradeoff with spare storage is open here, as is simultaneous
improvement for several controllers in (2).

## Checks

Run `./check.sh private_switches switches`. The
[finite checks](../checks/private_switches_check.py)
test the triangle rule on all 814 labelled simple graphs without
isolated vertices on two through five vertices. They verify
the averaged state, all conditional sign vectors and pad ranks
for both rows of the five-controller example. They also check
the Fourier calculation for two switches on the cyclic group of
order six. These examples do not prove the general bounds.
