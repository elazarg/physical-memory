# How many sites does private delivery take?

One fully informed sender has $n$ bits. All assignments are possible.
Reader $i$ should know exactly bit $i$. More precisely, after each
possible record it must still consider **every** assignment with
that bit fixed possible. The sender may use private randomness.
We prescribe individual and common knowledge of the inputs. We impose
no condition on what readers can infer by pooling their records.

All parts stay at rest. The sender releases all messages at time zero.
The registers immediately broadcast their bits. Travel time is distance,
signals always arrive and receipt at the deadline counts. Each reader
sees only the labelled replies already received. Sites and codes are
fixed across inputs. Several registers can occupy one site.

There are two different costs. A **site** is a distinct position used
for one or more registers. A **bit** is one one-bit register.
[On a line](DISCLOSURE.md#back-to-the-geometry), with one common
deadline and distinct sites of readers within reach, both minima are
$2n-2$ for $n\ge2$. Here are costs in three-dimensional Euclidean
space, allowing different deadlines.

* For $n\ge7$ the **worst possible minimum number of sites** among
  feasible instances is exactly $\lfloor n^2/4\rfloor$.
* The construction showing sharpness also gives separate exact costs
  in bits. With eight readers the fewest sites are 16. With that
  limit we need 28 bits. Allowing more sites reduces the minimum to
  20 bits.
* With a common deadline $2n-2$ bits always suffice in any Euclidean
  dimension. The quadratic cost really uses different deadlines.

With no site budget and one launch at zero, the [worst minimum
number of bits](BIT-COST.md) is $\binom n2+1$ in every Euclidean
dimension at least two. Its extremal layouts have their own exact
[tradeoff with sites](BIT-COST.md#trading-sites-for-bits).

With several release dates the [line tradeoff](POOLING.md#the-exact-tradeoff-on-a-line)
gives the minimum bits for separate words, including unequal deadlines.
The same bit count works when any contiguous group compares records.
Testing every pair can change even feasibility.

## A bound independent of geometry

An audience is the set of readers that hear a reply. We need, for
each **ordered** pair of different readers, an audience containing
the first and omitting the second. Otherwise the second sees everything
the first sees. Conversely, by [the coin criterion](DISCLOSURE.md#the-two-tests)
this condition suffices. Split each reader's bit into shares of the
given parity, one on each channel it hears. Any other reader misses a
share. Use independent choices for different bits.

This is a *completely separating system*. Delete audiences while the
condition still holds. [Patkós, Tichler and Wiener, Theorem 3.7](https://www.renyi.hu/~patkos/pac71.pdf#page=6)
bounds the size of every resulting inclusion-minimal system by $2n-2$
for $2\le n\le6$ and by $\lfloor n^2/4\rfloor$ for $n\ge7$.
In particular we can keep this few **actual sites** from any working
layout and re-encode there. No assumption about the shapes of the
regions is needed.

Their Lemma 3.1 gives a matching abstract family with rows and
complements of columns. We need to realize those audiences physically
and prove that **no other positions in space** can serve more cheaply.

## Why one common deadline is cheaper

Let $n\ge2$ and let the readers at distinct points $x_i$ in Euclidean
space be within reach of $p$ by their common deadline $T$. Pick a unit
vector $u$ giving distinct projections of these finitely many points.
For each $i$ take a register in each of the directions $u,-u$ from
$x_i$, at a distance $r\ge0$ chosen so that
$$
                \|p-(x_i\pm ru)\| + r = T .
$$
Existence follows by continuity and growth to infinity. The two
distances can differ. At the plus site a reader with smaller projection
is farther away than $r$, hence misses the reply. At the minus site
every reader with larger projection misses. Split the bit between these
two sites. The two extreme readers each have a site private to them,
so one bit each suffices. If $r=0$, that site is already private.
With strict reachability all intended receptions can be made strict
by approaching the reader a little, keeping the finitely many strict
misses. This proves the bound of $2n-2$.

For example, if the readers are collinear in the plane, a perpendicular
ray at each reader gives a site heard only there. Then $n$ bits are
both sufficient and necessary. Restricting register sites to the
line itself gives the [larger cost](DISCLOSURE.md#back-to-the-geometry).

## An array forced by travel times

Take $a\ge2$ readers $A_1,\ldots,A_a$ and $b\ge3$ readers
$B_1,\ldots,B_b$, with $a+b=n$. We will arrange these three properties.

1. For each pair $i,j$ there is a site heard by $A_i$ and missed by
   $B_j$. Call such a site a site of cell $(i,j)$.
2. No site can serve two different cells. Thus a cell $(i,j)$ has
   audience *exactly* $A_i$ and all $B$ readers except $B_j$.
3. Each $B_j$ also has a site heard by it alone.

Property 2 follows from disjoint small sets of directions. Put the
sender at the origin. A reader at $x$ with deadline $t>\|x\|$ hears
the site $\rho u$ for unit $u$ and $\rho>0$ exactly when
$$
 \rho+\|\rho u-x\|\le t
 \quad\Longleftrightarrow\quad
 F(u)=\frac{2(t-x\cdot u)}{t^2-\|x\|^2}\le 1/\rho.
$$
This follows by squaring. The right side forces
$\rho\le(t+\|x\|)/2<t$. Every form $F(u)=\alpha-w\cdot u$ with
$\alpha>\|w\|$ is obtained by setting
$$
 (t,x)=\frac{2(\alpha,w)}{\alpha^2-\|w\|^2}.
$$

Let $M=\max(a,b)$, $\delta=1/(4M^2)$, $s_i=i\delta$ and
$r_j=j\delta$. Use these forms, writing $u=(u_x,u_y,u_z)$.
$$
\begin{aligned}
 F_{A_i}(u)&=3-s_i u_x-\tfrac12(1-s_i^2)u_z,\\
 F_{B_j}(u)&=2+r_j u_y+\tfrac12(1-r_j^2)u_z .
\end{aligned}
$$

Along a direction there is a cell $(i,j)$ site exactly when
$F_{A_i}(u)<F_{B_j}(u)$. Put $q=s_i^2+r_j^2$ and
$v_{ij}=(s_i,r_j,1-q/2)$. The condition becomes
$$
 u\cdot v_{ij}>1
 \quad\Longleftrightarrow\quad \|u-v_{ij}\|<q/2 ,
$$
since $\|v_{ij}\|^2=1+q^2/4$. Each such set of directions is
nonempty. Take $u=v_{ij}/\|v_{ij}\|$ and choose $1/\rho$ strictly
between the forms. The centres are separated by at least $\delta$
in their first two coordinates and each radius is at most
$M^2\delta^2=\delta/4$. The sets are disjoint. The origin itself is
heard by everyone. This proves 1 and 2.

For 3 use the unit vector in direction $(0,-r_j,-1)$. Among the $B$
forms the unique minimum is at $j$, by completing the square in $r$.
It is less than 2 and the $A$ forms are greater than 3. Choose $1/\rho$
between the smallest and next smallest values. All chosen receipts
and misses have strict margins.

A single site per cell now gives $ab$ sites. Each $A_i$ sees its row
and each $B_j$ sees all but its column. These views are pairwise
incomparable since $a,b\ge2$, so private delivery is feasible.
At least one site per cell is required by the ordered pairs
$(A_i,B_j)$. Hence the cost in sites is exactly $ab$.
For $a=\lfloor n/2\rfloor,b=\lceil n/2\rceil$ and $n\ge7$ this
attains the general upper bound. The same construction works in any
higher dimension by adding zero coordinates. The direction bound
uses the whole Euclidean norm.

## Two exact costs in bits

For these same readers we have the following table. Each row gives
minima attained together, with independent uniform choices sufficient.
The last column counts possible histories over each fixed input,
without making a probability assumption in the lower bound.

| Site budget | Minimum one-bit registers | Minimum histories per input |
|---|---:|---:|
| Unrestricted | $ab+b$ | $2^{a(b-1)}$ |
| Exactly $ab$ sites | $b(n-1)$ | $2^{a(b-1)+b(b-2)}$ |

**Counting missed bits.** A fixed possible record at any reader
must coexist with $2^{n-1}$ assignments. The entire collection of
delivered bits determines the assignment, since each reader knows
its own bit. Thus every reader must miss at least $n-1$ delivered bits.
Ignore any bits heard by nobody.

Sum this bound over the $b$ readers of type $B$. One compulsory bit
per cell contributes $ab$ missed incidences. Every extra bit is missed
by at most $b-1$ of them. Indeed if some $A_i$ hears it, at most one
$B_j$ misses it by property 2. Otherwise some $B_j$ hears it. Thus the
extra bits number at least
$$
                 \frac{b(n-1)-ab}{b-1}=b .
$$
With only $ab$ sites **every** bit is in a cell, so contributes
exactly one missed incidence. This gives the second bound $b(n-1)$.

**Attainment.** Split each $A_i$ bit into $b$ bits of that parity
along its row. In the first case deliver the $B$ bits at their
individual sites. In the second case split bit $B_j$ into $b-1$
shares, one per column other than $j$, using at least two different
rows. Every unintended reader misses a share. All shares for a
particular bit sum to that bit. Independent choices per bit give
the stated counts.

**Counting histories.** First allow arbitrary sites. Fix a desired
final input and keep the $B$ bits fixed throughout. Start at any
possible history over it. In order $j=1,\ldots,b-1$, keep $B_j$'s
current record fixed and vary the $a$ input bits of type $A$
arbitrarily. Exactness makes all $2^a$ branches possible. Among the
registers visible to some $A_i$, only cell column $j$ may change.
Different branches must differ there, since the $A$ readers together
determine those $a$ bits. No later step changes this column. At the
last step hold $B_b$'s record fixed and return to the desired input.
The earlier columns still distinguish all $2^{a(b-1)}$ histories.

With exactly $ab$ sites the whole record outside column $j$ is seen
by $B_j$. We can therefore branch over all $n-1$ other input bits
at step $j$. Distinct choices must differ in that column and the
difference persists. At step $b-1$ also fix the $B_b$ bit to its
desired final value, so the last step can return to the desired input.
There are $(b-1)(n-1)-1=a(b-1)+b(b-2)$ free binary choices.
This proves the other bound. $\square$

## Checks and limits

Run `./check.sh private_bits`. The [checker](../checks/private_bits_check.py)
uses exact rational directions and the original path inequalities for
36 pairs of sizes. It verifies the information in both linear codes by
eliminating the random coordinates, also enumerating the small case
$a=2,b=3$. The arguments over all register positions and the lower
bounds are on paper. The site bound uses the theorem of Patkós,
Tichler and Wiener. No claim of priority is intended.

For the [plane with varying deadlines](BIT-COST.md#sites-in-the-euclidean-plane)
the worst minimum number of sites is $2n-2$ through $n=7$ for
$n\ge2$, and lies between $2n-2$ and $O(n^{4/3})$ in general.
The bit counts in the table concern the particular array above.
