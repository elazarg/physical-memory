# Four ticks and exactly one extra question

The [four-tick result](FOUR-TICKS.md) allows any number of untimed
operations. On a round sphere, narrowing a unit interval for the
radius to width $2^{-b}$ takes **exactly $b+1$ yes-or-no questions**
in the setting below. Two questions can halve the uncertainty,
but no single program, however long, can cut the interval exactly
in half.

Fix a dimension $d\ge2$, ordinary time, a round sphere of unknown
radius $1\le R\le 2$ and a thread at rest issuing four instructions
one time unit apart. Use units in which the signal speed is one.
All other threads and registers can move freely. All signals arrive.
Each question asks about the possibility of a specified list of
read values of a finite program with this clock. The required answer
to the measurement problem is any interval of length at most $2^{-b}$
containing $R$. No alignment to a binary grid is required.

**Theorem.** For integer $b\ge1$ the optimum worst-case number of
adaptive questions is $b+1$. One can compute the programs in
advance for the entire decision tree. The upper bound needs only
write, read, write, read on the clock, with distinct bits.
Every strategy, even with arbitrary instructions at the four ticks,
needs at least
$$
                   \left(\frac1{4d}-o(1)\right)
                      \frac{b^2}{\log_2 b}
$$
operations in total on some input. For some pairs separated by at
least the stated scale, even one distinguishing program needs at
least $(1/(2d)-o(1))b/\log_2 b$ operations. These bounds count all
operations including the four on the clock. The estimates are as
$b\to\infty$ with $d$ fixed. The effective upper bound on program
length below gives no useful growth rate.

**If the spacing is adjustable, one fixed program suffices for
all accuracies.** The following are optimal worst-case question
counts. The last column counts reads and writes, treating the
choice of clock spacing as free. Precision of that setting matters.

| Allowed tick spacing | Questions | Total operations |
|---|---:|---:|
| Always one | $b+1$ | $\Omega(b^2/\log b)$ |
| Any positive rational, chosen per question | $b+1$ | $\Theta(b)$ |
| Any positive real, chosen per question | $b$ | $\Theta(b)$ |

## An effectively dense set of thresholds

Use the parameter $z=\tan(1/(2R))$, decreasing in $R$. We work
on the branch $0<1/R<\pi/2$, so $0<z<1$. The interval
$I=[\tan(1/4),\tan(1/2)]$ corresponds to our range of radii.

Take any finite strict order of free events with four distinguished
elements $Q_i$ in a chain. Ask for it together with the constraints
$$
                    A_0\ll Q_0,\quad Q_1\ll A_1,\quad
                    A_2\ll Q_2,\quad Q_3\ll A_3
$$
at the four clock ticks $A_i$. The [paired bit construction](FOUR-TICKS.md#from-reads-to-four-inequalities)
tests exactly this. Given a strict placement, put the extra bit
operations close enough to their free marks on the indicated sides
and place each bit with its writer. The converse follows from the
returned ones and the strict gaps on the free threads.

Each answer is open in $z$ by strictness. It is also **increasing**.
Use angle time, with zero at the second tick. In the projective
coordinate $\tan(t/2)$ on the circle of clock rays, where $t$ is
now angle time, the ticks lie at
$$
                    -z,\quad 0,\quad z,\quad \frac{2z}{1-z^2}.
$$
Divide by $z$. This is a conformal change of coordinates on the
cylinder. In the three coordinates $(U,V,W)$ at the clock pole the
null form is $-(U+W)(U-W)-V^2$. Rescale $U+W$ by $z$ and $U-W$
by $1/z$, fixing $V$ and the spatial complement. The ratio
$V/(U+W)$ becomes $\tan(t/2)/z$. Use the lift fixing the second
tick. The first three now agree for every $z$. The fourth moves
strictly later as $z$ increases. Thus the same free events in
this chart still satisfy everything. The only relaxed constraint
is $Q_3\ll A_3$.

For **any** $0<z_1<z_2<1$ some such test passes at $z_2$ and fails
at $z_1$. Otherwise copy all growing prefixes of a dense sample
in the second world into the first with the displayed constraints,
using the ticks themselves as the four source samples before the
small perturbation. The [compactness for a round target](FOUR-TICKS.md#a-round-target)
and the [first cross ratio inequality](FOUR-TICKS.md#the-invariant-of-four-events)
give $H(z_2)\le H(z_1)$. But $H(z)=(1+z^2)^2/16$ is strictly
increasing. So the nonconstant answers are tests $z>c$ with a
dense set of thresholds $c$.

The next section shows how to decide each such test at rational
$z$ by real polynomial inequalities. Enumerate the orders until
one separates two rational points in the desired gap. The search
terminates. Moreover, the thresholds themselves are real
algebraic by [quantifier elimination](https://lall.stanford.edu/ee464/lectures/positivstellensatz.pdf#page=5).
Divide the **radius** interval $[1,2]$ into $N=2^b+1$ equal
pieces. About each internal division point choose a threshold
within $(2^{-b}-1/N)/3$ in radius. This is effective since we can
compute arbitrarily accurate rational bounds on the tangent and
take two rational $z$ values inside the required gap. No new piece
has length greater than $2^{-b}$. Binary search on these $N-1$
ordered tests takes at most $b+1$ questions. These are questions
to a possibility oracle. Actual runs supply no such oracle for
negative answers.

## Describing all strict placements

Besides the clock use $n$ free marks. Center the clock at a fixed
spatial pole by a rotation. Use stereographic coordinates for each
free spatial point $x_i$ and write its angle time as
$2\arctan u_i+2\pi k_i$, $k_i$ an integer. The ticks use sheet
zero and the rational coordinates in $z$ above. Avoid the missing
spatial and temporal poles on free marks by a small perturbation.
At most $n+1$ sheets are occupied. One can shorten every gap in
the ordered sheet numbers larger than two to two, keeping sheet
zero fixed. Sheet differences of two or more already force strict
precedence. Thus $|k_i|\le 2n$ suffices.

For a pair, the sheet numbers and the order of the $u_i$ give the
sign of elapsed time and whether its absolute value is at least
$2\pi$. For a positive difference $\Delta<2\pi$ from $i$ to $j$,
the sign of $\sin\Delta$ is that of
$(u_j-u_i)(1+u_i u_j)$. If $\pi<\Delta<2\pi$ the later mark has
heard the earlier. If $0<\Delta<\pi$ compare $x_i\cdot x_j$ with
$\cos\Delta$. A larger dot product means a strict reach. This is
rational in the variables since
$$
              \cos\Delta=1-\frac{2(u_i-u_j)^2}
                                  {(1+u_i^2)(1+u_j^2)} .
$$
Comparisons among the four ticks are automatic. In all other
comparisons we can avoid equality and multiples of $\pi$ by
perturbing free marks. For each fixed $z$ the excluded polynomial
zero sets have empty interior. Clearing denominators gives the
promised decision method.

The **same** $O(n^2)$ bounded degree polynomials in $(d+1)n+1$
variables work for *every* assignment of sheet numbers. On a
component of their common nonvanishing set, the list of orders
over all allowed sheets is constant. Add the endpoint polynomials
for the parameter interval and restrict to its interior.
[Warren's bound on components](https://web.math.princeton.edu/~nalon/PDFS/tools1.pdf#page=13)
gives at most $(C_d n)^{(d+1)n+1}$ components. Permutations of
free marks act freely on these components because the strict order
of the $u_i$ is fixed. Components in one orbit have the same
projection onto the parameter axis, an interval. Their possible
labelled orders are permutations of one another. Cut the axis at
the endpoints of these projections, keeping singleton cells too.
By division by $n!$, there are at most
$$
                      2^{d n\log_2 n+O_d(n)}
$$
cells on each of which the whole profile through $n$ free marks
is constant. The two endpoints of $I$ cost two further singleton
cells. One can always add dummy free marks. There is no extra
factor for enumerating sheet assignments.

## From arbitrary programs to strict placements

A program of $m$ operations has at most $2m$ free marks besides the
ticks, by the [separator construction](PATTERNS.md#proofs).
There is one detail because we cannot delay the timed reads.
Keep the four issues fixed, delay free reads slightly and advance
free writes slightly, preserving strict comparisons and landing
orders. Use generic small changes so the only remaining ties between
landings and views are between two timed operations. A view here is
the last event on the register line that can reach the read.
Landings on one register are distinct by the execution rule. Two
timed views on that line are distinct by strict increase of arrivals.

At a tie the landing must count as visible. The two issues are at
the same clock site, the write earlier than the read. The tied event
on the register lies halfway in time, at a positive spatial distance
equal to half the gap. Place a separator at that same time slightly
**closer** to the clock along a shortest path. The write now reaches
the separator strictly and the separator reaches the read strictly.
This preserves strict relations to other marks for small enough
changes. Indeed every other issue on this register has its landing
or view strictly on one side of the tied event. Its comparison with
that event is already strict, and there are only finitely many. All other separators are chosen as usual between consecutive
landings and views on each register. The new separators on each line
remain in strict timelike order, so free register paths can visit
them. In any copy the comparisons to the separators keep the order
of all landings and views, with a tied landing placed before its
view. This preserves forwarding and the read values.

Perturbing the free marks makes all other comparisons strict.
For any fixed question we can therefore take the union of the
successful strict patterns, a finite list. Each is described by
rational polynomial inequalities on $0<z<1$ before imposing the
restriction to $I$. Thus the yes set is semialgebraic over the
rationals on that branch. Every answer up to $m$ operations is
constant on the cells above with $n=2m$. For fixed $d$ the number
$K_m$ of profiles is at most $2^{2dm\log_2 m+O_d(m)}$.

## Why the extra question is necessary

Every interior boundary of a yes set is an algebraic number in
the $z$ coordinate. In the radius coordinate **none is algebraic**.
Indeed, if both $R$ and $z$ were algebraic then
$$
               e^{i/R}=\frac{1+i z}{1-i z}
$$
would be algebraic, contrary to the
[Hermite–Lindemann theorem](https://isa-afp.org/browser_info/current/AFP/Hermite_Lindemann/Hermite_Lindemann.html)
at the nonzero algebraic argument $i/R$.

A tree of depth $b$ has at most $2^b$ leaves. Each returns one
interval of length at most $2^{-b}$. To cover $[1,2]$ all those
intervals would have to have full length and disjoint interiors.
In particular, the midpoint $3/2$ is a boundary between leaves.
But all questions anywhere in this finite tree have constant
answers in a common neighborhood of $3/2$. This is a contradiction.
For example, at $b=1$ we may test near $4/3$ and $5/3$, but
cannot bisect exactly. This proves the question count.

## One program if the spacing is adjustable

Pick a nonconstant test from the threshold construction with
$0<c<1/5$. It has a real algebraic cutoff $c$. Set
$\theta=2\arctan c$. This is a fixed computable number, with
$0<\theta<2/5$. At spacing $s$ the very same test now asks
$$
                  \tan(s/(2R))>c
           \quad\Longleftrightarrow\quad R<s/\theta ,
$$
provided $0<s/R<\pi/2$. This follows by scaling all times and
distances by $1/s$. For any desired cut $q\in[1,2]$ take
$s=q\theta$. The branch condition holds uniformly. Exact bisection
therefore costs $b$ questions, the minimum by the leaf count.
Only the spacing changes. The whole program and the specified
read answers stay fixed.

With rational settings use a slightly finer grid to give more
room for error. Divide $[1,2]$ into $2^{b+1}$ equal pieces.
For each internal cut $q$ choose a dyadic $s$ within
$\theta\,2^{-b-3}$ of $q\theta$. All spacings are less than
one. Consecutive cuts $s/\theta$ are still in order and less
than $2^{-b}$ apart, including the two endpoint intervals.
Binary search takes $b+1$ questions with **$b+O(1)$ fractional
binary places** in the spacings.

To see that $b$ questions cannot suffice even with arbitrary
positive **algebraic** spacings, consider one such setting $s$.
Near $R=3/2$ write $s/R=2\pi k+\alpha$ with $0<\alpha<2\pi$.
The residual angle at the midpoint is not a rational multiple
of $\pi$, by Hermite–Lindemann. Thus $k$ and the sheets for
the four ticks are locally constant and the tangent half-angle
coordinates of the ticks are rational functions of
$z=\tan(\alpha/2)$ with no pole there. Use the sheet argument
above with the four fixed sheet numbers. Extra free sheets
outside their range still need gaps of at most two, and there
are only finitely many numbers inside the range. The same tie
argument applies. Hence any boundary there would make $z$ algebraic
and therefore $e^{i s/R}$ algebraic at $R=3/2$, a contradiction.
Every finite adaptive tree still has a constant transcript near
the midpoint.

The operation counts follow since the adjustable constructions
repeat a program of constant size and there are always four
clock instructions per question. This comparison charges no
operations for specifying or realizing the clock settings.

## Counting the cost

Use a grid of $2^{b-1}+1$ parameters at spacing twice the requested
accuracy. If $2dm\log_2 m+O_d(m)<b-1$, two parameters agree on all
programs of at most $m$ operations. This gives the single-program
bound. As in [RESOLUTION](RESOLUTION.md#the-cost-of-asking-several-questions),
partition the grid by the profile through $m$. Inside one class all
questions costing at most $m$ can be removed from an adaptive tree.
For a class of size $h$ the average depth in remaining questions is
at least $\log_2 h$ by the binary prefix bound. Averaging by class
size, convexity gives a mean of at least $b-1-\log_2 K_m$ questions
costing more than $m$. Sum this for $1\le m\le b/(2d\log_2 b)$.
A question is charged at most its cost. This gives the stated
total bound even for the uniform average over this grid.

**How much control of the clock is needed?** Suppose all the
available spacings lie in a single menu $S_b\subset(0,1]$ of
cardinality at most $2^q$, fixed before the first answer. Here $q$
may depend on $b$ and the choices from the menu may be adaptive. For each spacing the cell count
above still holds since $R\mapsto\tan(s/(2R))$ is monotone on
this range. The common subdivision uses the **union** of all cut
points, so the logarithm of its size grows by at most $q+O(1)$.
Repeat the sum with $B=b-q$ in place of $b$. When $B\to\infty$
the worst total cost is at least
$$
                \left(\frac1{4d}-o(1)\right)
                   \frac{B^2}{\log_2 B}.
$$
In particular a total of at most $Cb$ operations requires
$\log_2|S_b|\ge b-O_{d,C}(\sqrt{b\log b})$. Take $q=\log_2|S_b|$.
For large positive $B$ the bound gives $B^2=O_{d,C}(b\log b)$.
This measures the size of the common menu. A deterministic rule
can compute a setting from earlier answers without sending any
description of it. The dyadic upper bound uses $b+O(1)$ fractional
binary places. The restriction to bounded spacings
matters because a long wait can encode many turns.

These are written arguments. Run `./check.sh four_ticks` for finite
checks of the coordinate signs, compression of sheets, matching
three ticks, the monotonicity formula, the exceptional separator
and the interval lengths in the search.
What is the cost of the shortest program for a threshold in a
given gap? Can one construct such programs with polynomially many
operations in $b$?
