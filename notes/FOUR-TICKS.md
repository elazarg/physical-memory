# Four timed instructions suffice and three can fail

Fix **one positive spacing** $s$ once and for all. One thread stays
at rest. It performs exactly four reads or writes, one each at

$$
                      0,\quad s,\quad 2s,\quad 3s
$$

on its clock. Its site and start date are free. There are no other
clocks. All other threads and registers can move freely. As usual
there is no bound on the size of the rest of the program. We know
which lists of **read values** are possible, without observing any
time, last value or landing order.

**Theorem.** With ordinary time over smooth connected closed
Riemannian spaces of spatial dimension at least two, two spaces
give the same answers exactly when they are **isometric**.

* This works for every $s>0$. It can be fixed before knowing either
  space, with no bound on how often a light ray might go around.
* On the class excluding round spheres, two timed operations suffice.
  One leaves the scale undetermined.
* On round spheres even three timed operations at *arbitrary* times
  in a given bounded interval can leave every sufficiently large
  radius possible. So four is sharp for the whole class.
* For the upper bounds it suffices to use fresh bits each written
  once and read at most twice.

For [sufficiently short runs of the clock](#four-instructions-when-the-geometry-changes)
one fixed sequence, **write, read, write, read**, suffices.
Even disjoint windows for the four dates work. With changing
geometry, four such windows on a fixed timelike arc recover the
whole causal order under the hypotheses below.

This answers the fixed resolution question of [ONE-CLOCK](ONE-CLOCK.md)
for ordinary time. Its argument with arbitrarily fine subdivisions
has the advantages of working in changing histories and giving a
stronger conclusion from one-way inclusion. On a spatial **circle**
even arbitrarily fine ticks in a bounded interval cannot in general
recover the size.

This is a written research proof. It uses the local rescaling argument
of [COLLAPSE](COLLAPSE.md) and the obstructions of [CUTPOINTS](CUTPOINTS.md).
The new issue is how to use just one ordinary instruction at a tick.
Each instruction compares the tick to a free event in **one direction**
only. The directions can be chosen to give upper and lower bounds on
the same geometric quantity, in separate programs.

## From reads to four inequalities

Adding unused writes to the clock thread shows that all the answers
without a clock are still available. So by [reconstruction](RECONSTRUCTION.md)
the two spaces are similar, including equality of dimensions. In
particular either both are round spheres or neither is. Signals
always arrive in these products. We can take both start dates to be
zero by time translation.

Choose one source site. Include the actual timed events $p_i$ at that
site in a countable dense sample $E$ with no null pairs. Here $i$
starts at zero. Prescribe independently at each tick one of the
following two inequalities between the target clock event $A_i$ and
the target copy $Q_i$ of $p_i$.

| Timed operation | Extra operation on the free thread for $p_i$ | Forced comparison |
|---|---|---|
| W, write 1 | read 1 **before** the free mark | $A_i\ll Q_i$ |
| R, read 1 | write 1 **after** the free mark | $Q_i\ll A_i$ |

For any finite prefix including the $p_i$, copy its strict order
by [the bit construction](ONE-CLOCK.md#putting-the-clock-into-a-program).
Use a free thread per sample, including the $p_i$. For the source
execution move each of the latter marks a little later in row W,
earlier in row R. For a finite prefix this preserves every strict
comparison. Put the extra operation strictly between the tick and
the moved mark, using a separate fresh bit at its writer. Unused
groups of operations can be filled with dummy writes. In any
successful target run the groups leave an open gap for each free
mark. The read of 1 requires a causal path from its sole writer.
The strict step between operation and mark gives the indicated
timelike comparison even if a signal arrives exactly at a read.

We obtain placements $\Phi_n$ of growing prefixes with $Q_i=\Phi_n(p_i)$.
The target site and the placements may depend on $n$ and on every
one of the choices of W and R. No limit argument will identify
placements from different programs. We can also use just a subset
of the ticks and fill the others with unused writes.

## Limits of the free marks

Here are the two forms of compactness we need. In each case the
$\Phi_n$ place growing prefixes of a dense sample and preserve
timelike and spacelike pairs strictly. The dimensions are equal
and at least two. For the moment forget the $A_i$.

1. For a nonround source, after target time translations and a
   subsequence the copies of all samples converge to their images
   under one conformal diffeomorphism. This map scales all time
   differences by the ratio of the spatial diameters.
2. For a round sphere as target, the same convergence holds after
   **conformal automorphisms of the target**. All these maps
   preserve time orientation. The limiting map need not scale time
   differences by a constant.

In both cases a strict limit on one open patch suffices. Once one
sample stays bounded in target time, every sample does, by finite
chains of spacelike steps. Take a subsequence by compactness.
The limit takes timelike precedence to weak causality, and cannot
take a spacelike pair to a timelike one. By
[the two probes](ONE-CLOCK.md#how-regularity-travels), strict
preservation of timelike comparisons on one open patch propagates
everywhere. Then [extension from the dense sample](CHANGING.md#keeping-the-same-events-between-tests)
gives the asserted diffeomorphism.

### The nonround case

Translate one image time to zero. Suppose the diagonal limit had
no such open patch. Every open region then contains a sample pair
$a\ll b$ with limiting margin zero. By [Theorem 5 of COLLAPSE](COLLAPSE.md#the-smallest-diamond-around-an-experiment)
the source has constant sectional curvature on the projection of
each such open diamond. Their projections have dense union. The
scalar curvature has zero derivative on this union and hence
everywhere. The constant curvature tensor formula likewise extends
by continuity, so the source has constant curvature globally.

Now choose one such small diamond. The [frame argument](COLLAPSE.md#what-remains-is-a-plane-wave)
gives a rescaled open patch with a strict limiting embedding, with
the original images tending to a point or to a null segment. This
is exactly the hypothesis for the probes of [Section 2 of CUTPOINTS](CUTPOINTS.md#2-a-collapse-and-its-probes).
To be explicit about using that proof when the spaces are similar,
the probes are taken from the original sequence of copies on the
**whole** dense sample. The only use here of a vanishing margin is
to get that rescaled patch. No step of Propositions 3 or 7 or the
metric conclusion requires nonsimilarity. In the ray case Proposition
3 gives at most one multiple shortest-path endpoint per place
there. In the point case Proposition 7 gives the local maximum of
the sum of the two distances. Either [forces the source to be round](CUTPOINTS.md#5-a-metric-proof-of-the-rest),
a contradiction.

Finally the conformal Killing field argument in
[CLOSED, Theorem 6](CLOSED.md#with-all-events-the-shape-is-determined)
says that for a nonround source the map carries the time direction
to a positive constant times the time direction, without tilt.
Orthogonality removes any spatial dependence of the time offset.
The spatial map is a similarity with that same constant.

**Two ticks suffice here.** Write $\lambda$ for the target diameter
divided by the source diameter. With W then R we have
$A_0\ll Q_0\ll Q_1\ll A_1$, hence the elapsed time from $Q_0$ to
$Q_1$ is at most $s$. Taking a limit gives $\lambda s\le s$.
With R then W the reverse bound holds. Thus $\lambda=1$.
One timed instruction has no effect on scale since a common change
of scale can always be followed by a time translation.

### A round target

Use radius one by changing units. The Einstein cylinder is the
universal cover of the space of positive null rays for the form
of signature $(2,d+1)$, with two negative directions. An event
$(t,x)$ gives the ray represented by
$$
                   v(t,x)=(\cos t,\sin t,x),\qquad |x|=1 .
$$
We use two standard facts about this model. A Minkowski chart is
the diamond $|t|+d(x,x_*)<\pi$ or a translate. It maps to all of
Minkowski space by
$$
 (t,x)\longmapsto
 \frac{(\sin t,\ x-(x\cdot x_*)x_*)}{\cos t+x\cdot x_*}.
$$
It is causally convex. Its null-ray representatives, normalized by
the same denominator, have inner products equal to half the squared
Minkowski time separation (time squared minus space squared, with
either sign). This follows by expanding the form. Conversely the
missing coordinate difference $\cos t-x\cdot x_*$ in that
normalization is fixed by the null equation. Thus the chart is
conformal with a smooth inverse.

By [Lorentzian Liouville, Theorem 2.3 and Section 2.4.3 in Smaï](https://arxiv.org/pdf/2104.06021#page=12),
conformal maps on connected open sets come locally from the linear
orthogonal group of that form. In particular any Minkowski similarity
preserving the direction of time extends from the chart to
the whole cylinder by lifting, choosing the sheet at one point.
And every global conformal automorphism comes from such a linear
isometry on the rays. It commutes with
$T(t,x)=(t+2\pi,x)$ if it preserves time orientation. Indeed
conjugation takes this generator of deck transformations to itself
or its inverse, and the inverse goes into the past.

To see the compactness assertion for a round target, first take a
diagonal limit after translations. If there is no strict open patch,
choose a short source diamond with images in the interior of one
fixed Minkowski chart. This is possible by taking many successive
timelike samples inside a bounded target time interval, then two
successive ones with sufficiently close limiting times. The speed
bound confines all intervening images to a small neighborhood.
Work in the flat chart. Shrink the whole configuration there by a
positive dilation tending to zero. This ensures the small-margin
hypothesis of [the local frame proof](COLLAPSE.md#the-smallest-diamond-around-an-experiment).
The chart images before dilation were in a compact set.

In flat space every normalization used in that proof is an **exact
Minkowski similarity**. Translate the lower tip of the enclosing
diamond to zero, rotate the spatial axes and change the units
of the two null coordinates by factors $1/\mu_n,1/\nu_n$ and
the transverse coordinates by $1/\sqrt{\mu_n\nu_n}$. These
multiply the metric by $1/(\mu_n\nu_n)$. The frame minimality and
[Lemmas 6–8](COLLAPSE.md#no-two-directions-at-one-point) give a
nonempty open patch where the normalized images converge in a
bounded box and all strict timelike pairs remain strict. One may
equivalently run the local proof in a flat torus chart after
dilation. Only the larger source diamond is used here.

Extend these similarities, including the dilation, to the whole
target as above. Take the lift mapping the chosen chart to itself.
We have a bounded sample and a strict open patch in the cylinder.
This proves the second compactness assertion by propagation and
extension. The same proof even allows the changing source of
[CHANGING](CHANGING.md), using the
[local version of the frame argument](COLLAPSE.md#which-regions-can-be-shrunk).
In particular inclusion of the untimed finite orders of such a
source in those of a round target forces conformal equivalence.

**Direct use of the published magnification result in the static case.**
If some timelike margin vanishes, [Proposition 8.2 and Lemma 7.1](https://hexagonmath.org/abs/2612.10834v1)
give a source diamond on which $(\Delta t_n^2-d_n^2)/a_n^2$ has
a positive finite limit for each fixed timelike sample pair. Here
$a_n$ is one common scale. Choose two ordered samples inside with
their limiting images sufficiently close. The diamonds between
their images stay in a compact part of a single Minkowski chart.
On that compact set the squared Minkowski interval is proportional
to $2(\cos d_n-\cos\Delta t_n)$ with factors bounded above and
away from zero. For $d_n<\Delta t_n<\pi/2$ this is comparable to
$\Delta t_n^2-d_n^2$ by the sine product formula. Send the two
tips to $(0,0),(1,0)$ by an exact time-oriented Minkowski
similarity and extend it globally. Every interior timelike sample
pair now has squared interval bounded below, since we divided its
interval by that of the tips. The normalized images in this diamond
therefore give the strict open patch needed above.

## The invariant of four events

In a round space of radius $R$ use angle time $t/R$ in the cylinder
model. Write $B_{ij}$ for the inner product of the two null vectors.
For four timelike ordered events in one Minkowski chart put
$$
               H(P_0,P_1,P_2,P_3)
                    =\frac{B_{01} B_{23}}{B_{02} B_{13}} .
$$
All four factors are positive. This quantity is conformally invariant
because the individual ray normalizations cancel. It is continuous
on these quadruples.

**Monotonicity.** Moving one argument to the future, keeping the
four in strict order inside the chart, changes $H$ in the following
directions.
$$
                     -,\qquad +,\qquad -,\qquad + .
$$
In flat coordinates the factors can be taken to be squared time
separations. The two inner signs follow immediately. For the first
sign write $u=P_1-P_0$, $w=P_2-P_0$ and use the flat product with
**positive** time square here. The derivative of $\log H$ along a
future timelike step $v$ of $P_0$ is
$$
             -2\left\langle v,\frac{u}{u^2}-\frac{w}{w^2}\right\rangle .
$$
The second vector has square $(w-u)^2/(u^2 w^2)>0$ and pairs
positively with $w$ since $\langle u,w\rangle>u^2$. Thus the
derivative is negative. Time reversal gives the last sign.

First suppose $3s$ is less than both great circle travel times
$2\pi R$. On each clock the four events in order are in one
Minkowski chart, centered at their midpoint. With W, R, W, R
the target order has the form
$$
              A_0\ll Q_0\ll Q_1\ll A_1\ll
              A_2\ll Q_2\ll Q_3\ll A_3 .
$$
Everything is in the clock's causally convex chart. Monotonicity
gives $H(Q)\le H(A)$, moving the four arguments one at a time.
Apply the target automorphisms of the compactness assertion.
The left side tends to $H(p)$ and the right side is fixed.
With R, W, R, W the outer two events are $Q_0,Q_3$. **After**
normalization these and the two middle $Q_i$ converge to a
conformal copy of the source quadruple. They are therefore in
one conformal image of a Minkowski chart for all large $n$.
Everything in between lies there too. Monotonicity now gives
$H(Q)\ge H(A)$, hence $H(p)=H(A)$.

For four equally spaced ticks at rest
$B_{ij}=1-\cos((i-j)s/R)$, so
$$
                        H=\frac{1}{16\cos^4(s/(2R))}.
$$
In the short interval case this already determines $R$.

## What if light goes around between ticks?

Set $a=s/(2\pi R)$ in each world. Use $T$ for a whole turn in
the respective time units. First compare $ja$ with every integer
$m$, for $j=1,2,3$. If $ja>m$ in the source then $T^m p_0\ll p_j$.
Use W at 0 and R at $j$. After normalization $T^m Q_0\ll Q_j$
for large $n$, by strictness and commutation with $T$. Thus
$T^m A_0\ll A_j$ in the target and $ja>m$ there too. If $ja<m$,
use R at 0 and W at $j$. Then $Q_j\ll T^m Q_0$ eventually, giving
$A_j\ll T^m A_0$. Use the opposite inclusion of answers as well.
Consequently all signs, including equality, agree. $T$ is used
only in this proof. The programs need no way to count turns.

An equality already determines $a$. Otherwise put $k_i=\lfloor
ia\rfloor$ for $0\le i\le3$. These are the same integers in both
worlds. Sort the four points $T^{-k_i}p_i$ by their fractional
times. The permutation is the same for both clocks since each
comparison uses the sign of $(j-i)a-(k_j-k_i)$. The four
representatives are now in an interval shorter than one turn.

Prescribe W, R, W, R **in that permutation**, still issuing the
instructions in the original order of time. Translate $A_i$ and
$Q_i$ by $T^{-k_i}$ in the proof. Their paired inequalities still
hold. The translated $Q_i$ are strictly ordered in the permutation
for all sufficiently large $n$ by convergence after normalization.
Thus the same chain of eight comparisons holds as above. The
opposite four instructions give the reverse bound in just the same
way. We have equality of $H$ for the sorted representatives.

This gives equality for the original indexing too. For four
distinct points at one place in cyclic order, the numbers
$\sqrt{2B_{ij}}$ are chord lengths on the unit circle. Their
opposite-pair products satisfy
$$
             \sqrt{B_{02}B_{13}}=
             \sqrt{B_{01}B_{23}}+\sqrt{B_{03}B_{12}}
$$
by the sine addition formula. Knowing $H$ therefore gives all
ratios of these products, including any common reindexing.
Whole turns change none of them. Hence $\cos^2(\pi a)$ agrees.
The integer part of $a$ and the side of the half-integer were
already recovered. This determines $a$ and so $R$. The converse
for isometric spaces follows by moving the entire run.

## Why three can fail

Take two round spheres for which a whole turn takes longer than
the entire allowed interval of the clock. Match any three distinct
ticks at the pole of one with the same ticks at the pole of the
other. The corresponding null vectors lie in a three-dimensional
subspace with two negative directions and one positive direction.
They form a basis since their Gram matrix has zero diagonal and
positive off-diagonal entries, hence positive determinant.
Rescale the three target rays by positive factors to match the
Gram matrices. Indeed the three products of pairs of factors
can be prescribed as arbitrary positive numbers.

The resulting linear isometry between the two spans extends by an
orthogonal map on their positive definite complements. It carries
the pole circle of rays onto the pole circle and preserves its
cyclic order, by the three chosen points. The lift matching the
first tick therefore matches all three, since both triples fit
within one turn. It preserves time orientation and carries the
whole vertical clock line to the target vertical. The other lines
and the entire read and write experiment can be transported
conformally. If eventual rest is required, extend the finite pieces
containing all issues and landings. For one or two ticks simply
add points on the same short interval to get a triple. This proves
the lower bound even with arbitrary choices of tick times in that
interval and unrestricted numbers of untimed operations.

## Four instructions when the geometry changes

Here is a second use of the same four comparisons. In each of the
[bounded closed histories](CHANGING.md#what-counts-as-the-same-experiment)
of equal spatial dimension $d\ge2$, choose **four fixed events** on
a smooth future timelike arc. Assume they are close enough that
the closed diamond from the first to the last is contained in a
neighborhood in each history that is causally convex and convex normal
for a smooth representative of the conformal class. Any sufficiently
short arc about a given event works. The spacings need not even be
the same in the two histories.

Give the special thread just the following four instructions, in
order at the given events. The four bits are distinct and have
initial value zero. All other threads and registers are free.

| Tick | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| Instruction | write 1 | read 1 | write 1 | read 1 |

**Theorem.** If every possible read outcome of these tests in the
first history is possible in the second, there is a conformal
diffeomorphism of the whole histories preserving time orientation.
The proof gives the four weak inequalities in the indicated directions at the
ticks. In the variant with **marked orders**, where each finite
copy must put the four marked events exactly at the target marks,
the diffeomorphism does match all four.

The point is that a **single fixed instruction sequence** on the
clock suffices. There is no limit on the other operations or their
dates. This argument does not use curvature, time translation or
the classification of static spaces.

### The two outer and two inner comparisons

Write $p_i,A_i$ for the source and target ticks. Use the free marks
as before, with the sample containing $p_i$. The target images
$Q_i$ satisfy
$$
              A_0\ll Q_0\ll Q_1\ll A_1\ll
              A_2\ll Q_2\ll Q_3\ll A_3.
$$
Take a diagonal limit $f$ on the samples as in
[ONE-CLOCK](ONE-CLOCK.md#taking-a-limit), using boundedness of
$Q_0$ to start. The outer two comparisons keep the images of the
source diamond in the fixed target chart. The inner two give
$f(p_1)\ll f(p_2)$, even in the limit. In the marked order
version use $Q_i=A_i$ for the same conclusions.

Inside the source diamond there is an open set $U$ of points that
can exchange light signals with the clock, the first contact
strictly between $p_0,p_1$ and the second strictly between $p_2,p_3$.
Indeed choose one clock point in each interval. Follow a future
light ray from the first until it leaves the chronological past of
the second. It exits at a light contact other than the second point,
by the normal neighborhood and timelike separation of the two
clock points. It cannot stop earlier since the diamond is compact
inside the chart. The two contacts persist nearby by transversality.

We will show that no nonempty open part $V$ of $U$ has its samples
mapped into a single null geodesic or to a point. This will give
a strict open patch by the [regularity criterion](ONE-CLOCK.md#taking-a-limit).
The proof is a local application of the sweeping and corner
arguments of [COLLAPSE](COLLAPSE.md). Here all the probes stay
inside one fixed chart in both histories.

### Excluding a point

Suppose the image on $V$ is constant, equal to $P$. Fix $z\in V$.
Near the early light contact choose a sample $x\ll p_1$ spacelike
to $z$, so close that its future cone cuts through $V$. Near the
late one similarly choose $y\gg p_2$ spacelike to $z$ with past
cone cutting $V$. Both are inside the outer diamond. Their images
satisfy
$$
       f(x)\le P\le f(y),\qquad f(x)\ll f(y).
$$
Neither weak inequality can be strict in the timelike sense
because each probe misses some samples of $V$. Thus both segments
are nonzero and null, in **different** directions at $P$.

All probes in a small open family just before $x$ whose future
cones still cut $V$ give the same direction as $x$. Indeed their
images precede $f(x)$ weakly and must still be null related to
$P$, so uniqueness in the chart puts them on that generator.
Choose the family to meet the past cone of $z$, possible by taking
$x$ just to the spacelike side of its contact. Similarly an open
family after $y$ meets the future cone of $z$ and has the second
direction.

This is impossible by the [corner argument](COLLAPSE.md#no-two-directions-at-one-point).
Here are the details needed for this use. In a small closed ball
about $z$ use three graphs on the samples. One joins timelike
pairs. In each other graph join a pair if two probes in the
corresponding family separate the pair in opposite ways, each
having one member on the timelike side and one spacelike.
For each graph a symmetric open set of small step directions
works locally, by [variation of the source null directions](COLLAPSE.md#one-coordinate-cannot-see-a-cone).
In dimension at least two the null normals in each open family
can have opposite signs on the same spacelike step. Translate
the two probes slightly in time to separate the two ends. At a
boundary point of the ball use an inward step in each graph.
Choose the three neighbors from interior samples. The edges
still work for all samples in a relative neighborhood of the
original point. Take a finite subcover, the chosen neighbors
and one sample in every nonempty pairwise overlap. This gives
a common finite set connected in all three graphs, adding two
distinct samples inside if necessary. Only finitely many probes
are required.

In fixed target coordinates center the images of this finite set
at one of its members and divide differences by their maximum
Euclidean norm. Pass to a limit. It is nonconstant and each
timelike step has become a weak causal vector for the metric
at $P$, by Taylor expansion of the signed squared interval at
the diagonal. For a separating probe, subtract the two squared
intervals to the probe and divide by the same scale. The derivative
at $P$ is a nonzero multiple of the null covector of its family.
The two opposite separations force this covector to vanish on
the limiting difference of the edge. By connectedness of each
separation graph both covectors vanish on every difference.
A causal vector orthogonal to two distinct null directions is
zero. Connectivity of the first graph contradicts nonconstancy.

### Excluding a ray

Now suppose the samples of $V$ map into a null geodesic $\ell$,
extended within the chart. Choose $x,y$ as above. Their images
are strictly timelike related, so one lies off $\ell$, say
$f(y)$ after reversing time if necessary. A sample $v$ in $V$
strictly precedes $y$. Every nearby probe $b\gg y$ has image
off $\ell$, since $f(v)\le f(y)\le f(b)$ and a causal segment
between two points of $\ell$ must stay on it.

For probes in this open family, if $u\ll b$ and $w$ is spacelike
to $b$, for samples $u,w$ in $V$, the parameter of $f(u)$ on
$\ell$ cannot be later than that of $f(w)$. Otherwise
$f(w)\le f(u)\le f(b)$ bends off the generator and forces
$f(w)\ll f(b)$. Thus two opposite separations force equal
parameters. The family meets the cone of $z$, so the
[sweeping argument](COLLAPSE.md#one-coordinate-cannot-see-a-cone)
makes the parameter constant near $z$. In detail, all samples
near $z$ can be joined to a common nearby sample by such
oppositely separated steps. This contradicts the point case.

We have a strict open patch. [Two probes along light rays](ONE-CLOCK.md#how-regularity-travels)
now give strictness everywhere and the countable extension gives
the diffeomorphism. The weak inequalities pass to the limit by
closedness of the causal relation. This proves the theorem.

### How much precision is being used?

The same conclusion about the histories holds for disjoint small
closed time windows on the given arcs. Require the extreme windows
to fit in one such diamond in each history. Fix admissible source
ticks and pass to convergent subsequences of all four target ticks.
The two inner limiting ticks are still strictly timelike ordered.
The same argument works with any compact family of allowed target
quadruples satisfying these strict separation and chart assumptions.
For instance a periodic target permits vertical clocks with free
dates and sites if the duration is sufficiently short, by shifting
the start into one period.

**Static corollary.** On the smooth closed spaces of the first
theorem use the single W, R, W, R sequence. Allow the dates on
the stationary clock to be any element of the **same nonempty
compact set** of strictly increasing quadruples in both worlds.
For example, use four disjoint closed windows. Require all the
outer diamonds to be small enough for the chart argument above.
On round spheres require durations less than one turn. Then
equality of the answers still forces isometry.

Indeed compactness of the sites suffices after translating the
start dates. Unmarked tests can be run separately from the
four instructions, giving similar spaces as before. Off the round
sphere the conformal map scales all times by the diameter ratio.
Choose a source quadruple of maximum duration. The outer two
inequalities bound this ratio by one, and swapping the spaces
gives equality.

On a sphere take a source quadruple maximizing $H$. The paired
inequalities of the limiting conformal map and monotonicity
give $H(p)\le H(A)$, with the target times in the same compact
set. Thus the two maxima agree. For **each** fixed quadruple
$t_0<t_1<t_2<t_3$, $H$ is the square of the product
$$
 \frac{\sin(b(t_1-t_0))}{\sin(b(t_2-t_0))}
 \frac{\sin(b(t_3-t_2))}{\sin(b(t_3-t_1))},
 \qquad b=\frac1{2R}.
$$
Both ratios increase strictly with $b$ since $u\cot u$ decreases
on $(0,\pi)$, by logarithmic differentiation. So the maximum
also increases strictly, by evaluating at a maximizer for the
smaller $b$. This forces equal radii.

This shorter argument uses no magnification to a plane wave.
The main theorem above also allows an arbitrarily long fixed
spacing.

## What remains

The number four counts instructions on **one** clock.
[TICK-COST](TICK-COST.md) gives an exact question count for
measuring the radius of a round sphere and a lower bound on
the total operations. A useful upper bound on operations remains
open, as does a stability estimate for clocks with different,
unknown calibration errors.

Run `./check.sh four_ticks` for the [finite and symbolic checks](../checks/four_ticks_check.py).
They test the paired inequalities, the signs, changes of charts,
reordering through many turns, the common timing windows and
transfer of triples. For an example of the three connected graphs
see [the collapse check](../checks/collapse_check.py). The
compactness argument is on paper.
