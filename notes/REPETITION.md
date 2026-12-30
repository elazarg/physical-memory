# What if the changes repeat?

Ordinary time over a [smooth closed space](RECONSTRUCTION.md) is
rigid. Changing geometry can [hide even the dimension](CHANGING.md).
There is a case in between. Take the circle that grows and shrinks
in two rhythms, alongside a fixed round sphere.

* The possible finite orders recover the ratio of the frequencies.
* If that ratio is irrational, they lose the relative phase entirely.
* If it is rational, they recover the phase up to shifting the origin
  of time.

The distinction requires access to the **set** of possible outcomes.
No fixed finite budget suffices even on a short open interval of
frequency ratios. The result below is a written research argument.
It uses the local part of [COLLAPSE](COLLAPSE.md), with a
[new estimate for changing targets](CHANGING-CONES.md). These
extensions have not been checked in Lean or independently refereed.

## The geometric statement

Use the [setting of CHANGING](CHANGING.md#what-counts-as-the-same-experiment).
Each history is smooth, $g=-dt^2+h_t$ on $\mathbb R\times X$, with $X$
connected and closed and $0<h_t\le H$ for some fixed Riemannian metric
$H$. There are no horizons. All parts may move freely on timelike paths.
Let $\mathcal O(g)$ be the set of finite orders realized with strict
comparisons. Inclusion is equivalent to inclusion of possible read
outcomes by [PATTERNS](PATTERNS.md#statements).

For a target metric $k$ let $\mathcal T(k)$ be the closure of its time
translates in smooth convergence on compact sets. Assume this closure
is compact and all its members are nondegenerate. For example, a
periodic history has just its actual translates in the closure. These
assumptions imply common upper and positive lower bounds on the
spatial tensors, by evaluating all translates on the slice at zero.

**Theorem.** Let the spatial dimensions agree and be at least two.
Assume the source $g$ passes the following test at **one event**.

* In spatial dimension two its Cotton tensor is nonzero.
* In higher dimensions $W_{abcd}W^{abcd}\ne0$, where $W$ is the
  Weyl tensor of the spacetime.

Then
$$
 \mathcal O(g)\subseteq\mathcal O(k)
 \quad\Longleftrightarrow\quad
 g\text{ is time-orientation-preservingly conformally diffeomorphic
 to some }k_*\in\mathcal T(k).
$$

In particular if the target is periodic, **inclusion alone** under
these hypotheses forces conformal equivalence. In higher dimensions
the contraction can vanish even when the Weyl tensor is nonzero.

**Proof.** The reverse implication follows from
[stability of finitely many strict signs](CHANGING.md#waiting-for-almost-the-same-conditions).
For the forward direction take a countable dense list of source
events with no null pairs and place longer and longer prefixes in
the target. Translate the target time coordinate and metric together
to put the first event at time zero. Pass to a subsequence of metrics
converging smoothly on compact sets to $k_*$.

Each sample stays in a bounded time interval. Indeed, connect it to
the first sample by a finite sequence of samples with successive
pairs spacelike. Such a sequence exists because nearby points have
a common spacelike neighbor, the event space is connected and the
samples are dense. The uniform travel time bound in the target bounds
the time difference of each adjacent pair, once this finite sequence
is included. Compactness of space and a diagonal subsequence now
give limiting images for all samples.

Timelike precedences give causal pairs in the limit, allowing equality
of the two images. Spacelike pairs cannot become timelike. These
statements follow by the same compact curve argument as stability,
allowing the endpoints to vary. Call a point **regular** if it has
a neighborhood in which every strict precedence of samples stays
strict. The regular set is open.

If a timelike pair loses strictness, take many successive samples
strictly between them. The images of any two of these cannot be
strictly ordered, by transitivity and push-up. In the bounded time
interval, two consecutive ones can be chosen as close in target time
as needed. The common speed bound puts all intervening events in a
small normal chart in the target. The Lorentzian distance of these
two images tends to zero, using the smooth signed squared interval
there. We can choose the source interval small too by first working
inside any small subdiamond of the original one.

On a small causally convex neighborhood of the event in the
hypothesis the curvature test persists. No pair in that neighborhood
can lose strictness. Otherwise the [local shrinking lemma](CHANGING-CONES.md)
gives a nonempty open subset on which the curvature test fails.
This supplies a first regular patch.

### Why one patch suffices

Apply [the two-probe argument](ONE-CLOCK.md#how-regularity-travels)
to the limiting images. It requires only the two weak implications
above, a dense sample, and one regular open set. In brief, follow
a short light ray back from the regular set. Near its earlier end
one can put a pair of samples in any small open subset, with two
probes in the regular set each seeing just one of them. The images
of the samples must be spacelike to each other. If strictness
were lost locally, an intervening open set would have all its images
on a single short null segment or at one point, a contradiction.
This works also forward in time.

Broken light paths give regularity everywhere, hence a strict
placement of the dense list. The [countable extension argument](CHANGING.md#keeping-the-same-events-between-tests)
gives the required conformal diffeomorphism onto the limit spacetime.
$\square$

**Keeping one event.** If every finite comparison is made with the
same reference event in each history, require the copying to preserve
that event. The proof works with that sample first, without translating
the target at all. It gives a conformal diffeomorphism carrying one
reference event to the other, even without compactness of the translates.
The original travel time bounds are still assumed.
Keeping a [short clock interval](ONE-CLOCK.md) in place of the
one event removes the curvature hypothesis too. For a periodic
target [even its site and date can be free](ONE-CLOCK.md#an-unmarked-clock-in-a-periodic-target)
if the clock stays at rest in the chosen coordinates. For a
[round static target](FOUR-TICKS.md#a-round-target) no clock or
curvature hypothesis is needed.

**Dimension.** If both families of translates have compact nondegenerate
closures, equality of the finite orders forces equality of spatial
dimensions. Use the [repeated sphere meshes](CHANGING.md#a-single-reference-event-brings-back-dimension)
without fixing the reference event. Translate it to time zero in each
experiment. The short copies now converge to a point in a converging
sequence of smooth target charts. The small convex neighborhoods used
in the obstruction can be chosen uniformly there, by smooth dependence
of the exponential maps and the local speed bound. Equivalently, a
small uniform diamond is contained in a normal neighborhood and every
causal curve between its points stays in that diamond. The cell
argument works in each of those charts.

### Two different generic behaviors

Fix $X$ of dimension at least three. In the space of all smooth
families with convergence on compact time intervals, a residual set
admits [every finite order](CHANGING.md#how-common-is-this).
Among smooth families with **a given period** $T>0$, an open dense set
satisfies the curvature hypothesis of the theorem. This second fact
also holds in dimension two. Thus for
such a source even inclusion in a periodic target of the same dimension
forces a conformal diffeomorphism. The periods need not agree.

Nonvanishing at some event is open. For density choose an event and
spatial coordinates orthonormal at the event, centered there.
In spatial dimension at least three perturb $h_{11}$ by a
small multiple of $(x^2)^2$ times a smooth bump equal to one nearby,
where $x^2$ denotes the second spatial coordinate. At the event the
metric and its first derivatives are unchanged. The change of curvature
has only the $1212$ component and its symmetries, with nonzero slope.
Its Weyl part is nonzero. For example the $0303$ entry receives a
nonzero scalar trace term, while the corresponding Ricci entries
have zero change. All Weyl changes have an even number of time indices.
Hence their squared contraction is positive, and the desired scalar is
a quadratic in the perturbation with positive leading coefficient.
Arbitrarily small perturbations work.

In spatial dimension two use $\delta(x^2)^3$ with the same cutoff
instead. This fixes the two-jet. The derivative in direction 2 of
$R_{1212}$ changes by $-3\delta$, up to curvature convention, and
the derivative of the scalar curvature by $-6\delta$. For the Schouten
tensor $S=\operatorname{Ric}-Rg/4$ the Cotton component
$\nabla_2 S_{00}-\nabla_0 S_{02}$ changes by $-3\delta/2$.
Either perturbation may be made inside any given open set of events.

## The two rhythms

On $\mathbb R\times S^1\times S^2$ let $x$ be a circle coordinate of
period $2\pi$ and $d\Omega^2$ the round metric of curvature one. Take
$r>1$ and a phase $\theta$ modulo $2\pi$. Use
$$
\begin{split}
g_{r,\theta}&=-dt^2+a_{r,\theta}(t)^2dx^2+d\Omega^2,\\
a_{r,\theta}(t)&=1+\frac{2}{11+16r^2}\big(b(2t)+b(2rt+\theta)\big),
\qquad b(v)=\cos v+\tfrac14\cos(2v).
\end{split}
$$
At $r=\sqrt2$ these are exactly the [two oscillations](CHANGING.md#two-oscillations).
The same calculations with squared frequencies $4$ and $4r^2$ give
$$
 a+a''\ge0,\qquad a-a''\ge\frac{7r^2-3}{11+16r^2}>0,\qquad
 W_{abcd}W^{abcd}=\tfrac43(1+a''/a)^2.
$$
The last equality follows by summing four times the squares of the
six Weyl eigenvalues. The first inequality is strict unless both
phases are zero modulo $2\pi$. The curvature hypothesis holds. These
analytic examples are complete and satisfy the same dominant energy
bound as before.

**Corollary.** Write $\mathcal O(r,\theta)=\mathcal O(g_{r,\theta})$.
Then $\mathcal O(r,\theta)\subseteq\mathcal O(r',\phi)$ holds precisely
in the following cases, and each gives equality.

| Frequency ratios | Allowed phases |
|---|---|
| $r=r'$ irrational | all |
| $r=r'=p/q$ rational in lowest terms | $\theta-\phi$ an integer multiple of $2\pi/q$ |

**Proof.** In a time translate both angles acquire constant offsets.
Limits amount to taking limits of these angles on a compact torus.
After shifting back to put the first angle at zero, the remaining
phases are exactly the closure of
$\{\phi+2\pi n r':n\in\mathbb Z\}$ modulo $2\pi$. This is the whole
circle for irrational $r'$ and $q$ evenly spaced points for $p/q$.

The [two factor planes](CHANGING.md#how-many-phases-are-genuinely-different)
are recovered conformally as before. The isometry of the first factor
must preserve time orientation, so it shifts time by a constant $s$.
Consequently the two circle radii as functions of time agree after
this shift. The lowest frequency is two. Comparing its amplitude gives
$r=r'$ since $2/(11+16r^2)$ is strictly decreasing. Its phase gives
$s\in\pi\mathbb Z$. Subtract the entire first rhythm and compare the
second. This works even when $r=2$, where two harmonics coincide.
The theorem gives the claim.

### A question that needs arbitrarily large finite tests

Compare phases zero and $\pi/\sqrt2$ at the same unknown ratio $r>1$.
The two lists of possible outcomes agree **exactly when $r$ is
irrational**. At a rational ratio each history allows a finite order,
and hence a program outcome, that the other excludes.

There is no uniform bound on the size of these distinguishing orders
on any open interval of ratios. For a given order and phase, the set of
ratios admitting it is open by strictness on the finite time interval
of a witness. For any fixed budget, avoid the boundaries of the
finitely many such open sets for the two phases. This leaves a dense
open set on which both profiles are locally constant. They agree on
each such neighborhood because it contains an irrational. The
neighborhood also contains rationals. The same conclusion holds for
programs by the [bound on separating marks](ONEPOINT.md#one-table-for-every-order-up-to-a-given-size).

Even an adaptive sequence of yes-or-no possibility questions cannot
always decide this in finite time. Choose an irrational outside all
the countably many boundaries by Baire's theorem. Every finite
transcript at this ratio is valid on an open neighborhood of it.
This argument assumes exact answers about possibility. In particular
a finite sample of actual runs cannot certify impossibility.

## Limits of the result

The curvature hypothesis leaves open periodic histories whose test
vanishes everywhere. The proof actually needs only one open set
containing no open piece conformal to any of the
[limiting metrics](CHANGING-CONES.md#the-limiting-metric).
It supplies no explicit small distinguishing order for a rational
ratio. This is a separate quantitative problem, as for
[flat tori](RESOLUTION.md).

Run `./check.sh repetition changing collapse`. [The new checks](../checks/repetition_check.py)
verify the two scalar inequalities symbolically, the phase permutations
up to denominator 64 for $1<r\le3$, the Cotton tensor of a wave in
three spacetime dimensions, a spatial curvature perturbation
in dimensions two through eleven, and both coordinate limits and
the dilation on a metric with mixed terms. The [product calculation](../checks/changing_check.py)
also checks the Weyl contraction. The compactness, cone estimates and
extension arguments remain written proofs.
