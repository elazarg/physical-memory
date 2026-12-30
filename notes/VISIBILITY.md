# Can knowledge recover causal order from just one release?

Put a source at $p$ and make it launch **all** its messages at time
zero. Each fresh register forwards its message immediately. Checkpoint
$i$ at $b_i$ keeps all labelled replies that arrive by $t_i$, including
ties. No other information is available there. The design is public.
For now everything is at rest in a metric space, travel time is distance
and every signal arrives. The checkpoint may be at the source site
without being told the inputs. The register sites are free.

If a direct signal from $i$ can reach $j$ in time, $j$ gets every
reply $i$ gets, by the triangle inequality. **Does the converse hold
when we may choose the registers?**

* In Euclidean space of positive dimension it does. For a finite list of
  reachable checkpoints, a single apparatus can make the information
  order exactly the causal order.
* On the half-line $[0,\infty)$ take $p=1/2$, two readers at $1/4$
  and 1, both at time 2. The intervals of visible register sites are
  $[0,11/8]$ and $[0,7/4]$. Every reply at the first reaches the second.
  Neither decision event can signal to the other. The boundary matters.
* Allow [later launches](#when-later-launches-are-allowed) and this
  restriction disappears, even in moving worlds with horizons.

For [pools of readers](POOLING.md#the-metric-test), ball containment
becomes a cover by several balls. The corresponding date minimum has
a dichotomy even at a fixed sender.

## The geometry of one release

Write
$$
 L_p(b,t)=\{m:d(p,m)+d(m,b)\le t\}.
$$
This set of suitable register sites is empty exactly when $t<d(p,b)$.

**Theorem 1.** For an arbitrary metric space the following conditions
are equivalent.

1. For every $p,b,c,t,u$ with $d(p,b)\le t$,
   $$
   L_p(b,t)\subseteq L_p(c,u)\quad\Longleftrightarrow\quad
                    t+d(b,c)\le u .
   $$
2. For all $b,c$ and $r\ge 0$, containment of closed balls obeys
   $$
   \overline B(b,r)\subseteq\overline B(c,v)\quad\Longleftrightarrow\quad
                     r+d(b,c)\le v .
   $$

In words, one can go a distance at most $r$ from $b$ and get
arbitrarily close to the full distance $r+d(b,c)$ from $c$.
For instance, in Euclidean space continue the ray from $c$ through $b$.
For $b=c$ use any direction. On the rational line the supremum may
fail to be attained.

In a nontrivial proper geodesic space this is exactly the
[shooting property of Barrera, Montes de Oca and Solis, Definition 3.3](https://arxiv.org/pdf/1909.09106#page=8).
Indeed compact balls attain the supremum, and equality in the triangle
inequality allows the two minimizing paths to be joined. Conversely the
extended segment gives the required distance. The case $b=c$ follows
by taking the segment from any other point. Their Theorem 3.11 is about
the Hausdorff distance between balls. Here the sets have two foci, and
neither compactness nor shortest paths are required.

**Proof.** In each condition the inequality implies containment by the
triangle inequality. For 1 implying 2 launch at $b$. If the first ball
is contained in the second, then
$$
 L_b(b,2r)=\overline B(b,r)\subseteq L_b(c,r+v).
$$
Condition 1 gives $2r+d(b,c)\le r+v$.

For 2 implying 1, first consider Euclidean space. Travel from $b$
directly away from $c$ until $d(p,m)+d(m,b)=t$. Such a point exists
by continuity. Then the reply time at $c$ is exactly $t+d(b,c)$.

In a general metric space suppose containment holds but
$t+d(b,c)=u+8\epsilon$ with $\epsilon>0$. Start at $m=b$. Maintain
$$
 m\in L_p(b,t),\qquad d(m,b)+d(b,c)<d(m,c)+4\epsilon .
$$
Containment gives $d(p,m)+d(m,c)\le u$, so the first inequality has
more than $4\epsilon$ of slack. By 2 one can choose a point $z$ within
$2\epsilon$ of $m$ such that
$$
 d(z,c)>\max\{d(m,c)+\epsilon,\ d(m,b)+d(b,c)-2\epsilon\}.
$$
Both entries are strictly below $d(m,c)+2\epsilon$. Moving to $z$
preserves the two conditions by the triangle inequality. But every
step increases distance from $c$ by more than $\epsilon$, and that
distance is at most $u$. This is impossible. $\square$

**One apparatus.** For each ordered pair with $i$ reachable from the
source and $j$ outside the causal future of $i$, take one site that
$i$ hears and $j$ misses. Include $p$ to reach all reachable checkpoints.
Send a separate freely variable bit through each site. If $E_i$ denotes
equality of the received records, for all reachable $i,j$ we have
$$
 t_i+d(b_i,b_j)\le t_j
 \quad\Longleftrightarrow\quad E_j\subseteq E_i
 \quad\Longleftrightarrow\quad
 \text{every fact known at }i\text{ is known at }j.
$$
The last test can be made at any one input. A missing bit witnesses a
failure there, because flipping it alone is allowed. With a promise
such as making two bits equal, the information order can be larger.

## Prescribing the knowledge

Use the [input partitions](DISCLOSURE.md#what-is-being-compiled) on
a finite nonempty set $H$. There is a single informed sender. It can
use private randomness and encode arbitrary finite words. Only the
input facts, individual knowledge and their nested and common knowledge
are prescribed.

**Theorem 2.** In a space satisfying the ball condition, one fixed launch
can realize a finite list of exact partitions precisely when

1. An unreachable checkpoint has the universal relation.
2. If $t_i+d(b_i,b_j)\le t_j$, then $E_j\subseteq E_i$.

**Proof.** The two requirements are necessary for every choice of
registers, since a later observer in the causal future sees at least
the same messages. Use the finite set of sites just constructed.
The two requirements now say precisely that the partitions respect
inclusions of the visible channel sets and that an empty view conveys
nothing. Apply [the private coin construction](DISCLOSURE.md#the-two-tests).
$\square$

Conversely, if the ball condition fails, two reachable events violate
the equivalence of Theorem 1. Require the first to know a free bit
and the second to remain ignorant. This meets both causal requirements
and is impossible for that release. The test also changes if a pool
must know exactly what its members could deduce together from their
target information. A union of their visible sets can contain a third
set while no individual member covers it. The three readers of
[DISCLOSURE](DISCLOSURE.md#three-readers) show both the pooling issue
and why deterministic encoders may need more than the two requirements.

The proof used at most $n(n-1)+1$ sites for $n$ checkpoints. The
diagonal pairs need no witnesses. Choose these sites before fixing
the input set or the desired partitions. Already in three dimensions
[quadratically many can be necessary](PRIVATE-BITS.md).
The exact numbers of sites and of one-bit registers are different
optimization problems.

## When later launches are allowed

Now take **any** [world of the memory paper](HORIZONS.md#setting).
The lines may move and signals may never arrive. The sender has the
input at time $s$ on line $p$. It may schedule any fixed finite list
of launches at or after $s$ on this line. Parallel words are allowed.
Ties count as receipts. The observer at $(b_i,t_i)$ has no other data.

**Theorem 3.** A deterministic source suffices exactly under the two
conditions of Theorem 2, with reachability interpreted by the arrival
maps. That is, use $\alpha_{p b_i}(s)\le t_i$ for reachability and
$\alpha_{b_i b_j}(t_i)\le t_j$ for causal order. This construction also
preserves distributed knowledge.

**Proof.** Necessity follows from the relay condition. For every
reachable $i$, launch a word to a fresh register on line $b_i$ at the
unique time $s_i\ge s$ such that $\alpha_{p b_i}(s_i)=t_i$. The range
of an arrival map is a final segment and it is strictly increasing
where finite. This proves existence and uniqueness. In a stationary
space $s_i=t_i-d(p,b_i)$.

Send the label of the $E_i$-class. It lands at the checkpoint itself,
so its audience consists exactly of that event and its causal future.
The second condition permits the entire audience to know that label.
Every reachable observer gets its own label. Thus the local partitions
are exactly right on the original input set, and so are their
intersections. $\square$

This assumes an informed, reliable apparatus can still transmit later.
No second action by a player is needed. The argument does not apply if
the physical rule requires a single transmission at commitment.

The [minimum number of launch dates](RELEASES.md) gives a different
metric test. With stationary parts in a geodesic space, take the
earliest last possible launch among the readers still needing service.
That rule is optimal even with pooling. Independent examples separate
this property for deterministic encoders from the ball condition above.

[Lean](../PhysicalMemory/Visibility.lean) checks Theorem 1
(`Notes.knowledge_sites`), Theorem 2 and the bound with a single
choice of sites (`Notes.knowledge_causal` and
`Notes.knowledge_uniform_sites`), the converse to Theorem 2
(`Notes.knowledge_one_release`) and the deterministic criterion for
individual targets in Theorem 3 (`Notes.knowledge_later`).
