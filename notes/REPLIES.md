# What does waiting for the reply buy?

Take the question about fences and read-modify-write operations with
the following concrete meaning of a reply. The physical distinction
is whether all registers have one common site.

* With **one register site** and freely moving threads the possible
  executions are exactly those of a FIFO store buffer per thread,
  a fence that drains it, and an atomic update that executes with
  the buffer empty.
* With **separate register sites**, waiting for every store's reply
  still allows both reads in store buffering to return zero. But
  adding two writes to a third register **that nobody reads** rules
  that out. There is an exact graph test with free motion and free
  choice of a metric space.
* For **comparing worlds** with freely placed parts and unrestricted
  finite tests, adding either instruction leaves the comparison of
  worlds unchanged. This holds even with horizons, for completed
  trials.

These are model statements. A hardware fence may have a different
contract.

## Rules

Use the [ordinary read and write rules](README.md#the-experiment).
All registers are initialized and each write takes effect at its
first arrival on its register line. Distinct requests that change the
same register must land at distinct times. The register can send a
reply immediately upon processing a request. The reply also travels
by the first available signal.

* An **atomic update** sends a request to one register. At its landing
  the register returns its preceding value and replaces it by a given
  function of that value, as one indivisible step. Count even a
  replacement by the old value as a new version. This covers exchange,
  increment and a comparison followed by conditional replacement.
  The thread waits for this reply before continuing.
* A **fence** waits for acknowledgments of all earlier stores of that
  thread. Use its completion as the local mark. This allows earlier
  requests to return before the fence is encountered. A blocking store
  waits for its own acknowledgment before the next operation.

Ordinary reads continue to take the latest version in view with local
forwarding. They do not issue requests to the register. Ordinary stores
can still be outstanding. Times on a thread strictly increase and
there can be arbitrary pauses after replies. Use strict slack after a
reply when issuing the next operation. A fence may finish as soon as
the last required acknowledgment arrives, and can instead be marked a
little later. Only completed finite trials are compared. There are no
liveness tests, external deadlines or observations of clock readings.

## An unread register

Allow different sites. Start with the two threads in the first and
third columns and insert the middle column for the second experiment.
All stores wait for their replies. Each register starts at zero.

| First store | Extra store | Last read |
|---|---|---|
| $x\gets1$ | $z\gets1$ | read $y$ |
| $y\gets1$ | $z\gets1$ | read $x$ |

Without $z$, let the threads be at rest at distance one, each at
the register it writes. They can issue simultaneously, get their
acknowledgments immediately and read an instant later. Both reads
return zero.

With $z$, suppose the first thread's write to $z$ lands first.
The landing on $x$ can signal that first landing on $z$, since its
reply was already back before the request went out. The second
landing on $z$ is later on the same line. Its reply reaches the
second thread before it reads $x$. The relay inequality forces that
read to see the write to $x$. The reverse order forces the other
read to see $y$. Nothing depends on the value stored at $z$.

Even with ordinary stores this is a six-operation test if each is
understood to block. To express the same waits with separate
instructions insert a fence after each store. With **no** waits
the result with both zeros is easy again. Put $z$ at the first
thread's site and finish both threads in less time than the
inter-site delay. Its two writes land in strict order.

## One site

Put all registers at the origin of a line, let threads move freely
below unit signal speed and assume all signals arrive. Motion on a
ray suffices for the construction. The same statements hold when
all paths must be stationary outside some bounded interval.

Use the following store-buffer semantics for the finite instruction
set above. Normal stores enter a per-thread FIFO queue. Its head may
be committed to shared memory at any step. A load uses the latest
matching buffered store if present and otherwise shared memory.
A fence can complete only with the local queue empty. An update
executes indivisibly in shared memory when the local queue is empty.
Finish by flushing every queue. This is the relevant part of the
[operational TSO description](https://www.cl.cam.ac.uk/~pes20/multicore-sewell-notes.pdf#page=49),
with an atomic step for an indivisible instruction.

**Proposition 1.** The physical and queue models give exactly the
same finite executions including read sources, atomic predecessors
and complete per-register write orders.

For a thread at distance $d(t)$, put
$$
                        s=t-d(t),\qquad L=t+d(t).
$$
Both increase strictly. $s$ is the bank time visible at an issue,
and $L$ is when its request arrives. Use $s$ for ordinary operations
and fence completions and $L$ for commits and atomic steps. Every
earlier store of the thread has committed by a fence, since its
acknowledgment has arrived. Every earlier store has committed before
an update lands by monotonicity of $L$. Every later issue has visible
time after that landing because the update's reply has returned.
Thus the atomic instruction can be put at the landing itself.
At simultaneous times issue a zero-delay store before its commit,
put the commits before the loads seeing them, and put fences after
the commits they acknowledge. Independent ties can be broken freely.
This produces a queue run.

Conversely give the steps of a queue run strictly increasing real
times. Use them as $s$ for each thread. At a store set $L$ to its
commit time. At a fence or update set $L=s$. These prescribed pairs
are strictly increasing in both coordinates on each thread because
the queue is empty at those two kinds of instruction. Interpolate
$L$ linearly as a function of $s$ between prescriptions and with
slope one on any remaining tails, taking $L=s$ everywhere when
there are none. This fills in every load, keeps $L\ge s$ and gives
a trajectory
$$
                  t=(s+L)/2,\qquad d=(L-s)/2.
$$
Both coordinates $s,L$ increase strictly, so the trajectory is
strictly subluminal. At the finitely many fences and updates the
thread is at the bank, which is allowed. This proves the converse.
The usual [two clocks for stores](LADDER.md#one-place-is-tso) thus
work also when an instruction must wait.

## Separate sites

Consider **existence in some metric space**, allowing arbitrary
motion of registers as well as threads and no horizons. Fix program
order, read sources and the total landing order per register. Treat
an update as one write with a prescribed predecessor. Check the
predecessor and new value locally, including any use of the initial
value. For the ordinary reads require coherence as in
[FORWARD](FORWARD.md#eliminate-forwarding-choices). On each register
alone program order and the proposed history must admit a sequential
serialization.

Build the [graph on issues and landings](FORWARD.md#maximal-speed-with-motion)
with one vertex $T_i$ per thread instruction and $M_w$ per request
that writes. Use these arrows.

1. Program order on $T$, landing order on $M$ at each register and
   $T_w\to M_w$.
2. $M_w\to T_r$ for an ordinary read $r$ taking the version of an
   update or store $w$ of another thread.
3. For a fence $f$, $M_w\to T_f$ from all its required stores.
   For an update or blocking store $w$, $M_w\to T_j$ for each
   subsequent instruction on that thread.

**Proposition 2.** In addition to the local checks, the following
three conditions are necessary and sufficient.

* The graph is acyclic.
* If $v$ lands before $w$ at the same register, there is no path
  $T_w\leadsto M_v$.
* If the read $r$ at a register returns an earlier version than $v$,
  there is no path $M_v\leadsto T_r$.

Every arrow carries information. A cycle would need strict progress
on a line. The second condition expresses first arrival and the third
expresses visibility. An update observes the immediately preceding
landing at its register even if the issuing thread has pending
stores elsewhere. Earlier requests of the same thread to that
register necessarily land first. This gives necessity including
coherence.

For sufficiency use the undirected network construction in
[FORWARD](FORWARD.md#maximal-speed-with-motion). Give the $N$
vertices topologically ordered times separated by at least $2N+1$.
Give each arrow length the time difference minus one, except for
$T_w\to M_w$, which takes the full time difference. Connect components
with longer edges than the entire experiment. A simple path traversing
any arrow backwards costs more than the time available. Every directed
path fits. The only directed path from $T_w$ to $M_w$ is the direct
edge since any other would enter from an earlier landing, contrary
to the second condition.

Move each thread between its issue marks and each register between
its landings along shortest paths. These moves have slack. Each
request lands exactly where specified, since an earlier arrival
could follow the strictly slower register and beat the direct edge.
All required replies return in time by the new arrows. The other two
rules for ordinary reads are unchanged. An external source is visible
and all later versions are invisible. An own source is either visible
or forwarded, with no later visible version. For an initial read all
versions are invisible. This proves sufficiency.

### Blocking after every store

When all writes wait, collapse each request and its landing into
one vertex. With no further fences needed, the graph reduces to
$$
        H=(\text{program order}\ \cup\
           \text{landing order}\ \cup\
           \text{reads-from})^+ .
$$
For updates count the preceding-version edge in landing order.
Exactly two tests remain after checking the update functions.

1. $H$ is irreflexive.
2. A read can never miss a version that precedes it in $H$.

Only ordinary reads need the second test. Indeed a path through a
write can now leave its landing for the next issue. Expanding the
vertices back into issues and landings gives exactly the reachability
needed in Proposition 2. The first-arrival condition follows from
acyclicity. At one register the version of successive reads cannot go
backwards by test 2, later writes follow every observed version by
test 1, and earlier own writes are visible. This gives coherence.

For read/write histories this lies strictly between sequential
consistency and [strong release-acquire in the convention of the
ladder](LADDER.md#release-acquire-against-these-worlds).
A sequential order passes both tests and store buffering separates it.
For the other inclusion, happens-before is contained in $H$. Every
reversal of a happens-before edge by the extended per-register order
would either close a cycle or make a read miss an $H$-predecessor.
The unread-register test separates them. In strong release-acquire
neither initial read supplies an incoming reads-from edge, and either
order at $z$ passes its checks. With only one writer per register the
landing order already follows program order and the distinction
disappears.

If **all** instructions are blocking operations at registers,
including a read implemented as an atomic identity update, the answer
is sequential consistency. Topologically order the register actions.
Acknowledgments enforce thread order and each register acts in its
own landing order. With all signals arriving, any sequential order
can conversely be run one call at a time.

## Comparing worlds

**Proposition 3.** Give a fixed pair of worlds the free placement and
timing rules of [HORIZONS](HORIZONS.md). Inclusion of read outcomes
for ordinary read/write programs is equivalent to inclusion of
completed outcomes after adding these instructions. This includes
returned old values and success flags of atomic updates. The copy
can change all placements and dates. Calls are made in the prescribed
order, with any required waits. The trials test no timing equality.

The implication back uses ordinary programs alone. For the forward
implication record one completed run. Delay ordinary reads slightly
to make all comparisons to actual landings strict, and mark fences
slightly after any acknowledgment at equality. The other waits have
slack by the issue convention. There are finitely many operations.
Add a free final mark far enough after each required last reply.
Now use [the separating marks](HORIZONS.md#proofs) on each register,
treating updates as writes for the landing order. For each reply that
must reach a thread before a specified mark, place an extra separator
just after the landing, still early enough to signal that mark.
Require the request to reach this separator and the separator to
reach the mark. Such a separator exists by openness.

This is one finite pattern of reaches and misses. Copy it using the
ordinary outcome comparison. It preserves the order of the actual
landings and all the waits. Every update therefore gets the same
predecessor and the same value, inductively down the register order.
A never-arriving ordinary write may land beyond all observations in
the copy. It cannot have been required by a completed wait. With all
signals arriving the complete landing orders and final values also
copy. The conclusion does not extend automatically to blocked
trials, fixed deadlines, a prescribed architecture or an algorithm
forced to issue its next operation at the very first opportunity.

## Verification

Run `./check.sh replies forward`. The [reply check](../checks/replies_check.py)
compares the two graph descriptions for fully acknowledged stores,
constructs integer network distances for partially acknowledged runs
and tests the one-bank interpolation. The general arguments are
written proofs.
