# A third dimension with repeated writes

| Possible at rest in | Impossible even with motion in | Reads alone | With last values |
|---|---|---:|---:|
| Euclidean 3-space and the round two-sphere | Euclidean and hyperbolic planes | 34 | 29 |
| Euclidean 3-space | round two-sphere, Euclidean and hyperbolic planes | 39 | 37 |

These are upper bounds. The lower bound at rest is [14](MINIMAL.md#the-lower-bound).
Placements and times are free. All registers are bits starting at zero. In the
negative results all threads and registers may move below signal speed, and signals
always arrive. No two writes to one register land simultaneously. No test needs
the full landing orders.

## Reverse a missed read

Take the [14 events](COMPACT.md#dimension-with-35-operations) labelled by the
nonempty proper subsets of four elements. Write $p_i$ for a singleton, $q_{ij}$
for a pair and $T_i$ for the triple **missing** $i$. We need just these facts.

* Each singleton can signal the three pairs containing it, and each pair can
  signal both triples containing it.
* For each $i$, $p_i$ cannot signal $T_i$.

They give exactly inclusion. If $S$ could signal $T$ and $i$ belonged to $S$
but not $T$, we could concatenate paths from $p_i$ through $S,T$ to $T_i$.
The [geometric obstruction](COMPACT.md#dimension-with-35-operations) therefore
rules out both planes.

The old program took $p_i$ to be a write landing and $T_i$ a read that missed
it. The proof of [the 40 operations](../PhysicalMemory/DimensionFortyEvents.lean)
uses another way to prevent a signal. If a thread issues a write and **then**
does something, the later issue cannot signal the write's landing. Otherwise
the write could have arrived strictly earlier. This uses first arrival even when
the receiver moves. Use the later issue for $p_i$ and the landing for $T_i$.
Now several paths can enter $T_i$ simply by landing earlier at the same register.

## 29 operations with last values

For $i=0,1,2,3$ start a thread $P_i$ with `Wz_i=1 Wx_i=1`. For every pair
$i<j$ with complement $k<l$ use the following row.

```
Qij   Rx_i=1  Rx_j=1  Wz_k=0  Wz_l=0
```

Continue $P_0$ with $Q_{03}$, $P_1$ with $Q_{01}$ and $P_3$ with $Q_{23}$,
omitting the read of the thread's own $x$ in each. The other three rows are
separate threads. Require the final value of every $z_i$ to be one.
This takes $8+6\cdot4-3=29$ operations.

Take $p_i$ to be the issue of the write to $x_i$, and $T_i$ the landing of
the one at $z_i$. The preceding observation gives the four missing signals.
The first zero write on $Q_{ij}$ is issued at $q_{ij}$. Both singletons can
signal it by the external reads or thread order. Both zeros land before the
ones on their registers, since those ones are final. Thus $q_{ij}$ can
signal $T_k$ and $T_l$.

## 34 operations with reads alone

Reverse only index zero. The other three singletons are still landings.

```
P0    Wz=1  Wx0=1  Rx1=1  Wy1=1
Pi    Wx_i=1                                    (i = 1,2,3)
Q0i   Rx0=1  Rx_i=1  Wy_i=1                     (i = 2,3)
Qij   Rx_i=1  Rx_j=1  Wz=0  Ry_i=1  Ry_j=1  Rx_k=0  Rz=1
                                                (1 ≤ i < j ≤ 3, k = 6-i-j)
```

This takes $4+3+6+21=34$ operations. Mark $p_0,T_0$ as above, using $z$
instead of $z_0$. For $k>0$ mark the landing at $x_k$ and the read missing it
as $p_k,T_k$. The four missing signals follow. Use the issue of the write to
$y_i$ for $q_{0i}$, and the issue of the zero on $Q_{ij}$ for $q_{ij}$.
The reads of ones from $x$ and thread order give all singleton-to-pair
paths. The hits on $y$ and thread order give all paths into $T_k$ for $k>0$.

The last read of $z$ on each $Q_{ij}$ gives the remaining path into $T_0$.
If its own zero were still pending it would return zero by forwarding. Since
the zero is visible and it reads one, its zero must have landed before the
unique one. Other zeros can only hide the one. This works for all three
writers separately.

The [35-operation lower bound](COMPACT.md#how-many-operations-does-the-subset-argument-need)
assumes single writes and a missed read for every missing signal. Both
assumptions change here. The old 34 with moving threads and one write per
register still cannot run at rest.

## Excluding the round sphere

Modify the 34 as follows.

* Replace $P_1,P_2,P_3$ by a single thread writing $x_1,x_3,x_2$ in that order.
  All reads of those registers remain external.
* Prepend a write of one to a fresh register $w$ on this thread and on $P_0$.
* Append a read of zero from $w$ to each of $Q_{12},Q_{13},Q_{23}$.

This gives **39**. With final $z=1$ remove the reads of $z$ on $Q_{13}$ and
$Q_{23}$ for **37**. The last value forces the three zero landings before
$T_0$. Keep the read on $Q_{12}$ so $T_0$ can signal a read missing $w$.

Let $L$ be the **earlier** of the two landings at $w$. Every subset event
is reachable strictly early from at least one of the two write issues.
If it could signal $L$, it could signal that issue's own landing by following
the register, contradicting first arrival. Conversely every triple can signal
a read missing both writes to $w$. This includes $T_0$ by the retained hit.
A signal from $L$ to any subset would reach such a read, making it return
one. Thus $L$ is unrelated to all 14 events. The
[spherical patch argument](COMPACT.md#three-dimensions-and-not-a-sphere)
would put their signal order in the Euclidean plane, a contradiction.

## Checking the placements

Run `./check.sh reverse`. The [checker](../checks/reverse_check.py) gives
integer positions in 3-space and integer directions on the unit sphere.
Independently of the coordinates, it builds the forced signal paths from the
program and observed values. It checks the four missing signals, finds an
event for each of the six pairs between the right singletons and triples,
and checks both sides of the extra landing argument for the 39 and 37.
The 29 reuse sites of the 35 in reverse, exchanging the roles of singletons
and triples and complementing the pairs. The 34 use a separate placement.
For the 39 and 37 the merged writer sits at $x_2$ and changes its issue times
to keep the three landing times within one tick of the old ones.

A tick is a quarter unit in space or a milliradian on the sphere. Integer
square roots bound the distances in space. On the sphere consecutive Taylor
sums bound the cosines at the ends of each proposed interval, with the
usual $3.141<\pi<3.142$ for antipodes. The checker separates every pair of
effective times that the replay compares, then checks forwarding, read values
and the specified last values. The Euclidean schedules also work locally in
higher-dimensional manifolds by [local replay](COMPACT.md#three-dimensions-and-not-a-sphere).
The new programs have written proofs and exact replays. The Lean proofs cover
the underlying geometric obstructions and the earlier 35 and 40.
