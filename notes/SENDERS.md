# What can several senders make known?

## The missing middle message

Alice knows $x$, Carol knows $y$, Bob knows neither. All four pairs
of bits are possible. The three must send simultaneously. Can a reader
learn **exactly** $x\oplus y$?

Alice and Bob have a shared random bit $r$. Bob and Carol have another
one $s$. Every pair of random bits is possible for every input.
They send

| Alice | Bob | Carol |
|---|---|---|
| $x\oplus r$ | $r\oplus s$ | $y\oplus s$ |

The three messages add modulo two to the answer. Every triple of that
parity is possible, and every proper subset of the messages leaves
all four inputs possible. So the reader knows the answer while still
considering both values of each bit possible.

Suppose Bob's message arrives too late. **No change of encoding can
make this work**, even if the messages can be arbitrarily long. To
keep $00$ and $11$ indistinguishable, the possible messages from Alice
must be the same on her two inputs. The same holds for Carol.
Their independent sources then allow every combination of those
messages on all four inputs. This argument also works with two
independent entangled pairs. Bob's unreported measurement cannot
change what Alice and Carol jointly observe.

This can be a literal memory test. Put the senders at $-1,0,1$ on
a line and the reader at 2. Keep everything at rest. Release at time 0,
use unit speed, immediate forwarding and guaranteed arrival. At time
4 the reader hears all three replies with registers at the senders.
Moving just Bob's register to $-2$ delays his reply to time 6.
The random bits were distributed before the inputs were chosen.
The reader sees only labelled replies. There is no private link from
Bob to either of the others after the choices.

## One round, many observers

Use a finite set of inputs $H$ and the
[exact criterion for knowledge](DISCLOSURE.md#what-is-being-compiled).
Observer $i$ starts with data of partition $B_i$, sees exactly the
messages in $V_i$, and should finish with partition $E_i$. Thus for
**each possible record** at $h$, the inputs compatible with it must be
exactly $[h]_{E_i}$. Include a group as another observer, using unions
of visible sets and intersections of initial and target relations, to
ask for distributed knowledge too. Arbitrary nested and common knowledge
about the inputs then follow.

Each sender $c$ has one output channel and initial data of partition
$A_c$. It may use only these data, private coins and the sources it
shares. Channels are labelled. A sender here is a **single output**.
A lab producing several words for different audiences can be split
into several senders with the same input and a shared source. A joint
quantum operation delivering separate outputs would be a different rule.

* The schedule, audiences and local input functions are fixed and public.
  No sender learns another message before sending. Every sender outputs
  one classical word of fixed finite length. The designer chooses the
  lengths. There are no omissions, extra observations or discarded trials.
* Sources are independent of $h$ and of one another. In the classical
  model each gives a private random value to its participants. Its size
  is unrestricted. The observers do not see these values. For a sender
  also acting as a reader, its input can be in $B_i$, but inspection of
  its private coins is outside this model.
* Draw an edge between senders sharing a source. A source shared by
  three or more gives every pair an edge. In constructing a protocol
  one may use fresh independent parts of that source on different edges.
  Unused participants ignore them.

For each observer, **first remove all senders whose messages it misses**.
Take the connected components of the remaining graph, including single
vertices. Call this list $\mathcal D_i$. Connectivity through a missing
message is no help, as in the example.

For each such component $D$, define
$$
 A_D=\bigcap_{c\in D} A_c,\qquad
 J_D=\operatorname{Eqv}\left(A_D\ \cup\
                   \bigcup_{j:\ D\subseteq V_j} E_j\right).
$$

Here $\operatorname{Eqv}$ closes under equivalence, so a sequence of
the listed identifications counts. $A_D$ describes the joint input data
of the senders in $D$. The other terms come from **all** observers who
see every message in $D$, including those for whom $D$ is part of a
larger connected component.

**Theorem.** An exact classical implementation exists if and only if

$$
\boxed{\displaystyle E_i=B_i\cap\bigcap_{D\in\mathcal D_i} J_D
        \quad\text{for every }i.} \tag{1}
$$

With no messages the right side is $B_i$. The test is polynomial in
explicit finite tables of the inputs, partitions, views and source
incidences. For a list of pools, count the size of that list.

This includes the two [single sender tests](DISCLOSURE.md#the-two-tests).

* With no shared randomness every component is a singleton. Even
  private randomization at each isolated sender buys nothing.
* With a source shared across all channels each nonempty $V_i$ forms
  one component. If all senders know $h$ and readers start with no data,
  (1) just says that seeing more channels can only improve knowledge
  and that seeing none conveys no information.
* With prior data the equivalence closure matters. Suppose three
  inputs are $0,1,2$. Two observers of the same message must keep
  $0,1$ and $1,2$ together respectively. Then even a third observer
  who starts out knowing whether the input is 1 cannot use that word
  to distinguish 0 from 2. Equality of possible messages is transitive.

## Proof

**Necessity.** At fixed input $h$, let $S_D(h)$ be the set of possible
tuples of messages on $D$. It depends only on the inputs there.
Moreover if $D\subseteq V_j$ and $h\,E_j\,k$, then
$S_D(h)=S_D(k)$. Indeed, extend any tuple in $S_D(h)$ to an actual
record of $j$. The exact requirement says that this same record is
possible at $k$. Reverse the roles of the inputs for the other inclusion.
Thus $S_D$ is constant on $J_D$-classes.

For a given $i$, the support of its whole message tuple is the Cartesian
product of the $S_D(h)$ over its components. Two different components
use disjoint sets of sources. Inputs are held fixed in taking this
product. Hence inputs related by the right side of (1) give identical
sets of possible records and must be related by $E_i$. The reverse
inclusion holds because $i$ remembers its prior data and every $J_D$
in this intersection includes $E_i$.

**Sufficiency.** Use the lemma below independently for each different
component $D$ on the lists. In a separate field of the messages from
$D$, encode the class of $J_D$. This is a function of the joint local
data there since $A_D\subseteq J_D$.

Observer $i$ can read its own component labels. With its prior data
these determine $E_i$ by (1). For every field it sees in full, even one
intended for another observer, $E_i$ preserves that label. A proper
part of a field has unrestricted support. Since all fields use
independent coins, every $E_i$-alternative is still possible for the
actual record. This proves exactness. $\square$

## A connected set can report any one function

**Lemma.** Let $D$ be a finite nonempty connected set of senders.
Any finite label of their joint local data can be reported in one
round so that

1. The tuple determines the label and has exactly the same distribution
   for any two inputs with that label.
2. Every proper subtuple has a distribution independent of the input.

Only independent coins on the edges of the induced graph and local
coins are needed. In particular, no one needs to know the joint input
or have a coin shared by all.

**Proof.** Work one bit of the label at a time. We first write that
bit as a product of permutations of five letters. The product is a
fixed three-cycle when the bit is 1 and the identity otherwise. Each
factor is a function of just one sender's data. Here is the short
version of the group program construction.

* Test equality with one specified tuple of local data by AND of one
  local comparison per sender. A local comparison can select any desired
  three-cycle on success and the identity on failure.
* For an AND of two tests with products $u,v$ use the product
  $uvu^{-1}v^{-1}$. It is the identity if either test fails. To make
  it $(1\,2\,4)$ on success choose $(1\,2\,3)$ and $(1\,4\,5)$
  as the two success values, composing right to left. Relabel the
  letters for any desired three-cycle. An inverse product just reverses
  and inverts its factors.
* Concatenate these products for the **distinct** allowed local tuples
  where the output bit is 1. At most one test succeeds. A constant
  bit can be sent as a constant. A balanced AND tree padded to the
  next power of two uses $O(|D|^2)$ factors per tuple.

Use a path in $D$ between each pair of consecutive owners of factors.
Insert identity factors at the intervening vertices. Ensure every
sender occurs by inserting a walk visiting all of $D$ if needed.
This is an order of **places in the word**. No signal travels along
the walk. The schedule still has just one round.

Write the resulting factors as $g_1,\ldots,g_m$. For each interior
boundary $j$, the two consecutive owners share a fresh independent
uniform permutation $r_j$, local if the owners coincide. Set
$r_0=r_m=1$. Each sender reports all its factors in the form

$$
                   y_j=r_{j-1}^{-1}g_j r_j .
$$

Their product is the desired product by cancellation. The tuple is
uniform on all tuples with that product. Given $y_1,\ldots,y_{m-1}$
we recover the pads uniquely in order, and the product fixes the last
entry. For **any** missing position the product equation determines
that position uniquely from the others, so every proper subtuple is
uniform. Every sender occurs, as required. The construction has
polynomial length for explicit input tables, since each inserted path
can be chosen simple. $\square$

## Where quantum mechanics enters

Allow each independent source to distribute an arbitrary multipartite
state to its own senders. Each sender measures locally with a choice
depending on its input, producing its one classical message. Include
ordinary correlated classical data as a special case. The observers
still see only their initial data and the designated classical words.

**Corollary.** The attainable exact input partitions are identical
in these two models, on every fixed graph of sources and audiences.

In the [quantum network model, Eq. (6)](https://arxiv.org/pdf/2104.10700#page=5),
the source states form a tensor product and the outcomes have a joint
Born distribution. Summing over the outputs outside a set replaces
those measurements by identities. The marginal therefore depends
only on the local inputs of the set. On different induced components
the surviving states and measurement operators factor, hence their
joint support is a Cartesian product. These are precisely the two
properties used in necessity. The sufficiency construction is already
classical and can be implemented by shared classical states.

The conclusion is about **which knowledge of the original inputs can
be attained**. It does not simulate quantum outcome distributions or
even their joint supports. It allows changing the message alphabet.
With a bound on word length, [even the same exact input partitions](KNOWLEDGE-COST.md)
can require fewer bits with entanglement. With a fixed output task
the [magic square](LADDER.md#entanglement) already distinguishes the
models. Nor does the proof concern moving
quantum systems sent between the labs during the round, private
quantum registers held by readers, or selection on a later outcome.

## Checks and context

[Lean](../PhysicalMemory/Senders.lean) checks both directions of (1)
for classical independent edge and private coins, including the
construction of the group program and its support. The proof uses
Boolean combinations of local tests for membership in each class.
`Notes.knowledge_network` concerns exact supports. Probability, size
bounds, the extension to multipartite sources and the quantum argument
are on paper.

Run `./check.sh senders`. The [checker](../checks/senders_check.py)
includes the component test `labels`, the three-sender example with
all eight views and the obstruction from prior data. It also constructs
30 group programs on paths and checks which inputs can reproduce a
sampled record with one sender missing.

Try the opening example in `.venv/bin/python` from the project root.
Each tuple lists the values on $00,01,10,11$ in that order.

```python
from checks.senders_check import labels

edges = [(0, 1), (1, 2)]
blank = (0, 0, 0, 0)
inputs = [(0, 0, 1, 1), blank, (0, 1, 0, 1)]
parity = (0, 1, 1, 0)
assert labels(edges, inputs, [{0, 1, 2}], [blank], [parity]) == {(0, 1, 2): parity}
assert labels(edges, inputs, [{0, 2}], [blank], [parity]) is None
```

[Feige, Kilian and Naor](https://doi.org/10.1145/195058.195408) and
[Ishai and Kushilevitz](https://cris.technion.ac.il/en/publications/private-simultaneous-messages-protocols-with-applications/)
study private simultaneous messages. [Ball et al.](https://arxiv.org/abs/2610.21216)
distinguish equality of supports from equality of distributions.
The construction above uses [Barrington's group programs](https://doi.org/10.1016/0022-0000(89)90037-8)
and [Kilian's randomization](https://dspace.mit.edu/entities/publication/0d4a535b-bae0-46bd-8c45-5df371ca888d).
The point here is to apply these tools on the **induced** graph seen
at each checkpoint and enforce all requested information partitions
at once. No claim of priority is intended.
