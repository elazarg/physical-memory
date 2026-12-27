# When does a register become public?

Alice sends a bit down a long path to a register. Can Bob know that
Alice has already made her choice, yet have time to make his own choice
before he learns hers? Can both choices become public without either
player having to act again?

This is the commit and reveal question from Vegas. It suggests a question
about memory even before we give the players anything to win.

**Open question.** Which protocols specifying who can tell what at each
decision can be realized by fixed placements, scheduled writes and passive
propagation? This is a sketch. The epistemic model is informal.

## A write can be fixed before it lands

Put Alice at 0 and Bob at 1 on a line. All parts stay at rest. Signals
travel at unit speed and always arrive. Each slot has a fresh register.
At the appointed time a sampler at the writer takes one bit, counting
silence as zero, and sends it irreversibly along the designated path.
The register passes on the value as soon as it lands. Each player
remembers their own choices and automatically records the replies.

Suppose the rules, schedule and synchronized clock are common knowledge.
Once the slot closes it is common knowledge that a bit has been fixed,
even while the write is in flight. Nobody needs a receipt. If the sender
can instead skip the slot altogether, evidence of submission needs a
path of its own. Automatic publication also removes the option of
withholding a reveal.

Let Alice make two choices. A bit sent at time $s$ from $a$ through a
register at $m$ reaches a reader at $b$ at $s+|a-m|+|m-b|$.

| Bit | Sent | Register position | Lands | Reply at Alice | Reply at Bob |
|---|---:|---:|---:|---:|---:|
| $x$ | 0 | $-8$ | 8 | 16 | 17 |
| $y$ | 4 | $-2$ | 6 | 8 | 9 |

At time 12 both bits have landed. The value of $y$ is common knowledge.
Bob can choose then, before the reply carrying $x$ reaches him. If all
four bit pairs are possible and Bob sees only the replies, either value
of $x$ is still possible for him. If it is common knowledge that Alice
copies $x$ into $y$, he already knows both. By time 18 both values are
public in either case. The registers never need to consult a clock.

More generally, for a desired publication time $r>s$, put the register
at distance $(r-s)/2$ from the writer. The reply returns to the writer
at $r$. By the triangle inequality it reaches every lab within $D$ of
$r$ in time, where $D$ is the diameter of the labs in travel time.
Leaving the interval $[r-D,r+D]$ free of decisions lets a protocol
treat the staggered replies as one public reveal.

The restriction on paths matters. A direct signal from Alice at time 0
could reach Bob at time 1. Distance delays the reply through the register.
Keeping Bob from seeing the outgoing signal or receiving a separate
message is an assumption about the apparatus.

## From arrivals to common knowledge

[Execution.Known](../PhysicalMemory/Program.lean) asks whether news of
a landing has reached an operation. Even if everyone *can* read a bit,
Alice may be unsure whether Bob looked. Both may know the bit while
Alice still doubts that Bob knows it.

Fix a public time and consider all admissible histories. Give player
$i$ the local observation history $V_i(h)$. For a variable $X$ on histories,
its value is common knowledge at every history exactly when each player
can recover it alone, with a function $f_i$ satisfying

$$
X(h) = f_i(V_i(h)) \qquad \text{for every admissible }h.
$$

Indeed, join histories when some player has the same view in both.
Each step preserves $X$, so every finite chain does too. Conversely,
common knowledge implies constancy along each player's own edges.
In the example the delivery guarantee makes the reply available in
every player's view by the agreed deadline. Arrival times can differ.

For decisions at different times, Ben-Zvi and Moses study common
knowledge among pairs of agents and times in
[Agent-time Epistemics and Coordination](https://arxiv.org/abs/1203.5399).

## Which way does the question go?

Given geometry, communication rules and a protocol, we can work out
the local views and hence the knowledge they support. In the other
direction a global session type could specify what becomes public and
which histories each role must still be unable to distinguish at its
choices. Compiling it would constrain where to put the registers and
when to sample them. Many layouts could work.

The [pattern experiment](PATTERNS.md) asks whether *some* placement
and schedule produce a given read outcome. Here *one* apparatus must
give the right views across *all* plays, including deviations.

Vegas adds actions, payoffs and strategic reasoning. To see why the
private views matter, let Bob win for guessing $x$ at time 12. An
early peek can change his winning chances even if the published bits
and the times of publication stay the same.
