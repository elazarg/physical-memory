# Spacetime as a Memory Model

Two threads each write a bit and then read the other bit. Both can read zero if
the writes are still in flight. Turn the question around. Given all the read
results that finite programs can produce, what can we learn about the world
their signals travel through?

The notes argue that the observable information is exactly which finite
patterns of **who had heard of what** are possible. With freely moving parts
in a spacetime, this becomes a question about finite orders of events.
That is where the two proposed papers meet.

| Start here | What to look for |
|---|---|
| [Slides](https://claude.ai/artifact/8VLbQqpUs8w9M3rwJ4Z7Ra) · [source](deck/README.md) | The current overview for a reader without the background, with figures to play with. The first seven slides are a short version for readers from programming languages and systems. If you know the setting, start with the slide "The theory on one page". |
| [Illustrated introduction](explainer/index.html) | Run the examples in a browser. This is the early, self-contained introduction. |
| [Research guide](notes/README.md) · [theory](notes/THEORY.md) | The model, the main statements and their scope |
| [Research directions](notes/DIRECTIONS.md) | Open problems, later answers and experiments that distinguish the remaining possibilities |
| [Core papers](papers/README.md) · [twenty-five companion manuscripts](papers/FOLLOWUPS.md) | The question for each paper, sources for the proofs and points to review |
| [Shortest tests](notes/TABLE.md) · [prior work](notes/PRIOR.md) | Evidence for individual claims and limits on priority claims |
| [Reconstruction](notes/RECONSTRUCTION.md) | The precise inverse problem for closed spaces and the two branches of its proof |

One way to follow the knowledge question is to ask whether
[two readers may compare their records](notes/POOLING.md). In the plane
that change can turn one release date into arbitrarily many, even for
one bit. In general normed spaces it leads to a sharp bound on
[covering a unit sphere](notes/SPHERE-COVERS.md). Even with individual
readers, the shape of that sphere determines [how many bits one launch
can require](notes/BIT-COST.md). Eight readers can force 29 bits in
the Euclidean plane. With only eight relay sites the same example
costs 56 bits.

Keep the messages classical and change what the senders can share
before receiving their inputs. With [unrestricted lengths](notes/SENDERS.md)
the same input distinctions are possible using classical or quantum
sources on the same sets of senders. With short words, just changing
[which labs share a quantum state](notes/SOURCE-SIZE.md) can raise the cost
from eight bits to nine. In a family with one sender per edge, the
[exact cost](notes/FOUR-LABELS.md#senders-on-edges) is determined by
a connected vertex cover. Even with ordinary shared coins, reporting
[two promised sums](notes/SUBGROUP-SUMS.md) can cost nine bits when
one costs five.

Allow small decoding errors. [Near-perfect answers](notes/ROBUST-SUMS.md)
still certify a common state, with an error factor depending only on the
answer alphabet. For one bit per sender the [sharp curve](notes/BINARY-SUMS.md)
changes at four laboratories and changes back at five. If every source
misses a laboratory, perfect performance can be impossible while
[coherent majority voting](notes/MAJORITY.md) gets arbitrarily close
as the number of laboratories grows. The leading loss of this
vote is optimal even with arbitrary additional stabilizer states on
proper subsets and W states on all the laboratories.

Now let two laboratories receive quantum inputs. They must send
before hearing from each other. With finite entanglement and one
simultaneous exchange, [exact implementation](notes/ALGEBRAIC.md)
of a joint unitary is possible precisely when local choices of bases
make its entries algebraic. For a projective measurement, a reader
can recover the outcome from two classical records under the same
condition on the projectors. For two-qubit gates the worst-case
number of shared qubits with classical messages grows only
logarithmically in the degree and coefficient bit length of the
minimal polynomials. With [diamond error $\epsilon$](notes/PRECISION.md)
the cost is $\Theta(\log\log(1/\epsilon))$ for almost every two-qubit
gate. At infinite rank, 24 bits each of initial entanglement entropy
and expected message length suffice for every two-qubit gate exactly.

What if [several remote switches](notes/SWITCHES.md) choose which
measurement to make on one unknown input? On a tree of laboratories
and sources, a weight on each link gives all the communication and
entanglement rates. For three switches which act in pairs on two
qubits, the input lab needs five bits with independent pairs. One
shared quantum source brings the cost down to four. If each
switch has half a shared qubit per input qubit and one missing
word must [hide the answer](notes/PRIVATE-SWITCHES.md), the
allowed pairs form a graph. Each switch needs one bit per input
qubit, plus half a bit exactly at the vertices on triangles.

Can [one measurement serve all possible teams](notes/LINKING.md)?
Give five labs a pentagon graph state, one qubit each. One
measures before the other four form two teams of two. If only
two of the three splits are allowed, the teams can always
obtain two Bell pairs. Allow all three and one copy fails.
Two copies give four pairs every time. The exact
worst-case copy count for pure stabilizer states depends on
how many requested splits cross pairwise.

There is a related question about [linear records](notes/WIDTHS.md).
Encode twelve bits in five six-bit records. A reader asks
for any two sums of records. Over a field, four specified
dependencies force a fifth. Binary matrices can give exactly
the four, with every other inequivalent pair revealing all
twelve bits. Five records are the first dimension in which
the two types of linear representation can differ.

What if the carriers themselves are quantum? Give [seven labs](notes/LOCAL-STATES.md)
one bit each and let all seven read a classical message together.
If every five must still consider every message possible, the sender
can use three messages. Qubits give sixteen. Require identical
probabilities at every five, and those counts fall to two and eight.
A [deadline on a circle](notes/CIRCULAR-STATES.md) changes which sets
can meet and gives a different answer.

Allow the storage per lab to grow. [Three rules](notes/MARGINALS.md)
then decide which groups can see a maximally mixed state while
the whole state is pure. The same construction gives [an exact
rate for quantum storage](notes/MATROID-ERASURES.md) when the allowed
large losses are matroid bases, every loss of a specified smaller
size is also allowed, and the receiver knows which sites were lost.
For example, on five sites require recovery after any single loss or the loss of any two
of the first three. With three carrier units per site, the
optimal ratio corresponds to five units of quantum information
in total. It is attained at a sufficiently large block size.

These are research drafts. Several arguments have been revised after errors
were found. They still need independent mathematical review. The executable
checks cover finite cases, examples and individual calculations. The main theorem of the
memory paper, that two worlds allow the same outcomes exactly when the same finite patterns occur in them, and that of the
[geometry paper](https://hexagonmath.org/abs/2612.10834v1), that finite orders of events determine a closed Riemannian manifold up to scale, **are proved in Lean**. So is the theorem of Hawking, King, McCarthy and Malament for strongly causal spacetimes, in a
[form for another library](upstream/README.md). [Lean formalization](papers/LEAN.md) says what else is proved and what is not.

## Reproduce the experiments

Use Python 3 with a virtual environment and a C++20 compiler named `g++`.
The pinned packages were tested with Python 3.14. Run from the project root.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
./check.sh check table closed          # three quick checks
./check.sh                            # standard suite
./check.sh --slow                     # longer searches, including ladder
```

Use `./check.sh --list` to see names, `./check.sh --slow --list` to see the
expanded cases, or `-j 1` to run one script at a time. The default is two.
To see a checker's output and its options, run it directly, for example
`.venv/bin/python -B checks/closure_check.py --show`. The [rotation
search](notes/MOTION.md) and [hardware benchmark](notes/LADDER.md) are
separate experiments. The suite works offline after installation.

## Manuscripts and Lean

The research repository owns the notes, checks, paper plans and Lean
code. **`overleaf/` is reserved for a separate Git clone.** It is ignored here.
Clone directly into that directory, then use `git -C overleaf status` to see
manuscript changes. The research checkout and its checks work without it.

[Paper.lean](Paper.lean) and [PaperGeometry.lean](PaperGeometry.lean) are the entry points for comparing the
formal statements with the two papers. [FiniteCausalOrders/Statements.lean](FiniteCausalOrders/Statements.lean) states the main theorems of the geometry
paper over Mathlib alone. [Notes.lean](Notes.lean) does the same for the short programs,
the tests for motion and the reconstruction of fixed delay tables in the notes and slides. The proofs are in `PhysicalMemory/`. [Lean formalization](papers/LEAN.md) has the build commands, the coverage and the
plan, and the [audit plan](papers/README.md#lean-audit) the rules for adding statements.

## License

[Apache License 2.0](LICENSE).

## History

The first 54 commits reproduce the history of `fresh/observation/physical-memory/`
through `fresh` commit `9f1426d`. At the import boundary `88277e2` the root tree
is identical to that original directory. Removing the prefix changed commit
IDs. Subsequent commits separate the notes and checks. Use
`git log --follow -- notes/COLLAPSE.md`, for example, to read through the move.
