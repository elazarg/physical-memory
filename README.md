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
| [Slides](https://claude.ai/artifact/8VLbQqpUs8w9M3rwJ4Z7Ra) · [source](deck/README.md) | The current overview for a reader without the background, with figures to play with. Start with the slide "The theory on one page" if you know the setting. |
| [Illustrated introduction](explainer/index.html) | Run the examples in a browser. This is the early, self-contained introduction. |
| [Research guide](notes/README.md) · [theory](notes/THEORY.md) | The model, the main statements and their scope |
| [Paper plans](papers/README.md) | The question for each paper, sources for the proofs and points to review |
| [Shortest tests](notes/TABLE.md) · [prior work](notes/PRIOR.md) | Evidence for individual claims and limits on priority claims |
| [Reconstruction](notes/RECONSTRUCTION.md) | The precise inverse problem for closed spaces and the two branches of its proof |

These are research drafts. Several arguments have been revised after errors
were found. They still need independent mathematical review. The executable
checks cover finite cases, examples and individual calculations. **No result
has been formalized in Lean here yet.**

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

The research repository owns the notes, checks, paper plans and future Lean
code. **`overleaf/` is reserved for a separate Git clone.** It is ignored here.
Clone directly into that directory, then use `git -C overleaf status` to see
manuscript changes. The research checkout and its checks work without it.

[Paper.lean](Paper.lean) reserves the single entry point for auditing the
eventual formal statements against the papers. The [audit plan](papers/README.md#lean-audit)
explains how to tell which claims have been checked. The formal scope,
dependencies and toolchain are open until the manuscripts take shape.

## History

The first 54 commits reproduce the history of `fresh/observation/physical-memory/`
through `fresh` commit `9f1426d`. At the import boundary `88277e2` the root tree
is identical to that original directory. Removing the prefix changed commit
IDs. Subsequent commits separate the notes and checks. Use
`git log --follow -- notes/COLLAPSE.md`, for example, to read through the move.
