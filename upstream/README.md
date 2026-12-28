# HKMM for pseudo-riemannian

[HKMM.lean](HKMM.lean) implements the strongly causal case of
[issue 78](https://github.com/or4nge19/pseudo-riemannian/issues/78).
The entry points are in `PseudoRiemannian.TimeOrientation`.
It is proposed there as [pull request 79](https://github.com/or4nge19/pseudo-riemannian/pull/79),
with the modules of the proof copied and renamed.

- `hkmm` takes two smooth, time-oriented Lorentzian manifolds without
  boundary, both strongly causal, of equal finite dimension at least three.
  Its only hypotheses on the bijection are preservation and reflection of
  `coneStructure.ChronoLT`. It proves smoothness of the map and its inverse
  and gives a smooth positive function Ω with
  $g'_{f(x)}(Df_x v,Df_x w)=Ω(x)g_x(v,w)$.
- `hkmm_timecone` proves that the differential takes each future timelike
  vector to a future timelike vector.

## Checking the upstream statement

Run this from the repository root. A first run fetches the pinned source
and builds the relevant modules under `.lake/`. Later runs reuse the build.

```sh
./upstream/check.sh
```

To use a local checkout containing the pinned commit, pass its path as
the only argument. The script reads the commit with `git archive`, so
uncommitted changes in that checkout do not affect the test.
[HKMMCheck.lean](HKMMCheck.lean) rejects extra axioms in either result,
including any use of `sorry` in their dependencies.

The [snapshot](https://github.com/or4nge19/pseudo-riemannian/tree/f1a4f6f3fec10ca084a8f417ee8c572bb08e495f)
targets Lean 4.36. The check runs on the local Lean and Mathlib 4.37.1
pins. It adapts the arguments of `smulRightL`, imports the product tangent
cone lemmas and adjusts three proofs for changed simplification rules.
Some of the snapshot's exterior algebra definitions now exist in Mathlib.
The temporary copy of `IndexForm` therefore includes just the regularity
proofs needed by `CausalDisplacement`, with their original source notice.
The script leaves both checkouts and their dependency pins intact. The
native build on Lean 4.36 is done by the CI of the pull request.

## Proof and dependencies

The part depending on pseudo-riemannian is confined to [HKMM.lean](HKMM.lean).
Strong causality gives an Alexandrov basis. In a convex normal neighborhood,
the signed interval is the negative radial quadric since upstream uses
positive timelike squares. Reversing the displacement preserves its square.
Moving the initial point a little into its radial future, still in the
chronological past of the endpoint, shows that chronology implies strictly
timelike displacement. Radial geodesics give the converse and recover the
quadratic form by differentiation. Finally the ratio of the two squares on
a local timelike section proves smoothness of Ω.

The reusable proof starts at [HKMM/Manifold.lean](../PhysicalMemory/Geometry/HKMM/Manifold.lean).
The check copies its eight modules plus `Position`, `Separated` and `Web`.
These depend only on Mathlib. The product and plane-wave applications
are part of the normal `lake build` in this repository. They are independent
of the upstream check.
