# Lean verification of the non-induced oriented Erdős–Hajnal dichotomy

[HajebiDichotomy.lean](HajebiDichotomy.lean) checks the **whole main result** of [the note](../solution.md). Here a forbidden copy is an ordinary subdigraph: all required arcs are present, and extra arcs are allowed.

- `noninduced_oriented_dichotomy` and `noninduced_family_dichotomy`: for a single forbidden graph and for finite families, the existence of an acyclic forbidden pattern is equivalent to the joint power bounds and separately to the polynomial bound. The powers are **real**, and the polynomial is an arbitrary `Polynomial ℝ`. The code works with attained maximum acyclic set size, maximum independent set size, and minimum acyclic coloring size.
- `prescribed_girth_eventual`: for each integer girth $r\ge3$ and exponent $c\ge1$, for **all sufficiently large** $m$ there is an oriented graph on $m^c$ vertices of directed girth exactly $r$ and acyclic number less than $m$.
- The positive direction, including the topological ordering, tournament and Ramsey arguments, and conversion to real powers, uses no external mathematical input.

## Published input

[Hajebi’s amplification theorem (2026), Theorem 1.1](https://arxiv.org/html/2612.06264v1#S1.SS1) is the only external theorem. At parameter $h=r-1$, it supplies an $r$-ary hypergraph on $m^c$ vertices with ordered injective arcs, a common lexicographic labeling of any fewer than $r$ arcs, and an arc in every $m$-vertex subset. This is the eventual `AmplificationInput` used for Proposition 2. The classification only needs the weaker `CofinalAmplificationInput` (arbitrarily large $m$). Lean checks that the former gives the latter. The input is an explicit theorem argument; it is not a new axiom or proved in this package.

## Replay

Use Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib checkout, with dependencies available:

```sh
lake env bash /path/to/lean/replay.sh
```

The script checks [the shared core and positive bounds](HajebiAcyclic.lean), [the finite-family extension](HajebiFamilyBridge.lean), and [the real-power and polynomial statements](HajebiDichotomy.lean). The three final axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`. The older [standalone single-graph](HajebiCyclic.lean) and [finite-family](HajebiFamily.lean) replays are retained. [HajebiLexPower.lean](HajebiLexPower.lean) checks one separate lemma and is not a dependency of the classification.
