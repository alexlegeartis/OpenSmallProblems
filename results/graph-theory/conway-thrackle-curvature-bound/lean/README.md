# Conway's thrackle bound: Lean formalization

[OSP.Thrackle.thrackle_curvature_bound](ThrackleSources.lean) checks the improved edge bound for an arbitrary finite planar thrackle. A drawing consists of injective continuous edge arcs with distinct vertices, the prescribed intersection for adjacent edges, and exactly one local topological crossing for independent edges. For a graph with `n` vertices and `m` edges the endpoint gives
`m ≤ floor(max(6n/5, (256n − 265κ)/206))`, with `κ = 1` for every graph and `κ = 2` when the graph is bipartite.

Lean checks the actual patch construction and gap pairing, the exact boundary count, the closed-component case, the four payments, and the curvature inequality. It also verifies leaf deletion, the decomposition into connected components, and the integer rounding. The patch Euler inequality is proved by a finite incidence argument over the field with two elements.

## Published inputs

The following are ordinary typed theorem parameters in [ThrackleSourcesData.lean](ThrackleSourcesData.lean), not added Lean axioms.

- `FilkovicEmbedding`: [Filković, Lemma 4.2](https://arxiv.org/html/2612.01414v1) supplies the finite cellular embedding with even facial lengths at least six and the indicated Euler characteristic. The input uses a finite signed ribbon representation of the embedding, including its face-side and vertex-corner incidences.
- `FilkovicShortCycles`: the intersecting-cycle consequence of [Filković, Theorem 1.1](https://arxiv.org/html/2612.01414v1), in the form used in [Song, Lemma 2(b)](https://arxiv.org/html/2612.06932v1), for cycles with different vertex sets.
- `SongEmbeddingFacts`: the local facts for the actual thrackle drawing and its cellular embedding from [Song, Lemmas 2–3 and the proof of Lemma 4](https://arxiv.org/html/2612.06932v1). These include the simple short faces, required local arc exclusions, the marked-side counts, the regular 12-face pattern, and the implication from two short corners at a degree-two vertex to a copy of the theta graph. The new patch, its payments and the improved bound are not among the inputs.
- `SongThetaExclusion`: [Song, §6](https://arxiv.org/html/2612.06932v1), the computer-assisted exclusion of the graph with internally disjoint branches of lengths 2, 8, and 8. The exact 17-vertex graph is specified in Lean.

The endpoint uses only the standard kernel axiom list `[propext, Classical.choice, Quot.sound]`.

## Replay

Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib checkout with its dependencies built:

```sh
lake env bash /absolute/path/to/this/lean/replay-deps.sh
```
