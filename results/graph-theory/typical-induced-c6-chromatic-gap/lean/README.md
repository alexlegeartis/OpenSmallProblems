# Typical induced C6-free graphs: Lean formalization

The theorem `OSP.InducedC6.typical_induced_C6_chromatic_gap` in `TypicalInducedC6.lean` checks the full argument in the [mathematical note](../solution.md). It works on actual labelled simple graphs on `Fin n`, encoded by their Boolean adjacency matrices. The induced-cycle predicate uses an injective labelled six-cycle with exact adjacency and non-adjacency; chromatic number is the minimum finite coloring size and clique number is the attained maximum clique size.

The conclusion comprises the uniform prescribed-independent-set pressure bound, the girth-five count lower exponent `log₂(7)/6`, the exponentially small high-independence tail for uniformly sampled girth-five graphs, and the main typicality theorem. The last statement means that for every fixed error `η>0` and exceptional fraction `δ>0` there is `n₀` such that for all `n≥n₀` at least a `1−δ` fraction of labelled induced-C6-free graphs satisfy `χ≥(1/4−η)n` and `ω≤(7/40+η)n`, and the same graphs satisfy `χ−ω≥(1/80−η)n` after **every** deletion of at most `n/8` vertices. There is no probability union bound over deletions.

## Explicit literature inputs

- `ReedTypicalPartition`: Bruce Reed, [arXiv:2506.03544v1](https://arxiv.org/html/2506.03544v1#S8) (2025), Theorem 2 and §8. Almost every induced-C6-free labelled graph has an independent side and a complementary side without triangles and induced four-cycles in the complement graph. The premise enumerates the two sides by a finite equivalence and permits arbitrary cross adjacency. The code derives absence of ordinary four-cycles from triangle-freeness, and checks that any such split excludes an induced six-cycle.
- `YangRawEncoding`: Robert Morris and David Saxton, [Adv. Math. 298 (2016), 534–580](https://doi.org/10.1016/j.aim.2016.05.001), in the form of Tianchi Yang, [arXiv:2610.39595v1](https://arxiv.org/html/2610.39595v1) (2026), Theorem 2.1; plus Yang Proposition 3.1, §4.1/Lemma 4.2, Proposition 2.3 and §4.2 equations (10)–(11). For arbitrary `ε>0`, uniformly for every prescribed set `A` and all sufficiently large `m`, sparse hosts followed by Yang's containers and matching encoding supply a host `C` still making `A` independent, a diagonal graph `D` with degree bound `r`, and its retained partition into small cells. The external inequality uses only the **raw** half-sum of square roots of the cell sizes plus `ε m√m`. Choosing a maximum container absorbs the host index overhead, and deleting all `A×A` edges before the subcontainer step preserves the independence condition. The diagonal/error budget `(r+1)Σ deg_C+Q≤(ε m)²` follows from sparsity, polylogarithmic `r`, and Proposition 3.1's marked-cycle bound; an unrooted marked four-cycle has eight ordered representations. Yang Lemma 4.3's uniform whole-support bound is **not** an input. The Lean argument proves the exact split-degree/weight identity, the support-sensitive Cauchy–Schwarz bound and all its enumerative consequences.
- `BrownPolarityInput`: William G. Brown, [Canad. Math. Bull. 9 (1966), 281–285](https://doi.org/10.4153/CMB-1966-036-2), §3, and the prime number theorem (e.g. [Hadamard 1896](https://www.numdam.org/item/BSMF_1896__24__199_1/)). For every `δ>0` and all sufficiently large `m`, a C4-free graph exists on exactly `m` vertices with at least `(1/2−δ)m√m` edges. Use odd primes `p=(1−o(1))√m` with `p²+p+1≤m`, and add isolated vertices. The Lean proof verifies the edge-disjointness of all triangles and the injection with exactly seven choices per triangle and two per remaining edge; the girth-five lower count is not an assumption.

## Replay

Use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. With the Mathlib dependency artifacts built, run from the project environment:

```sh
lake env lean -j 1 -M 3100 path/to/TypicalInducedC6.lean
```

The final `#print axioms` is expected to list only `propext`, `Classical.choice`, and `Quot.sound`; the three literature statements are explicit theorem arguments, not new axioms. The finite six-cycle check uses kernel reduction, not `native_decide`.
