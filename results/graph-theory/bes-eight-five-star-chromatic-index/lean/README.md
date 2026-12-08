# Lean verification

## Result and scope

[StarBESMain.lean](StarBESMain.lean) checks the finite edge bounds, including the factor of two for general graphs and factor of one for bipartite graphs. It proves uniform sparsity under linear-size star palettes conditional on `BES85`, the [Brown–Erdős–Sós (8,5) conjecture](https://arxiv.org/html/2611.05261v2#S1): the extremal number of edges in a 3-uniform hypergraph without five edges on at most eight vertices is `o(N²)`. [StarBESIndices.lean](StarBESIndices.lean) proves divergence of both star chromatic index ratios. Its `f(n,5,9)` corollary additionally takes the named `PublishedFiveNineTransfer` input, the [Gyárfás–Sárközy comparison (2023, §2.3)](https://users.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=4).

Lean checks the hypergraph encoding, the reduction of any forbidden configuration to a small palette, the finite certificate (with a proved checker), the cut bound and the asymptotic deductions. The conjecture and the published transfer are explicit theorem arguments.

## Replay

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` with its cache prepared.

```sh
bash verify.sh /path/to/mathlib
```

The audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
