# Lean replay

This folder contains the checked Lean sources for [the non-induced oriented Erdős–Hajnal dichotomy](../README.md). These are standalone files; no Lake project or Mathlib imports are required.

| File | Contents |
| --- | --- |
| [HajebiCore.lean](HajebiCore.lean) | Finite projection to oriented graphs |
| [HajebiCyclic.lean](HajebiCyclic.lean) | Negative direction for one forbidden oriented graph |
| [HajebiFamily.lean](HajebiFamily.lean) | Negative direction for finite families, including the cofinal hypothesis |
| [HajebiAcyclic.lean](HajebiAcyclic.lean) | Positive bounds for an acyclic forbidden oriented graph |
| [HajebiLexPower.lean](HajebiLexPower.lean) | Separate checked local-embedding ingredient for lexicographic powers |

Run from this folder with Lean 4.33.0-pre:

```sh
lean HajebiCore.lean
lean HajebiCyclic.lean
lean HajebiFamily.lean
lean HajebiAcyclic.lean
lean HajebiLexPower.lean
```

Each file prints the axiom dependencies of its exported results. The negative direction treats [Hajebi’s amplification theorem](https://arxiv.org/abs/2612.06264v1) as an explicit input; the positive bound does not use it. The lexicographic-power module does not prove the amplification theorem.
