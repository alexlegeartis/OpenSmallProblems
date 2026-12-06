# What Lean checks

This is the formal replay for [the non-induced oriented Erdős–Hajnal dichotomy](../README.md). A forbidden copy here is an **ordinary subdigraph**: all arcs of the forbidden graph must be present, but extra arcs are allowed.

## Acyclic forbidden graph: no external theorem input

**Input.** A finite acyclic digraph $H$ on $k$ vertices, and an oriented graph $D$ on $n$ vertices containing no ordinary copy of $H$.

**Output.** Lean constructs witness sizes $a,q$: $D$ has an acyclic set of size $a$ and an acyclic coloring on $q$ colors, with
$$
 n \le a^p, \qquad q^p \le n^{p-1}, \qquad
 p=8\bigl(2^{k-1}(2^{k-1}+2)+1\bigr).
$$
The exponent is a natural number in the source (so $k-1$ is truncated at zero). The topological enumeration, transitive-tournament bound and finite Ramsey alternative are proved in the file rather than assumed. See [`acyclic_forbidden_common_unit_power`](HajebiAcyclic.lean#L1538).

## Cyclic forbidden graphs: conditional on Hajebi’s amplification

**External theorem.** [Hajebi (2026), Theorem 1.1](https://arxiv.org/html/2612.06264v1#S1.SS1) supplies directed $r$-uniform hypergraphs with the properties below (take local parameter $h=r-1$). Lean takes those properties as an explicit argument; it does not prove their existence.

**Exact input in Lean.** For each pair of integers $r\ge3, c\ge1$, there are arbitrarily large $m$ for which a directed $r$-uniform hypergraph on $m^c$ vertices satisfies all three conditions:

1. Each arc is an ordered $r$-tuple of distinct vertices.
2. Any collection of fewer than $r$ arcs admits a common lexicographic labeling: at each arc’s first differing coordinate, its ordered vertices have labels $0,\ldots,r-1$.
3. Every $m$-vertex subset contains an arc.

This is [`CofinalAmplificationInput`](HajebiFamily.lean#L732). Hajebi’s theorem gives such hypergraphs for **all sufficiently large** $m$; Lean checks that the corresponding stronger input implies the arbitrarily-large-orders version. The reduction needs neither the quantitative threshold nor a cycle witness supplied separately for each forbidden graph.

**Output, step 1.** Given one such hypergraph at fixed $r,c,m$, Lean constructs an oriented graph on $m^c$ vertices of directed girth exactly $r$. Every acyclic vertex set has size less than $m$. This is the [finite projection](HajebiCore.lean#L254).

**Output, step 2.** Given the cofinal input and any fixed finite family of non-acyclic oriented graphs, Lean constructs arbitrarily large oriented $D$ avoiding ordinary copies of every member. For each integer $c\ge1$ it certifies $a^c<n$ for every acyclic set of size $a$ and $n^{c-1}<q^c$ for every acyclic coloring on $q$ colors, where $n=|D|$. A [separate theorem](HajebiFamily.lean#L844) rules out each bound $B\max(1,a)^d$ in terms of the size $a$ of an independent set, for any natural $B,d$. See the [finite-family result](HajebiFamily.lean#L828) and the [single-forbidden-graph version](HajebiCyclic.lean). The extension from these integer-power inequalities to arbitrary real exponents is given in the prose proof.

## Replay

Run from this directory with Lean 4.33.0-pre. The files are standalone; no Lake or Mathlib imports are needed.

```sh
lean HajebiAcyclic.lean
lean HajebiCore.lean
lean HajebiCyclic.lean
lean HajebiFamily.lean
```

Each file prints the axiom dependencies of its exported results. The checked reductions use no `sorry` or custom axioms; their external theorem input is an argument in the statements. [`HajebiLexPower.lean`](HajebiLexPower.lean) is a separate checked lemma about lexicographic powers, not a dependency of this replay and not a proof of Theorem 1.1.
