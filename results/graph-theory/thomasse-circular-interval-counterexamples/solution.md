# Counterexamples to Thomassé’s Circular-Interval Conjecture

**Author:** Alexey Kravatskiy.  
**Date:** 8 December 2026.

**Theorem.** For every integer r≥3 there is an r-diregular oriented graph on n=3r+2 vertices which is maximal with no directed cycle of length at most three, has no nontrivial proper homogeneous set, and is not a circular interval digraph. In particular its minimum outdegree exceeds 4n/15, and no fixed constant c<1/3 can replace 4/15 so as to make the structural conclusion true.

**Proof.** On the cyclic group Z/nZ take the arcs x→x+s for
\[
S=\{1,2,\ldots,r-1\}\cup\{r+1\}.
\]
This is an r-diregular digraph with no loops. It has no digons since a sum of two steps is at most 2r+2<n. For a directed triangle the positive three-step sum would have to equal n (as 3r+3<2n). If at least one step is at most r−1 the sum is at most 3r+1; if all three are r+1 it is 3r+3. Thus no triangle occurs.

The nonzero differences whose two endpoints are nonadjacent are the complement of S∪(−S), namely
\[
\{r\}\cup\{r+2,r+3,\ldots,2r\}\cup\{2r+2\}.
\]
Every one belongs to the sumset
\[
S+S=\{2,3,\ldots,2r\}\cup\{2r+2\}.
\]
Indeed the two interval contributions are [2,2r−2] and [r+2,2r], which meet or are adjacent for r≥3, and the remaining contribution is 2r+2. The gap set is symmetric under negation, so between any two nonadjacent vertices there is a directed two-step path in either direction. Adding either missing arc therefore creates a directed triangle; adding a reverse arc on an existing adjacency creates a digon. This proves maximality on the vertex set.

A homogeneous set (module) M is a set such that, for each outside vertex z, the relation of z to every vertex of M is the same (outgoing, incoming, or nonadjacent). Suppose there is a proper module of size greater than one and choose such M of maximum size m. Each translate of M is a module, and the union of two intersecting modules is a module: an outside vertex sees each module uniformly, and the shared vertex equates the two relations.

If m≤n/2, then distinct translates are disjoint. Otherwise two would intersect and give a larger proper union. Translate M so 0∈M. Every x∈M then satisfies x+M=M, since both sets share x. Hence M is a subgroup, say M=d(Z/nZ), where 2≤d≤n/2. The coset 1+M is a module not containing 0. Since 0→1, all of 1+M would have to be out-neighbors of 0. But n−d+1 lies in that coset and is larger than r+1, contradicting the definition of S.

If m>n/2, distinct translates must intersect and must unite to the entire group by maximality. Consequently their distinct nonempty complements partition the group into at least three blocks (each has size n−m<n/2). For a vertex z of any block B, the complement of B is a module, so z has one constant relation to all other blocks. If an interblock arc z→w existed, any vertex u in a third block would receive from z and send to w, contradicting the uniformity of u's relation to all vertices outside its own block. Hence no interblock arc can exist. This contradicts strong connectivity, since step 1 alone supplies a spanning directed cycle. Both cases exclude proper nontrivial modules.

Finally, in any circular interval digraph (CSS §5), each out-neighborhood induces a tournament: for out-neighbors v,w of u, if u,v,w occur clockwise in that order, the defining condition applied to u→w forces v→w. In the constructed graph 1 and r+1 are both out-neighbors of 0 but nonadjacent (difference r is missing). So there is no circular interval representation in any order. Also n=3r+2 is not of the printed form 3k+1. The inequality r/(3r+2)>4/15 is exactly 3r>8, and this density tends to 1/3 from below. ∎

## References

1. B. D. Sullivan, [*A summary of problems and results related to the Caccetta–Häggkvist conjecture*](https://arxiv.org/pdf/math/0605646v1#page=12), arXiv:math/0605646 (2006), Conjecture 6.36.
2. M. Chudnovsky, P. Seymour and B. Sullivan, [*Cycles in dense digraphs*](https://doi.org/10.1007/s00493-008-2331-z), Combinatorica **28** (2008), 1–18, §5.

## AI Usage

OpenAI’s Dot located the problem, found and generalized the counterexample, checked the proof, and drafted the note. Alexey Kravatskiy directs OpenSmallProblems and curates its results.

