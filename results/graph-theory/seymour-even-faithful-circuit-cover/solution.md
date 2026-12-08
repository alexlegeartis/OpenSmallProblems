# Two reductions for Seymour's even faithful circuit-cover conjecture

Alexey Kravatskiy · 7 December 2026

## Abstract

We reduce Seymour's even faithful circuit-cover conjecture to subcubic graphs in which every cubic vertex has incident half-weights $(a,b,a+b)$ or $(1,1,1)$. When the half-weight sums at all vertices are even, the first type suffices. We prove that this entire parity subcase is equivalent to an eventual perfect-matching double-cover property: in every $r$-graph, adding sufficiently many parallel copies of any specified perfect matching yields such a cover. In particular, the generalized Berge–Fulkerson conjecture implies the parity subcase. The general mixed case remains open.

## 1. The weighted conjecture

Graphs here are finite, and parallel edges have distinct labels. A *circuit* is a connected $2$-regular subgraph; this includes a loop and a digon on two distinct parallel edges. Write $\delta_G(S)$ for the cut of a vertex set $S$, and $x(A)=\sum_{e\in A}x(e)$ for an edge set $A$. Call $x:E(G)\to\mathbb Z_{\ge 0}$ *cut-balanced* if

$$2x(e)\le x(\delta_G(S))\qquad(e\in\delta_G(S)).\tag{1}$$

Seymour's even faithful circuit-cover conjecture [1, 2] asks whether, for every cut-balanced $x$, there is a multiset of circuits in which each edge $e$ occurs exactly $2x(e)$ times. Thus $x$ denotes the *half-weight*. The ordinary circuit double-cover theorem covers the uniform case $x\equiv 1$ [3]. We use Seymour's circuit-cone theorem: (1) and nonnegativity characterize the nonnegative rational combinations of circuit incidence vectors [1, 4]. In the *even-half-degree subcase* one also assumes that the incident half-weights sum to an even integer at every vertex, counting a loop twice.

**Theorem 1.** The even faithful circuit-cover conjecture is equivalent to its restriction to loopless subcubic multigraphs with positive half-weights such that each cubic vertex has, up to permutation, incident half-weights $(a,b,a+b)$ or $(1,1,1)$. In the even-half-degree subcase one can restrict to the first type alone.

**Proof.** Delete edges of weight zero and cover loops separately. The operations below replace a vertex by a gadget while keeping each old edge as a single edge with its original label and weight. When the gadget vertices are identified again, any circuit upstairs projects to a closed trail with no repeated old edge label. Splitting this trail at repeated vertices gives circuits with the required old-edge multiplicities.

*Reducing the degree.* Split a vertex of degree $d\ge4$ into $v_1,v_2$, assigning two incident edges to $v_1$ and the other $d-2$ to $v_2$. In the split graph let $s$ be the minimum half-weight of a cut separating $v_1$ from $v_2$. Add the edge $v_1v_2$ of half-weight $s$, omitting it if $s=0$. A cut that does not separate the new vertices is unchanged. For a separating cut with shore $S$ and old-edge weight $c$, the new connector satisfies (1) since $c\ge s$. Choose a minimizing shore $S_0$, orienting both shores to contain $v_1$. Each old crossing edge $e$ in the cut of $S_0$ has $x(e)\le s$. Any other old crossing edge crosses the cut of $S\triangle S_0$, which does not separate the split vertices and has weight at most $c+s$. In both cases $2x(e)\le c+s$, as required. The sum of the excess degrees over three decreases.

If all original half-degrees are even, the half-degrees of $v_1$ and $v_2$ before insertion have equal parity. Every separating cut has that same parity, by summing the half-degrees on its shore. Adding $s$ to both new half-degrees therefore makes both even.

*Normalizing cubic vertices.* Use a rational circuit combination for $x$. At a cubic vertex with incident half-weights $a,b,c$, the total coefficients of circuits using each pair of ports are

$$t_{ab}=(a+b-c)/2,\qquad t_{ac}=(a+c-b)/2,\qquad t_{bc}=(b+c-a)/2.$$

Replace the vertex by a triangle whose vertices carry the ports. If $a+b+c$ is even, route every original pass through its direct triangle edge. The resulting internal half-weights are the three $t$'s, which are nonnegative integers. At each port the exterior half-weight equals the sum of the internal half-weights. After deleting zero edges, each such port has degree two or is tight, meaning that its largest half-weight is the sum of the other two.

If $a+b+c$ is odd, choose a port of minimum half-weight $c=m$. All three $t$'s are at least $1/2$. Route a total coefficient $1/2$ of the $a,b$ passes by way of the $c$-port, leaving every other pass direct. This is possible by splitting a coefficient of the original combination if necessary. Each lifted circuit is still a circuit, and the new internal half-weights are

$$t_{ab}-\tfrac12,\qquad t_{ac}+\tfrac12,\qquad t_{bc}+\tfrac12.$$

They are nonnegative integers, and the lifted circuits establish cut balance. The $a$- and $b$-ports are tight or have degree two. The $c$-port has three positive integral half-weights: $m$ and two numbers with sum $m+1$. Their minimum is at most $\lfloor(m+1)/2\rfloor<m$ when $m>1$; when $m=1$ the new triplet is $(1,1,1)$. Repeating at the sole remaining non-tight port terminates. In the even-half-degree subcase the odd case is never needed: even splits preserve parity, and the even triangle operation leaves even half-degrees. $\square$

## 2. Perfect matchings in the even-half-degree subcase

For an integer $r\ge1$, an *$r$-graph* is a loopless $r$-regular multigraph in which every odd vertex set has at least $r$ edges in its cut. A *perfect-matching double cover* consists of $2r$ perfect matchings that use each labeled edge exactly twice. The generalized Berge–Fulkerson conjecture asserts that every $r$-graph has such a cover [5, 6]. If $M$ is a perfect matching of $H$, write $H+tM$ for the graph obtained by adding $t$ parallel copies of each edge of $M$. It is an $(r+t)$-graph: each odd shore meets $M$ at least once.

**Theorem 2.** The even-half-degree subcase of Seymour's even faithful circuit-cover conjecture is equivalent to the following statement: for every $r$-graph $H$ and every perfect matching $M$ of $H$, the graph $H+tM$ has a perfect-matching double cover for all sufficiently large integers $t$.

**Proof.** *From matching double covers to circuit covers.* By Theorem 1, assume all cubic vertices are tight. Suppress degree-two paths, whose half-weights are constant by (1); any component that is already a circuit is covered separately. If none remain, the cover is complete. No suppressed path creates a loop at a cubic vertex, since the remaining edge there would then be a bridge of positive weight.

At each tight vertex call the unique largest edge its *leader*. Following leaders reaches an edge that is a leader at both ends, since otherwise the successive half-weights strictly increase. The edges that are leaders at just one end form trees, each rooted at one endpoint of a double-leader edge. Orient each such edge away from the endpoint where it is a leader. There is at most one outward edge per vertex and no directed cycle, so each component is a tree with a unique root endpoint. Sum the tight equalities over the vertices of one tree. Its root edge has half-weight equal to the total half-weight of all exterior follower ports plus twice the weight of any follower edges internal to the tree. Cut balance at the root edge rules out these internal follower edges.

Contract each such tree, preserving the double-leader edges. We obtain a loopless cut-balanced graph $J$ with a perfect matching $M$ of root edges. At every vertex the incident matching half-weight equals the sum of the other incident half-weights. A faithful cover on $J$ must use a matching edge whenever it visits one of its endpoints: the matching edge's multiplicity equals the total follower multiplicity there. Thus each visit lifts to the unique path from the root endpoint to the used follower port. Each original tree edge gets exactly the sum of the multiplicities of its descendant ports, which equals its required multiplicity by the same tight equalities. This lifts covers back to the original all-tight graph.

Now take $R\ge 2\max_{m\in M}x(m)$. Replace each edge $e\notin M$ of $J$ by $x(e)$ parallel copies, and each $m\in M$ by $R-x(m)$ copies. The new graph $K$ is $R$-regular. An odd shore has a positive odd number of crossing edges of $M$. If exactly one $m$ crosses, cut balance in $J$ gives a cut of size at least $R-x(m)+x(m)=R$ in $K$. If at least three cross, their bundles alone contribute at least $3R/2$. Hence $K$ is an $R$-graph.

Choose one distinguished copy from each matching bundle of $K$. By the asserted padding statement, after adding $t$ copies of this matching there is a perfect-matching double cover, for some $t$ and in fact for all sufficiently large $t$. Project each of the $2(R+t)$ perfect matchings to the labels of $J$. For each projected matching $N$, take the circuits of $N\triangle M$. An edge outside $M$ appears exactly $2x(e)$ times. A matching edge $m$ appears exactly $2(R+t)-2(R+t-x(m))=2x(m)$ times. Parallel copies representing one original label never occur together in a matching. This is the required faithful cover.

*From circuit covers to eventual matching double covers.* Let $H$ be an $r$-graph with a fixed perfect matching $M$. The case $r=1$ is immediate. Put $x(m)=r-1$ on $M$ and $x(e)=1$ otherwise. The weighted degree is $2(r-1)$. If a cut contains exactly one matching edge then its shore is odd, so it contains at least $r-1$ other edges. A cut with two or more matching edges automatically balances them. No cut consists of a single light edge: for even $r$ every cut has even cardinality; for odd $r$ a cut of size one has odd shore and contradicts the $r$-graph condition. Thus (1) holds.

A faithful cover with multiplicities $2x$ consists of $M$-alternating circuits, since the matching edge at each vertex accounts for the entire multiplicity of its other edges. For each such circuit $C$, take the perfect matching $M\triangle E(C)$. This gives a list of $s$ matchings, each edge outside $M$ used twice and each matching edge omitted $2(r-1)$ times. Whenever $2(r+t)\ge s$, pad the list to that length with copies of $M$. Each $m\in M$ then occurs $2(t+1)$ times. Assign those occurrences in pairs to the $t+1$ different copies of $m$ in $H+tM$. The result is a perfect-matching double cover. $\square$

**Corollary 3.** The generalized Berge–Fulkerson conjecture implies the even-half-degree subcase of Seymour's even faithful circuit-cover conjecture.

For cubic graphs, Máčajová, Mazzuoccolo, Mkrtchyan and Zerafa use the same symmetric-difference and padding construction. In their setting the circuit multiplicities are two on a matching and one off it, and padding asks for a single perfect-matching partition [7, Theorem 5.4 in the preprint]. Theorem 2 uses double covers and arbitrary $r$-graphs. Its converse with padding does not give a matching double cover at $t=0$.

**Example.** The two vertex types cannot in general be treated by an additive separation. On $K_4$, let $x(vw)=2$ and let all other half-weights be one; call the other vertices $u,z$. The vector is cut-balanced. Suppose it were a sum of cut-balanced nonnegative integer weights of even half-degree and indicators of bridgeless subgraphs. At each of $u,z$, parity forces one indicator to use all three incident edges: a bridgeless subgraph cannot have degree one there. The terms forced at $u,z$ must coincide because $x(uz)=1$. At $v$, the cut inequality for $vw$ is tight in $x$ and therefore in every summand. This indicator would use both $vu$ and $vz$, forcing its value on $vw$ to be two, a contradiction. The instance itself does have a faithful cover: use the triangles $vwu,vwz$ and the two four-circuits containing $vw$ and $uz$.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI's Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. P. D. Seymour, “Sums of circuits.” In J. A. Bondy and U. S. R. Murty (eds.), *Graph Theory and Related Topics*, pp. 341–355, Academic Press, 1979.
2. L. Aurichi, P. Magalhães Júnior, and L. Seixas, [“Limits of cycles and cover conjectures.”](https://doi.org/10.1016/j.disc.2025.114724) *Discrete Mathematics* **349** (2026), 114724.
3. S.-i. Oum, “A proof of the cycle double cover conjecture by OpenAI: An exposition.” [arXiv:2607.16356](https://arxiv.org/abs/2607.16356), 2026.
4. B. Alspach, L. Goddyn, and C.-Q. Zhang, [“Graphs with the circuit cover property.”](https://jacobi.math.wvu.edu/~cqzhang/Publication-files/my-paper/TrAMS-1994-AGZ.pdf) *Transactions of the American Mathematical Society* **344** (1994), 131–154.
5. P. D. Seymour, [“On multi-colourings of cubic graphs, and conjectures of Fulkerson and Tutte.”](https://doi.org/10.1112/plms/s3-38.3.423) *Proceedings of the London Mathematical Society* **38** (1979), 423–460.
6. Y. Ma, E. Steffen, I. H. Wolf, and J. Zhang, “Some conjectures on $r$-graphs and equivalences.” [arXiv:2411.01753v2](https://arxiv.org/abs/2411.01753v2), 2026.
7. E. Máčajová, G. Mazzuoccolo, V. V. Mkrtchyan, and J. P. Zerafa, [“Some snarks are worse than others.”](https://doi.org/10.1016/j.ejc.2023.103832) *European Journal of Combinatorics* **117** (2024), 103832. [arXiv:2004.14049](https://arxiv.org/abs/2004.14049), 2020.
