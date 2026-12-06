# The non-induced oriented Erdős–Hajnal dichotomy

Alexey Kravatskiy  
6 December 2026

For a finite oriented graph \(D\), let \(\vec\alpha(D)\) be the largest order of an acyclic induced subdigraph, \(\vec\chi(D)\) the minimum number of acyclic sets partitioning its vertices, and \(\alpha(D)\) its ordinary independence number. An oriented graph has no loops or digons. Here \(H\)-free means that \(D\) does not contain \(H\) as a subdigraph; the copy need not be induced.

Harutyunyan and McDiarmid's conjecture is recorded in [1, Conjecture 3] with this convention and allows any oriented forbidden graph. Hajebi [2, Theorem 2.10] already disproved the cyclic-triangle instance. His Corollary 2.11 classifies the *induced* version, where the positive patterns are the transitive tournaments. We give a direct consequence of his amplification theorem that classifies the non-induced version.

## Theorem 1. The non-induced classification

For a finite oriented graph \(H\), the following are equivalent:

1. \(H\) is acyclic.
2. Some \(\varepsilon>0\) satisfies \(\vec\alpha(D)\ge |V(D)|^\varepsilon\) and \(\vec\chi(D)\le |V(D)|^{1-\varepsilon}\) for every nonempty \(H\)-free oriented graph \(D\).
3. On the same class, \(\vec\chi(D)\) is at most a polynomial in \(\alpha(D)\), with the polynomial allowed to depend on \(H\).

For a nonempty finite family of forbidden oriented graphs, the same positive conclusions hold if and only if at least one of the forbidden graphs is acyclic.

### Acyclic forbidden graphs

An acyclic \(H\) of order \(k\) embeds into the transitive \(k\)-vertex tournament by a topological ordering. A tournament on at least \(2^{k-1}\) vertices contains that transitive tournament: choose a vertex, keep the larger of its in- and out-neighborhoods, and induct. Consequently, the underlying graph of an \(H\)-free orientation has bounded clique number. The classical off-diagonal Ramsey bound
\[
R(K,t)\le \binom{K+t-2}{K-1}
\]
now gives constants \(a>0\) and \(0<\delta\le 1/2\), depending only on \(H\), such that every such orientation of order \(N\) has an independent set of size at least \(aN^\delta\).

This lower bound holds also in every induced remainder. Remove independent sets greedily. While the remaining order lies in \([2^j,2^{j+1})\), each step removes at least \(a2^{\delta j}\) vertices. There are \(O_H(2^{(1-\delta)j})\) steps at each such scale. Summing gives \(\vec\chi(D)=O_H(N^{1-\delta})\). Reducing the exponent absorbs the constants and all finitely many small orders: every two vertices of an oriented graph are acyclic, and for \(N\ge2\), \(\vec\chi(D)\le\lceil N/2\rceil<N\). The order-one inequalities hold as equalities. The Ramsey bound also gives \(N<R(K,\alpha(D)+1)\), so \(\vec\chi(D)\le N\) is polynomial in \(\alpha(D)\). The conclusion is vacuous if the forbidden graph has order at most one.

### Cyclic forbidden graphs

We prove the stronger construction below. The **directed girth** of a digraph is the length of its shortest directed cycle; a digon counts as a cycle of length two.

## Proposition 2. Prescribed directed girth

For every fixed pair of integers \(r\ge3\) and \(c\ge1\), and for every sufficiently large integer \(m\), there is an oriented graph \(D\) on \(m^c\) vertices of directed girth exactly \(r\) with \(\vec\alpha(D)<m\).

Apply Hajebi [2, Theorem 1.1] with \(h=r-1\), arity \(r\), and exponent \(c\), obtaining an \(h\)-lexicographic \(r\)-digraph \(A\) on \(m^c\) vertices with \(\alpha(A)<m\). Its arcs have \(r\) ordered, distinct endpoints. We use the following content of \(h\)-lexicographicity: for any chosen collection of at most \(h\) arcs, there is an injective labeling of their vertices by words over \(\mathbb Z/r\mathbb Z\) such that, for each chosen arc, the labels at the first coordinate where its endpoint words do not all agree are \(0,1,\ldots,r-1\) in the arc's prescribed order.

On the same vertex set, project each \(r\)-arc \((x_0,\ldots,x_{r-1})\) to all arcs
\[
x_i\longrightarrow x_{i+1\pmod r}\qquad (0\le i<r).
\]
Take their union \(D\), ignoring repeated arcs. Every \(m\)-element vertex set contains an \(r\)-arc of \(A\), so it contains a directed \(r\)-cycle of \(D\). In particular, \(\vec\alpha(D)<m\).

Suppose \(D\) has a directed cycle of length \(2\le \ell<r\). Take one witnessing \(r\)-arc for each of its \(\ell\) arcs and use the word labeling above. For every arc of the cycle, at the first coordinate where its two endpoint words differ the label advances by \(1\) modulo \(r\), by construction of the projection. Let \(j\) be the first coordinate where not all words of the cycle vertices agree. At \(j\) every step of the cycle either keeps the same label or advances by \(1\) modulo \(r\). The number of advances is positive and divisible by \(r\), since the cycle returns to its starting label. It is at most \(\ell<r\), a contradiction. There are no loops, and the argument excludes digons, so \(D\) is oriented and has directed girth exactly \(r\).

If \(H\) contains a directed cycle, take \(r\) larger than the length of one such cycle. Then \(D\) contains no copy of \(H\), even as an ordinary subdigraph. As \(c\) is arbitrary, \(\vec\alpha(D)<|V(D)|^{1/c}\) and \(\vec\chi(D)\ge |V(D)|/\vec\alpha(D)>|V(D)|^{1-1/c}\) preclude the proposed uniform exponents. Moreover, \(\alpha(D)\le\vec\alpha(D)<m\) while \(\vec\chi(D)>m^{c-1}\), so there is no polynomial bound in \(\alpha(D)\). For a finite family consisting of cyclic patterns, choose \(r\) larger than one selected cycle length from each pattern. If the family instead contains an acyclic pattern, use the positive direction for that one pattern.

The case \(r=4\) of Proposition 2 is the projection in [2, Theorem 2.10]. Its extension to arbitrary \(r\), followed by the Ramsey argument for a DAG, gives the non-induced classification. It does not settle the classical two-color Erdős–Hajnal conjecture or give a bound on the undirected girth.



## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. P. Aboulker, F. Havet, F. Pirot, and J. Schabanel, *Minimum acyclic number and maximum dichromatic number of oriented triangle-free graphs of a given order*, Electron. J. Combin. 32 (2025), no. 4, P4.27. [Conjecture 3, p. 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p27/pdf#page=4) · [doi:10.37236/12862](https://doi.org/10.37236/12862).
2. S. Hajebi, *Lexicographic amplification for directed hypergraphs*, [arXiv:2612.06264v1](https://arxiv.org/abs/2612.06264v1), 3 December 2026. [Theorem 1.1 and §2.3](https://arxiv.org/html/2612.06264v1).
3. A. Harutyunyan, C. McDiarmid, and G. Puig i Surroca, *Acyclic sets and colorings in digraphs under restrictions on degrees and cycle lengths*, J. Graph Theory (2026). [Conjecture 3.1](https://arxiv.org/html/2603.02947v1#S3) · [doi:10.1002/jgt.70130](https://doi.org/10.1002/jgt.70130).
