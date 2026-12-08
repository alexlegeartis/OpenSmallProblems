# Exact Rényi Radii for Locally Perfect Confusability Graphs

## Question

When do the minimum Holevo capacity and the no-signalling simulation costs reach the fractional-packing upper bound in the Duan–Winter chain? Duan and Winter posed the pentagon case; Mghirbi and Douglas proved it in 2026, together with a constant segment in their Rényi family.

## Answer

**Theorem.** If every open neighborhood of a nonempty finite simple graph $G$ induces a perfect graph, then
$$
\vartheta_\alpha(G)=\alpha^*(G)\quad (1/2\le\alpha\le2),
\qquad
C_{\min}(G)=S_{0,\mathrm{NS}}(G)=\log_2\Sigma(G)=\log_2\alpha^*(G).
$$
In particular this holds for all triangle-free graphs and line graphs. On the odd cycle $C_{2k+1}$ for $k\ge2$ the value of $\vartheta_\alpha$ is $(2k+1)/2$, by summing the fractional-packing edge constraints and taking weight $1/2$ at every vertex.

## Proof

Let $A=\alpha^*(G)$ and choose rational optimal fractional-packing weights $a_i$, so that $\sum_i a_i=A$ and every clique has total weight at most one. A compatible family of output states $\rho_i$ has support projections $P_i$ with $P_iP_j=0$ at distinct nonadjacent vertices. Write $T=\sum_j a_jP_j$.

A clique in the neighborhood of $i$ has weight at most $1-a_i$, since it extends to a clique containing $i$. Clear denominators by a common integer $M$ and replace each neighbor $j$ by $Ma_j$ mutually adjacent twins. By Lovász's replication lemma the resulting graph is perfect. Its clique number is at most $M(1-a_i)$. In a coloring with at most that many colors, the distinct neighbors represented in each color class are pairwise nonadjacent, so the corresponding projections sum to at most the identity. Summing over colors and dividing by $M$ gives $\sum_{j\in N(i)}a_jP_j\preceq(1-a_i)I$. In particular $P_iTP_i\preceq P_i$.

If $Y_i=P_iY_iP_i$, cyclicity of trace and Cauchy–Schwarz give
$$
|\operatorname{Tr}(Y_i^*Y_j)|\le\tfrac12\bigl(\|P_jY_i\|_2^2+\|Y_jP_i\|_2^2\bigr).
$$
The norm here is Hilbert–Schmidt. Sum with coefficients $a_i a_j$ and use the compression bound:
$$
\left\|\sum_i a_iY_i\right\|_2^2\le
\tfrac12\sum_i a_i\bigl(\operatorname{Tr}(Y_i^*TY_i)+\operatorname{Tr}(Y_iTY_i^*)\bigr)
\le\sum_i a_i\|Y_i\|_2^2.
$$
The adjoint for the weighted direct-sum norm (omit zero-weight indices) gives $\sum_i a_i\|P_iXP_i\|_2^2\le\|X\|_2^2$. This is the weighted form of the pentagon estimate in Mghirbi–Douglas, Lemma 5.1.

At a density center $\sigma$, set $X=\sqrt\sigma$, which has norm one. At least one index of positive weight has $\|P_iXP_i\|_2^2\le1/A$. Because $\sqrt{\rho_i}$ is supported by $P_i$ and has norm one, the order-$1/2$ Petz divergence satisfies
$$
D_{1/2}(\rho_i\Vert\sigma)=-2\log_2\operatorname{Tr}(\sqrt{\rho_i}\sqrt\sigma)
\ge-\log_2\|P_i\sqrt\sigma P_i\|_2^2\ge\log_2 A.
$$
The divergence is nondecreasing in its order. This lower bound holds for every compatible family and center, hence for the minimum information radius at each order in $[1/2,2]$.

For the upper bound, let $(w_C)$ be an optimal fractional clique cover of total weight $A$, and $s_i=\sum_{C\ni i}w_C\ge1$. Use the positive-weight cliques as classical output symbols, center probabilities $\sigma(C)=w_C/A$, and output probabilities $\rho_i(C)=w_C\mathbf{1}_{i\in C}/s_i$. Outputs at nonadjacent vertices have disjoint supports. The likelihood ratio is constantly $A/s_i$ on the support of input $i$, so every positive-order divergence to this center is $\log_2(A/s_i)\le\log_2 A$. Equality follows. The radius identities at orders one and two and the Duan–Winter chain then give the three capacity and simulation equalities.

Triangle-free graphs have independent neighborhoods. The neighbors of an edge in a simple line-graph representation lie in the two cliques belonging to its endpoints. The complement of their induced graph is bipartite, and the perfect graph theorem makes the neighborhood perfect. These are equalities for the Duan–Winter quantities, not evaluations of the Shannon capacity.

## References

1. R. Duan and A. Winter, [No-signalling-assisted zero-error capacity of quantum channels and an information theoretic interpretation of the Lovász number](https://arxiv.org/abs/1409.3426), IEEE Trans. Inform. Theory **62** (2016), 891–914, Section V.
2. N. Mghirbi and S. Douglas, [The Lovász number is not alone: a continuum of Rényi points in the entanglement-assisted spectrum of graphs](https://arxiv.org/html/2610.20775v1), arXiv:2610.20775 (2026), Proposition 3.3, Lemma 5.1 and Theorem 5.2.
3. L. Lovász, [Normal hypergraphs and the perfect graph conjecture](https://doi.org/10.1016/0012-365X(72)90006-4), Discrete Math. **2** (1972), 253–267.

## AI Usage

OpenAI’s Dot developed and checked the weighted extension and drafted this note as part of OpenSmallProblems. Alexey Kravatskiy directs and curates the project.
