# A Bipartite Strongly Common Graph Need Not Be Sidorenko

**Author:** Alexey Kravatskiy.  
**Date:** 8 December 2026.

## Theorems

For a graphon \(W\colon[0,1]^2\to[0,1]\), let \(p=t(K_2,W)\), where \(t\) denotes homomorphism density. A graph \(G\) with \(e\) edges is **strongly common** if
\[
t(G,W)+t(G,1-W)\ge p^e+(1-p)^e
\]
for every \(W\). This implies ordinary two-color commonness, for which the right-hand side is \(2^{1-e}\). The Sidorenko property requires \(t(G,W)\ge p^e\) for every \(W\).

**Theorem 1.** For every fixed bipartite graph \(F\), the disjoint union \(F\sqcup kC_4\) is strongly common for all sufficiently large integers \(k\).

**Theorem 2.** Let \(H\) be the bipartite graph with 35 vertices and 66 edges in Table 1 of [OpenAI's Sidorenko counterexample](https://github.com/openai/math/blob/main/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026/paper.pdf) [2]. Then \(H\sqcup kC_4\) is strongly common but not Sidorenko for every \(k\ge 2^{144}\).

Theorem 2 answers negatively the question of Grzesik, Lee, Lidický and Volec [1, p. 908]. Their question does not require connectedness. The counterexamples here are disconnected.

## Four-cycle padding gives strong commonness

Remove isolated vertices from \(F\), and let \(m\ge1\) be its number of edges and \(a,b\) its bipartition sizes. The case \(m=0\) follows from the Sidorenko inequality for \(C_4\). Swap colors so that \(p\ge1/2\), and write \(r=1-p\), \(Z=W-p\), and \(g=t(C_4,W)-p^4\).

Decompose \(L^2([0,1])\) into constants and mean-zero functions. The self-adjoint integral operator of \(W\) has the form
\[
T_W=\begin{pmatrix}p&f^*\\ f&A\end{pmatrix},
\qquad
T_Z=\begin{pmatrix}0&f^*\\ f&A\end{pmatrix}.
\]
Here \(A\) is the compression to mean-zero functions, \(\|A\|_{\rm op}\le1\), and \(P=\|f\|_2^2=t(P_3,Z)\) where \(P_3\) has two edges. The fourth trace of either operator is the squared Hilbert–Schmidt norm of its square. Consequently
\[
\begin{aligned}
g &= 2p^2P+P^2+2\|(pI+A)f\|_2^2+\|A^2+ff^*\|_{\rm HS}^2,\\
t(C_4,Z)&=P^2+2\|Af\|_2^2+\|A^2+ff^*\|_{\rm HS}^2.
\end{aligned}
\]
It follows that \(P\le2g\) and \(t(C_4,Z)\le g+2P\le5g\).

In the signed expansion of \(t(F,r-Z)\), a subgraph with a single-edge component contributes zero, since \(\int Z=0\). Each other nonempty subgraph has absolute signed density at most \(P+t(C_4,Z)\). To see this we can work componentwise, using \(|Z|\le1\). For a star with at least two edges, bound the higher power of the signed degree by its square. For an even cycle use the eigenvalue bound \(\|T_Z\|_{\rm op}\le1\). For \(K_{c,d}\) with \(c,d\ge2\), integrate one side, use \(|x|^d\le x^2\) for \(|x|\le1\), then integrate the other side and use \(|x|^c\le x^2\). This gives \(|t(K_{c,d},Z)|\le t(C_4,Z)\). For the remaining connected graphs, Lovász [3, Lemmas 3.19, 3.21, 3.22] gives the bound: minimum degree at least two, at least two leaves, or exactly one leaf, respectively. In the cases with a shortest cycle of length \(2j\), use \(t(C_{2j},Z)\le t(C_4,Z)\). Thus the blue deficit satisfies
\[
t(F,1-W)\ge r^m-7\cdot 2^m g. \tag{1}
\]

The same signed expansion around \(p\) gives \(t(F,W)\ge p^m-7\cdot 2^m g\). Write \(C=7\cdot 2^m\) and set \(g_0=2^{-2m-4}\). If \(g\le g_0\), then \(Cg\le(7/16)2^{-m}\le p^m/2\), so \(t(F,W)\ge p^m/2\). Expanding the red contribution to the padded graph gives
\[
\begin{aligned}
t(F,W)(p^4+g)^k
&\ge t(F,W)p^{4k}+k g\, t(F,W)p^{4k-4}\\
&\ge p^{m+4k} + (k\,2^{-m-1}-C)g\,p^{4k}.
\end{aligned}
\]
Since \(t(C_4,1-W)\ge r^4\), the blue deficit below \(r^{m+4k}\) is at most \(Cg\,r^{4k}\) by (1). This remains true when the lower bound in (1) is negative. Since \(r\le p\), the two contributions give strong commonness for \(k\ge28\cdot2^{2m}\).

If \(g\ge g_0\), use \(t(F,W)\ge t(K_{a,b},W)\ge p^{ab}\), by pointwise domination and two applications of Jensen's inequality. The red contribution alone is at least
\[
p^{m+4k}\,2^{m-ab}(1+g_0)^k.
\]
Choose \(k\) large enough that the factor multiplying \(p^{m+4k}\) is at least \(2\). This pays for both baselines since \(r\le p\). This proves Theorem 1. In Theorem 2, \(m=66\), \(a=13\), \(b=22\), and \(g_0=2^{-136}\). By Bernoulli's inequality \((1+g_0)^{1/g_0}\ge2\); hence \(k=2^{144}\) gives 256 such blocks, more than the 221 needed. It also exceeds \(28\cdot2^{132}\). Every larger \(k\) works.

## The Sidorenko violation survives padding

Fix the dimension, activation laws, thinning and sufficiently small dilution parameter from [2, Section 3], and let the odd prime \(q\) in the rank-layer construction tend to infinity. Use \(W_q\) for the resulting asymmetric kernel, with mean one. Equations (3.24)–(3.26) of [2] give
\[
t_{I,J}(H,W_q)\,t_{I,J}(H,W_q^\top)\longrightarrow c<1,
\]
where \(t_{I,J}\) integrates the two specified sides of \(H\) against the corresponding spaces. We use a further property of the same construction:
\[
t_{I,J}(C_4,W_q)\longrightarrow1,\qquad
t_{I,J}(C_4,W_q^\top)\longrightarrow1. \tag{2}
\]
Here \(C_4\) is the four incidences of a pair of points with its two faces, among the graph in Table 1. In the rank-layer limit [2, Lemma 3.1 and Eq. (3.4)], the only possible quartet supported on these four incidences is the quartet itself. Expanding across the finitely many coordinates thus gives one term for each set \(\alpha\) of coordinates that select the quartet. Conditional on the vertex types, the activation samples at the four incidences are independent. For \(\alpha\ne\varnothing\), each incidence factor has mean zero by [2, Eq. (3.7)], which is preserved by thinning and dilution. The empty set contributes one. The rank-layer statement also applies to reversed differences, so the argument gives the transpose limit as well.

The crossed product from [2, Eq. (3.28)],
\[
 V_q((x,y),(x',y'))=W_q(x,y')W_q(x',y),
\]
is symmetric and has mean one. For every bipartite graph its density in \(V_q\) factors as the two oriented densities in \(W_q\), because the coordinates used by the two orientations are independent. Thus (2) gives \(t(C_4,V_q)\to1\), while \(t(H,V_q)\to c<1\). For each fixed finite \(k\), multiplicativity over components now gives
\[
t(H\sqcup kC_4,V_q)=t(H,V_q)t(C_4,V_q)^k\longrightarrow c<1.
\]
For sufficiently large \(q\), divide by the finite maximum of \(V_q\) to obtain a graphon in \([0,1]\). Homogeneity preserves the strict Sidorenko deficit relative to its edge density. This completes Theorem 2.

Lee and Noel [4, p. 3] note that all previously known bipartite common graphs were Sidorenko. The present separation concerns two colors, even in the strong sense. It does not assert commonness for the 35-vertex graph itself or decide whether every bipartite graph is common.

## References

1. A. Grzesik, J. Lee, B. Lidický, and J. Volec, [*On tripartite common graphs*](https://doi.org/10.1017/S0963548322000074), Combin. Probab. Comput. **31** (2022), 907–923, p. 908.
2. OpenAI, [*A counterexample to Sidorenko's conjecture*](https://github.com/openai/math/blob/main/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026/paper.pdf), 23 September 2026.
3. L. Lovász, [*Subgraph densities in signed graphons and the local Simonovits–Sidorenko conjecture*](https://doi.org/10.37236/614), Electron. J. Combin. **18** (2011), #P127.
4. J. Lee and J. A. Noel, [*Disconnected common graphs via supersaturation*](https://doi.org/10.37236/12664), Electron. J. Combin. **33** (2026), #P2.1.

## AI Usage

OpenAI's Dot identified the question, developed and cross-checked both parts of the proof, and drafted this note. Alexey Kravatskiy directs OpenSmallProblems and curates its results.

