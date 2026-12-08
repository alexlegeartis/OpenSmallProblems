# A Connected Bipartite Strongly Common Graph Need Not Be Sidorenko

**Author:** Alexey Kravatskiy.  
**Date:** 8 December 2026.

## Theorem

Let \(H\) be the 35-vertex, 66-edge incidence graph in Table 1 of OpenAI's Sidorenko counterexample [2]. Fix a vertex \(u\) on its 13-vertex side. Form \(G_k\) by attaching \(k\) four-cycles at \(u\), with their other vertices all distinct and outside \(H\). For every integer \(k\ge2^{1704}\), the graph \(G_k\) is connected, bipartite, strongly common, and not Sidorenko.

For a graphon \(W\) (a symmetric measurable \([0,1]\)-valued kernel), let \(t(G,W)\) denote homomorphism density and \(p=t(K_2,W)\). A graph \(G\) with \(e\) edges is strongly common if \(t(G,W)+t(G,1-W)\ge p^e+(1-p)^e\) for every \(W\). Ordinary two-color commonness only asks for \(2^{1-e}\) on the right. The Sidorenko property requires \(t(G,W)\ge p^e\) for each \(W\). The theorem answers negatively the question of Grzesik, Lee, Lidický and Volec [1, p. 908], even under a connectedness restriction. A [companion argument](disconnected.pdf) gives disconnected examples with fewer added cycles.

## Signed estimates

Write \(m=66\), \(M=m+4=70\), and \(F=G_1\). The graph \(H\) is \(K_{2,3}\)-free: each pair of points belongs to two faces, and distinct face triples share at most two points. Since a biconnected graph cannot straddle the articulation at \(u\), \(F\) is also \(K_{2,3}\)-free. Thus their only complete bipartite subgraphs other than stars are four-cycles.

Swap colors so that \(p\ge1/2\), set \(r=1-p\), \(Z=W-p\), \(P=t(P_3,Z)\), \(T=t(C_4,Z)\), and \(g=t(C_4,W)-p^4\). Here \(P_3\) is the two-edge path. Decompose the integral operator in \(L^2\) into constants and mean-zero functions:
\[
T_W=\begin{pmatrix}p&f^*\\ f&A\end{pmatrix},\qquad
T_Z=\begin{pmatrix}0&f^*\\ f&A\end{pmatrix},
\qquad P=\|f\|_2^2,\quad \|A\|_{\rm op}\le1.
\]
The squared Hilbert–Schmidt norms of their squares give
\[
\begin{aligned}
g &=2p^2P+P^2+2\|(pI+A)f\|_2^2+\|A^2+ff^*\|_{\rm HS}^2,\\
T &=P^2+2\|Af\|_2^2+\|A^2+ff^*\|_{\rm HS}^2.
\end{aligned}
\]
In particular \(P\le2g\), \(T\le5g\), and \(g\le10P+T\).

For every nonempty edge subgraph of \(F\), with isolated vertices ignored, the absolute signed density at \(Z\) or at \(-Z\) is at most \(P+T\). A single-edge component gives zero, a star of at least two edges is bounded by \(P\) by integrating the signed degree, and a single even cycle is bounded by \(T\) by the spectral theorem and \(\|T_Z\|_{\rm op}\le1\). For all other connected subgraphs, Lovász [3, Lemmas 3.19, 3.21, 3.22] gives the stronger bound \(T^{1/8}(P+T)\): the lemmas cover minimum degree two outside cycles and complete bipartite graphs, at least two leaves outside stars, and exactly one leaf, respectively. Disconnected subgraphs factor. If there are at least two nonempty components and \(T\le1/16\), their product also satisfies this stronger bound: \(P\le\|T_Z\|_{\rm op}^2\le T^{1/2}\), so \(P+T\le2T^{1/2}\le T^{1/8}\).

## Strong commonness

For either color \(U\), write \(q=t(K_2,U)\), \(h_U(x)=t(H,U;u=x)\), and \(c_U(x)=t(C_4,U;\mathrm{root}=x)\). A semicolon fixes the specified vertex instead of integrating its variable. Then
\[
t(G_k,U)=\int h_U(x)c_U(x)^k\,dx.
\]
Let \(D_U=\int h_U(c_U-q^4)=t(F,U)-q^4t(H,U)\). Expand in the signed kernel \(U-q=\pm Z\); in \(D_U\) all terms without a new edge cancel. The signed estimates give
\[
t(H,U)\ge q^m-Cg,\qquad |D_U|\le A_0g,\qquad
C=7\cdot2^m,\quad A_0=7\cdot2^M. \tag{1}
\]

**Small \(g\).** Set \(\gamma=2^{-24M-11}\) and \(\eta=2^{-2M-5}\). If \(g\le\gamma\) and \(q\ge1/4\), then \(D_U\ge\eta g\). To prove this, group the stars centered at the attachment vertex \(u\). If \(d=\deg_H(u)\) and \(x\) is the signed degree at \(u\) divided by \(q\), then \(x\ge-1\) and their contribution, after factoring \(q^M\) and removing the integrated linear term, is
\[
x\big((1+x)^d(2+x)-2\big)
=x^2+x(2+x)((1+x)^d-1)\ge x^2.
\]
The stars centered at each new vertex contribute \(q^{M-2}P\), and the only single cycle using a new edge is the added four-cycle, contributing \(q^{M-4}T\). The remaining signed terms cost at most \(2^MT^{1/8}(P+T)\). Thus
\[
D_U\ge(4^{-M}-2^MT^{1/8})(P+T)\ge\eta g,
\]
using \(T\le5g\), \(g\le10(P+T)\), and the chosen \(\gamma\).

The tangent inequality for \(x\mapsto x^k\) on nonnegative inputs gives
\[
t(G_k,U)\ge q^{4k}t(H,U)+kq^{4k-4}D_U. \tag{2}
\]
For red, \(p\ge1/2\), so (1)–(2) give \(p^{m+4k}-Cg p^{4k}+k\eta g p^{4k-4}\). If the blue density \(r\ge1/4\), blue gives at least \(r^{m+4k}-Cg r^{4k}\), and \(k\ge2C/\eta\) suffices. Otherwise the extra possible blue loss is \(kA_0g r^{4k-4}\), at most \(kA_0g p^{4k-4}2^{-4k+4}\). Both losses are absorbed when \(k\ge4C/\eta\) and \(A_0 2^{-4k+4}\le\eta/2\).

**Large \(g\).** Put \(c=c_W\) and \(h=h_W\). Let \(a=13,b=22\), and \(d(x)=\int W(x,y)\,dy\). For \(d(x)>0\) define \(B(x,z)=\int W(x,y)W(z,y)\,dy\). Dominate \(H\) by the rooted \(K_{a,b}\); applying Jensen with the product probability law \(W(x,y)\,dy/d(x)\) at the \(b\) opposite-side vertices gives
\[
h(x)\ge d(x)^{b(2-a)}\left(\int B(x,z)^b\,dz\right)^{a-1}
\ge c(x)^{b(a-1)/2}=c(x)^{132}.
\]
For the second inequality use \(d(x)\le1\), \(b\ge2\), and \(c(x)=\int B(x,z)^2\,dz\). The bound also holds at \(d(x)=0\).

Since \(0\le c\le1\) and \(\int c=p^4+g\), the set \(c\ge p^4+g/2\) has measure at least \(g/2\). If \(g>\gamma\), the red contribution divided by \(p^{m+4k}\) is therefore at least
\[
(\gamma/2)\,2^{-462}(1+\gamma/2)^k.
\]
The exponent \(462\) is \(4\cdot132-66\). Here \(\gamma/2=2^{-1692}\), and Bernoulli yields \((1+\gamma/2)^{2^{1692}}\ge2\). Thus \(k\ge2^{1704}\) gives at least 4096 such blocks, exceeding the 2155 needed for this lower bound to be at least two. This pays for both baselines since \(r\le p\). The same \(k\) satisfies the small-\(g\) requirements, proving strong commonness.

## Rooted four-cycles in the Sidorenko counterexample

Keep the dimension, type laws, thinning and dilution from [2, Section 3] fixed as the odd prime \(q\) tends to infinity. This use of \(q\) is independent of the density parameter above. Equations (3.24)–(3.28) give a symmetric nonnegative kernel \(V_q\) of mean one, bounded separately for each \(q\), and \(t(H,V_q)\to c_*<1\).

We need the additional statement that the rooted four-cycle densities of \(V_q\) tend to one uniformly in the root. For the asymmetric kernel \(W_q\) of [2, Eq. (3.6)], use the four-cycle consisting of a point pair and its two faces. At each rank layer, the only possible four-incidence factor in the expansion of [2, Lemma 3.1 and Eq. (3.4)] is this quartet. Expand in the subsets \(\alpha\) of coordinates where the quartet term is selected. Given any fixed type assignment, the four incidence activations are sampled independently, and for every nonempty \(\alpha\), the expectation of its sign monomial at each incidence is zero by Eq. (3.7). Only the empty term survives. The same argument applies to \(W_q^\top\). It is valid even with repeated types.

Fixing the root's matrix vector changes no conditional integral: in each coordinate translate all matrices by the negative of that vector. The other matrix variables are independent uniform and the factors depend only on differences. The convergence is therefore uniform in the root's matrix values and its finitely many types. For \(V_q((x,y),(x',y'))=W_q(x,y')W_q(x',y)\), the two oriented four-cycle factors still integrate independently when the root is fixed. This proves \(\sup_x|c_{V_q}(x)-1|\to0\).

For each fixed finite \(k\), it follows that \(t(G_k,V_q)\to c_*<1\): the error from multiplying the nonnegative rooted \(H\) integrand by \(c_{V_q}^k\) is at most \(t(H,V_q)\sup_x|c_{V_q}(x)^k-1|\). For sufficiently large \(q\), rescale \(V_q\) by its finite maximum to obtain a graphon in \([0,1]\). Homogeneity preserves the strict Sidorenko deficit, completing the proof.

This separates two-color strong commonness from Sidorenko; it does not assert commonness of \(H\) itself. Lee and Noel [4, p. 3] discuss the earlier state of the question.

## References

1. A. Grzesik, J. Lee, B. Lidický, and J. Volec, [*On tripartite common graphs*](https://doi.org/10.1017/S0963548322000074), Combin. Probab. Comput. **31** (2022), 907–923, p. 908.
2. OpenAI, [*A counterexample to Sidorenko's conjecture*](https://github.com/openai/math/blob/main/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026/paper.pdf), 23 September 2026.
3. L. Lovász, [*Subgraph densities in signed graphons and the local Simonovits–Sidorenko conjecture*](https://doi.org/10.37236/614), Electron. J. Combin. **18** (2011), #P127.
4. J. Lee and J. A. Noel, [*Disconnected common graphs via supersaturation*](https://doi.org/10.37236/12664), Electron. J. Combin. **33** (2026), #P2.1.

## AI Usage

OpenAI's Dot found the question, developed and checked the proof, and drafted this note. Alexey Kravatskiy directs and curates OpenSmallProblems.

