# The random-half conjecture implies a small independent-set transversal

**Author:** Alexey Kravatskiy.

**Status:** proved one-way implication; the application to transversals is conditional. **Date:** 2026-12-03.

We prove that the random-half conjecture of Alon, Friedgut, Kalai, and Kindler implies the Bollobás–Erdős–Tuza conjecture. The idea is to turn half-sampling into low-probability independent deletion by replacing each vertex with a clique.

## The two conjectures

For a finite simple graph $G$, let $\alpha(G)$ be its independence number and let $h(G)$ be the least size of a set meeting every maximum independent set. Here “maximum” means cardinality $\alpha(G)$, not merely inclusion-maximal.

**Assumption (AFKK, 2022 preprint; 2023 publication).** There is a nondecreasing function $\varepsilon:(0,1/2)\to(0,1/2)$ such that for any $m$-vertex graph $H$ with independence density $\rho=\alpha(H)/m\in(0,1/2)$, independent retention of each vertex with probability $1/2$ gives
$$
\alpha(H)-\mathbb E\,\alpha(H[W])\ge m\varepsilon(\rho).
$$
This is Conjecture 2.9 of [1].

**Conclusion (Bollobás–Erdős–Tuza, 1991; documented in print in 1994).** For each fixed $c>0$, uniformly over $n$-vertex graphs with $\alpha(G)\ge cn$, we have $h(G)=o(n)$ [1, Conjecture 4.1; 2, p. 224].

## Proof and finite bound

Fix an integer $r\ge3$. Form $H$ by replacing each vertex $v$ of $G$ by an $r$-clique $C_v$ and joining two cliques completely whenever their original vertices are adjacent. Every independent set of $H$ uses at most one representative of each clique; conversely any independent set of $G$ lifts to one in $H$. Thus $\alpha(H)=\alpha(G)$, and $\rho=\alpha(G)/(rn)\in[c/r,1/r]$ is in the range of AFKK.

Retain the vertices of $H$ independently with probability $1/2$. Let $D$ be the set of original vertices whose entire clique was deleted. Then $|D|$ has law $\operatorname{Bin}(n,2^{-r})$, and lifting independent sets using retained representatives gives the exact equality $\alpha(H[W])=\alpha(G-D)$. By AFKK and monotonicity of $\varepsilon$,
$$
rn\varepsilon(c/r)\le \alpha(G)-\mathbb E\,\alpha(G-D).
$$
The drop is zero unless $D$ meets every maximum independent set of $G$, hence zero if $|D|<h(G)$. It is always at most $n$. Dividing by $n$ yields
$$
r\varepsilon(c/r)\le \Pr\{|D|\ge h(G)\}.
$$
If $h(G)>2^{-r}n$, Hoeffding's inequality [3] gives the finite bound
$$
h(G)\le 2^{-r}n+
\sqrt{\frac{n}{2}\log\frac{1}{r\varepsilon(c/r)}}.
$$
The same bound is immediate when $h(G)\le2^{-r}n$. The logarithm is nonnegative by the preceding probability inequality. For fixed $c,r$, divide by $n$ and take the limit superior: the uniform bound is $2^{-r}$. Sending $r$ to infinity proves the conclusion.

The proof only needs a uniform positive chance that half-sampling reduces the independence number at densities in $[c/r,1/r]$. Neither conjecture is proved unconditionally here, and no reverse implication is claimed.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

[1] N. Alon, E. Friedgut, G. Kalai, and G. Kindler, [*The success probability in Levine's hat problem, and independent sets in graphs*](https://arxiv.org/abs/2208.06858), SIAM Journal on Discrete Mathematics **37** (2023), 2717–2729, Conjectures 2.9 and 4.1.

[2] P. Erdős, *Problems and results on set systems and hypergraphs*, in *Extremal Problems for Finite Sets* (Visegrád, 1991), Bolyai Society Mathematical Studies **3** (1994), 217–227.

[3] W. Hoeffding, [*Probability inequalities for sums of bounded random variables*](https://doi.org/10.1080/01621459.1963.10500830), Journal of the American Statistical Association **58** (1963), 13–30.
