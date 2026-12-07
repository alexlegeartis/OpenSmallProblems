# Tuza’s inequality for binary matroids without a Fano minor

**Author:** Alexey Kravatskiy  
**Date:** 7 December 2026

**Result.** For each real \(C\ge2\), these are equivalent: (i) every finite simple graph satisfies \(\tau\le C\nu\); (ii) every simple regular matroid does; (iii) every simple binary matroid with no minor isomorphic to \(F_7\) does. Here \(\tau\) is the minimum size of a set meeting every triangle and \(\nu\) is the maximum number of pairwise disjoint triangles, treating a graph triangle as a set of three edges and a matroid triangle as a three-element circuit. In particular, the optimal constants agree. Separately, the Fano-*restriction*-free conjecture of Nomoto–van der Pol reduces to internally 4-connected instances. Neither conjecture is proved by these reductions.

## A gluing lemma

Let \(H_1,H_2\) be finite hypergraphs, with \(S=V(H_1)\cap V(H_2)\) and \(|S|\le3\). If \(|S|=3\), require \(S\) to be an edge of each. If \(\tau\le C\nu\) holds in every induced restriction of each \(H_i\), it holds in the union \(H=H_1\cup H_2\).

For \(A\subseteq S\), let \(f_i(A)=\nu(H_i[(V(H_i)\setminus S)\cup A])\). Write \(k_i=f_i(\varnothing)\) and \(g=\nu(H)-k_1-k_2\). Side packings on disjoint \(A,B\subseteq S\) combine, so
\[
f_1(A)+f_2(B)\le k_1+k_2+g .
\]
In particular \(g\) is a nonnegative integer. If \(g=0\), then \(f_i(S)=k_i\); take the union of full side covers. If \(g\ge2\), or \(g=1\) and \(|S|\le2\), take \(S\) and covers off \(S\), costing at most \(C(k_1+k_2)+|S|\le C\nu(H)\).

It remains that \(|S|=3\) and \(g=1\). If some \(s\in S\) has \(f_i(\{s\})=k_i\) for both sides, take \(S\setminus\{s\}\) and covers of the remaining side restrictions, at cost at most \(2+C(k_1+k_2)\). Otherwise each singleton increases at least one side’s packing number. Increases on opposite sides at distinct points would give \(g\ge2\). Therefore, after interchanging the sides if necessary, \(f_1(\{s\})=k_1+1\) for every \(s\in S\). For any proper \(A\subsetneq S\), combine the side-2 packing on \(A\) with a side-1 packing on a singleton in \(S\setminus A\), giving \(f_2(A)=k_2\). Cover all of \(H_1\) with at most \(C(k_1+1)\) vertices. That cover contains some \(s\in S\), because \(S\) is an edge of \(H_1\). Add a cover of \(H_2-s\) of size at most \(Ck_2\); the already chosen \(s\) meets every other edge of \(H_2\). The total is at most \(C\nu(H)\).

## Binary separations

Represent the ground set \(E\) of a simple binary matroid by distinct nonzero vectors in \(\mathbb F_2\)-space. A triangle is a triple that sums to zero. For a partition \(E=X_1\sqcup X_2\), put \(U_i=\operatorname{span}(X_i)\), \(W=U_1\cap U_2\), \(S=E\cap W\), and \(E_i=(X_i\setminus W)\cup S\). If \(\dim W\le2\), then \(|S|\le3\), and equality makes \(S\) a triangle in both restrictions: the three distinct nonzero vectors of a binary plane sum to zero. No triangle uses points from both \(X_1\setminus W\) and \(X_2\setminus W\). Otherwise it has exactly one point in one of those two parts, and the sum of the other two points places that point in the opposite span and hence in \(W\). Thus the triangle hypergraph is the union of the two restriction hypergraphs on \(E_i\), whose intersection is \(S\). The gluing lemma applies. If both \(|X_i|>2^{\dim W}-1\), both restrictions are proper.

Because the separation value \(r(X_1)+r(X_2)-r(E)\) is \(\dim W\), a smallest counterexample in any restriction-closed class has no 1-separation (both parts nonempty, value 0), no 2-separation (both parts at least 2, value at most 1), and no 3-separation with both parts at least 4 (value at most 2). It is internally 4-connected. Ground sets of size at most three satisfy the inequality directly. This already reduces Nomoto–van der Pol’s Fano-restriction-free conjecture to internally 4-connected members of that class.

## Equivalence with graph Tuza

Seymour’s 1981 decomposition, (6.5), builds every \(F_7\)-minor-free binary matroid from regular matroids and copies of \(F_7^*\) by proper 1- and 2-sums. An internally 4-connected one must therefore itself be regular or \(F_7^*\). Seymour’s 1980 theorem (14.3) builds every regular matroid from graphic or cographic matroids and \(R_{10}\) by 1-, 2-, and 3-sums. A last such sum gives an exact rank separation of connectivity value 0, 1, or 2, respectively, with both parts of size at least 1, 2, or 4, respectively: (2.1), (2.6), (2.9). Thus an internally 4-connected regular matroid is graphic, cographic, or \(R_{10}\). The use of separators needs only *actual restrictions* of the parent matroid; there is no need to add virtual triangle elements or simplify the summands.

A simple graphic matroid is the cycle matroid of a simple graph and has the same triangles. Nomoto–van der Pol’s Theorem 1.4 handles the cographic case with bound 2. \(F_7^*\) is triangle-free, since cocircuits of \(F_7\) are complements of its three-point lines and have size four. \(R_{10}\) is triangle-free because its ten binary columns have weight three in \(\mathbb F_2^5\), so three columns cannot sum to zero.

Consequently (i) rules out all possible smallest counterexamples to (iii). The converse follows since every simple graph’s cycle matroid is simple regular, and regular matroids have no \(F_7\)-minor. The optimum ratio is at least 2 in all classes, as \(K_4\) has \(\tau=2\), \(\nu=1\). This proves equality of the three suprema and transfers every universal simple-graph bound with the same constant. The proof is unweighted; it does not address parallel copies.

**Pointwise consequence.** If a simple binary matroid with no \(F_7\)-minor has ratio \(\tau/\nu>2\), then it has a graphic restriction with at least that ratio. Among restrictions with positive packing number, choose one of largest ratio and, among ties, one with the fewest elements. Its ratio is greater than both 2 and those of its proper restrictions. Apply the separation argument at the maximum of 2 and those proper-restriction ratios. The chosen restriction is internally 4-connected, so the same classification makes it graphic.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identified the connection with graph Tuza, developed the separation argument, checked the reduction, and drafted this note. Alexey Kravatskiy directs the project and curates the results.

## References

1. Z. Tuza, “Conjecture,” in *Finite and Infinite Sets*, Eger, 1981, Colloquia Mathematica Societatis János Bolyai 37, North-Holland, 1984, p. 888. See also Z. Tuza, “A conjecture on triangles of graphs,” *Graphs and Combinatorics* **6** (1990), 373–380. [doi:10.1007/BF01787705](https://doi.org/10.1007/BF01787705).
2. K. Nomoto and J. van der Pol, “Tuza’s conjecture for binary geometries,” *SIAM Journal on Discrete Mathematics* **38** (2024), 1676–1685, Conjectures 1.1–1.2 and Theorem 1.4. [doi:10.1137/22M1511229](https://doi.org/10.1137/22M1511229). [Full text](https://epubs.siam.org/eprint/4CCHVG53FK4KHYYHTEUN/full).
3. P. D. Seymour, “Decomposition of regular matroids,” *Journal of Combinatorial Theory, Series B* **28** (1980), 305–359, (2.1), (2.6), (2.9), (14.3), and §7 for \(R_{10}\). [doi:10.1016/0095-8956(80)90075-1](https://doi.org/10.1016/0095-8956(80)90075-1). [Full text](https://web.math.princeton.edu/~pds/papers/regular/paper.pdf).
4. P. D. Seymour, “Matroids and multicommodity flows,” *European Journal of Combinatorics* **2** (1981), 257–290, (6.5), p. 267. [doi:10.1016/S0195-6698(81)80033-9](https://doi.org/10.1016/S0195-6698(81)80033-9). [Full text](https://www.sciencedirect.com/science/article/pii/S0195669881800339/pdf).
