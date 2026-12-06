# The chromatic–clique gap in typical induced $C_6$-free graphs

Alexey Kravatskiy · 6 December 2026

## Abstract

Let $G$ be uniformly random among labelled graphs on $n$ vertices with no induced six-cycle. With probability tending to one, $\chi(G)\ge(1/4-o(1))n$ and $\omega(G)\le(7/40+o(1))n$. The strict inequality $\chi>\omega$ survives every deletion of at most $n/8$ vertices. The counting argument shows that a typical graph with neither a triangle nor a four-cycle has independence number less than $7n/20$.

## 1. Statement

[Reed and Yuditsky, Theorem 3][ry] showed that for $k\ne6$, almost all induced-$C_k$-free graphs have chromatic number equal to clique number. Their Theorem 4 and Section 3 instead give an asymptotic upper bound for $k=6$. The following theorem settles the equality comparison in that remaining case.

**Theorem.** For a uniformly random labelled induced-$C_6$-free graph $G_n$ on $[n]$, with probability $1-o(1)$,
$$
\chi(G_n)\ge (1/4-o(1))n,\qquad
\omega(G_n)\le (7/40+o(1))n.
$$
On the same event, for every $Z\subseteq[n]$ with $|Z|\le n/8$, the chromatic–clique gap of $G_n-Z$ is at least $(1/80-o(1))n$.

We use $\alpha(F)$, $\chi(F)$, and $\omega(F)$ for independence, chromatic, and clique numbers. A $C_4$-free graph in the counting lemmas has no ordinary four-cycle, whether induced or not. A graph of girth at least five means one with neither an ordinary triangle nor a four-cycle, including forests. All counts are labelled, and all logarithms used for counting are to base two.

## 2. Counting with a prescribed independent set

**Lemma.** For a prescribed $A\subseteq[m]$, the number of $C_4$-free graphs on $[m]$ with $A$ independent has logarithm at most
$$
\frac{|A|\sqrt{m-|A|}+(m-|A|)\sqrt m}{2}+o(m^{3/2}),
$$
uniformly over $A$.

**Proof.** Fix $\varepsilon>0$. The [Morris–Saxton sparse container theorem][ms], in the form of [Yang, Theorem 2.1][yang], covers all $C_4$-free graphs on $[m]$ by at most $2^{\varepsilon m^{3/2}}$ graphs having at most $c(\varepsilon)m^{3/2}$ edges each. Remove all pairs inside $A$ from these hosts. The desired graphs are still covered.

For a fixed sparse host $G$, use Yang's Proposition 3.1 with $t=\lceil\sqrt{\log_2 m}\rceil$ and $r=t^{16}$. It gives a diagonal graph $D$ with $\Delta(D)<r$ and subgraphs $C\subseteq G$ for which the family $\mathcal Q_D(C)$ of four-cycles with neither diagonal in $D$ has at most $m^2/t$ members. The number of $C_4$-free subgraphs of $G$ is at most $2^{o(m^{3/2})}$ times the maximum count in these $C$.

In Yang's encoding (Section 4.1 and Lemma 4.2), repeatedly remove a connected $t$-vertex set from $D[N_C(u)]$ until none remains, then let $\mathcal K_u$ be the component vertex sets in the remainder. The removed sets together with $\mathcal K_u$ partition $N_C(u)$. A set $S$ of this partition corresponds to a vertex of degree $|S|$ in a split-vertex graph. The $C_4$-free subgraphs of $C$ are encoded by a record with $(m+1)^{e(D^t)}$ possibilities and a matching in that graph. As $e(D^t)\le mr^t=m^{1+o(1)}$, the record costs $o(m^{3/2})$ bits. Yang's Proposition 2.3 bounds the matching logarithm by half the sum of the square roots of the split degrees. The removed $t$-sets contribute at most $2e(C)/\sqrt t=o(m^{3/2})$ to this sum.

We refine the remaining estimate of Yang's Lemma 4.3 by retaining the supports. If $N_C(u)\subseteq W$ for each $u\in T$, we claim
$$
\sum_{u\in T}\sum_{S\in\mathcal K_u}\sqrt{|S|}
\le |T|\sqrt{|W|}+o(m^{3/2}). \tag{1}
$$
Put $f_u=\sum_{S\in\mathcal K_u}\mathbf1_S/\sqrt{|S|}$. The relevant vectors are supported on $W$ and their squared norms sum to at most $2e(C)$. Over unordered pairs $ab$ in $D$, their inner products sum to at most $\sum_v e(D[N_C(v)])\le r e(C)$, since $0\le f_u\le\mathbf1_{N_C(u)}$.

For each $ab\notin D$ with nonempty common support, choose one point $x$ there. Let $S_a,S_b$ be the small components containing $x$. The inner-product contribution on $S_a\cap S_b$ is at most one. Every other point $y$ of the common support lies in a different small component from $x$ on at least one side; consequently $xy\notin D$ and $a,x,b,y$ form a member of $\mathcal Q_D(C)$. Each such cycle is charged for at most its two diagonals. Thus
$$
\Big\|\sum_{u\in T}f_u\Big\|_2^2
\le |T|^2+2(r+1)e(C)+4|\mathcal Q_D(C)|
=|T|^2+o(m^2).
$$
Cauchy–Schwarz against $\mathbf1_W$ proves (1), with uniform errors since $r=O((\log m)^8)$, $e(C)=O_\varepsilon(m^{3/2})$, and $|\mathcal Q_D(C)|\le m^2/t$.

Apply (1) with $T=A,\ W=[m]\setminus A$, and then with $T=[m]\setminus A,\ W=[m]$. Add, multiply by $1/2$ for the matching bound, restore the lower-order record and container costs, sum over the initial hosts, and send the arbitrary fixed $\varepsilon$ to zero. This proves the lemma.

Writing $g(a)=(a\sqrt{1-a}+1-a)/2$, sum the lemma over the at most $2^m$ choices of an independent set of size $\lceil 7m/20\rceil$. Since $g$ decreases on $(0,1)$ and $\sqrt{13/20}<807/1000$, the number of $C_4$-free graphs with $\alpha\ge 7m/20$ is at most
$$
2^{(18649/40000+o(1))m^{3/2}}. \tag{2}
$$

## 3. Lower count for graphs of girth at least five

The classical [polarity construction, Brown, Section 3][brown] gives a $C_4$-free graph $P$ on $m$ vertices with $e\ge (1/2-o(1))m^{3/2}$ edges at every sufficiently large $m$. On the one-dimensional subspaces of $\mathbb F_p^3$, join distinct orthogonal subspaces. Two distinct vertices have at most one common neighbour because their orthogonal planes intersect in a line. Every degree is at least $p$. Take a prime $p=(1-o(1))\sqrt m$ with $p^2+p+1\le m$, by the prime number theorem, and pad with isolated vertices.

In a $C_4$-free graph the triangles are edge-disjoint: two triangles sharing an edge would give a four-cycle through their two distinct third vertices. If $P$ has $j$ triangles, choose one of the seven proper edge subsets of each, independently, and an arbitrary subset of the other edges. All resulting spanning graphs have girth at least five. There are $7^j 2^{e-3j}\ge 7^{e/3}$ distinct results. Hence the number of graphs on $[m]$ of girth at least five is at least
$$
2^{(\log_2(7)/6-o(1))m^{3/2}}. \tag{3}
$$
The exponents in (2) and (3) are separated: $18649/40000<7/15<\log_2(7)/6$, with the latter inequality following from $7^5>2^{14}$. In particular, a uniform graph of girth at least five has independence number less than $7m/20$ except with probability $2^{-\Omega(m^{3/2})}$.

## 4. Transfer to induced six-cycle exclusion

[Reed's Theorem 2 and Section 8][reed] say that all but an $o(1)$ fraction of induced-$C_6$-free graphs admit a partition $X\sqcup Y$ with $X$ independent and $G[Y]=\overline H$ for a graph $H$ of girth at least five. Such a partition also certifies that $G$ contains no induced $C_6$, irrespective of cross edges. Removing three independent vertices from a six-cycle leaves a stable triple. Removing an independent pair at distance two leaves a three-vertex path and isolate, containing a stable triple; removing an opposite pair leaves two disjoint edges. Smaller independent sets extend to a pair. Neither an induced stable triple nor an induced pair of disjoint edges can occur in $\overline H$.

Fix a partition with $|Y|=m=\lfloor n/2\rfloor$, choose $H$ from (3), and make all cross edges arbitrary. This gives
$$
2^{\lfloor n^2/4\rfloor+(\log_2(7)/6-o(1))m^{3/2}}
$$
or more distinct induced-$C_6$-free graphs. For any partition with $b=|Y|$, there are $2^{b(n-b)}$ cross-edge choices per $H$, and there are at most $2^n$ partitions total. If $|b-n/2|\ge n^{4/5}$, the cross exponent is at most $n^2/4-n^{8/5}$, which dominates the $O(n^{3/2})$ logarithm for choices of $H$ ([Yang, Theorem 1.1][yang]). These partitions contribute a negligible fraction. Otherwise $b^{3/2}=(1+o(1))m^{3/2}$. For partitions with $\alpha(H)\ge7b/20$, (2) gives an upper count of
$$
2^{\lfloor n^2/4\rfloor+(18649/40000+o(1))m^{3/2}}.
$$
This is again negligible. Multiple certificates for one graph can only increase the upper counts. It follows after adding Reed's exceptional fraction that a typical $G$ has such a partition with $b=(1/2+o(1))n$ and $\alpha(H)<7b/20$.

Since $H$ has no triangle, every colour class meets $Y$ in at most two vertices, hence $\chi(G)\ge b/2$. Every clique meets $X$ in at most one vertex, so $\omega(G)\le 7b/20+1$. After any deletion of $Z$ with $|Z|\le n/8$, the same partition still gives $\chi(G-Z)\ge (b-|Z|)/2\ge(3/16-o(1))n$ and $\omega(G-Z)\le\omega(G)\le(7/40+o(1))n$. This proves the theorem, with no union bound over deletion sets.

The theorem concerns typical graphs. It does not settle the classical Erdős–Hajnal conjecture, which quantifies over every graph in a forbidden induced-subgraph class.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. B. Reed and Y. Yuditsky, *The asymptotic $\chi$-boundedness of hereditary families*, [arXiv:2506.01070v1][ry], 2025.
2. R. Morris and D. Saxton, *The number of $C_{2\ell}$-free graphs*, **Adv. Math.** 298 (2016), 534–580. [doi:10.1016/j.aim.2016.05.001][ms].
3. T. Yang, *The number of $C_4$-free graphs*, [arXiv:2610.39595v1][yang], 2026.
4. W. G. Brown, *On graphs that do not contain a Thomsen graph*, **Canad. Math. Bull.** 9 (1966), 281–285. [doi:10.4153/CMB-1966-036-2][brown].
5. B. Reed, *The global structure of a typical graph without $H$ as an induced subgraph when $H$ is a cycle*, [arXiv:2506.03544v1][reed], 2025.

[ry]: https://arxiv.org/html/2506.01070v1
[ms]: https://doi.org/10.1016/j.aim.2016.05.001
[yang]: https://arxiv.org/html/2610.39595v1
[brown]: https://doi.org/10.4153/CMB-1966-036-2
[reed]: https://arxiv.org/html/2506.03544v1#S8
