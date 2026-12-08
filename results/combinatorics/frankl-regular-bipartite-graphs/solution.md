# Frankl's conjecture on regular bipartite graphs

Alexey Kravatskiy  
8 December 2026

## Abstract

For every fixed positive integer $t$, Frankl’s union-closed sets conjecture is equivalent to its restriction to union closures of uniform regular simple hypergraphs whose incidence graphs give a common neighbor to any group of at most $t$ vertices on either shore. In the graph formulation, it suffices to consider simple regular bipartite graphs with this property. The degree is not fixed. We give a short uniformization using Peng’s regular-family theorem, then prove the stronger two-shore statement directly, without invoking that theorem.

## Statement and graph consequence

Frankl posed the conjecture in 1979 [1]. El-Zahar [2] gave a formulation for general hypergraphs, and Bruhn, Charbit, Schaudt and Telle [3] gave the bipartite-graph formulation. The restrictions below concern the generating hypergraph and the incidence graph simultaneously.

For a finite nontrivial union-closed family $F$, put $p(F)=\max_{x\in\bigcup F}|\{A\in F:x\in A\}|/|F|$. Nontrivial means at least one member is nonempty. For a hypergraph $H$, its union closure $\mathcal U(H)$ consists of all distinct unions of its edges, including the empty union. A uniform regular hypergraph has constant edge size and constant point degree. Say that a bipartite graph has $C_t$ if every nonempty group of at most $t$ vertices lying in one shore has a common neighbor.

**Theorem.** For every finite nontrivial union-closed family $F$, every $\tau\in(p(F),1)$, and every positive integer $t$, there is a finite uniform regular simple hypergraph $H$ with nonempty edges and incidence property $C_t$ on both shores, transitive on its edges under its automorphism group, such that $p(\mathcal U(H))<\tau$. Thus the infimum of $p(F)$ over all nontrivial union-closed families is unchanged under this restriction. In particular, Frankl’s $1/2$ conjecture is equivalent to its restriction to this class. Its maximal-stable-set version is equivalent to its restriction to connected simple regular bipartite graphs with $C_t$, diameter at most three, and automorphisms transitive on one shore.

For the graph consequence take $t\ge2$ without loss of generality. Let $a$ and $b$ be the incidence-graph degrees on the edge and point shores, respectively. Replace each edge vertex by $a$ twins and each point vertex by $b$ twins, replacing each incidence by a complete bipartite graph between the two twin classes. The resulting simple graph is $ab$-regular (each edge twin has $a$ neighbor classes of size $b$, each point twin $b$ of size $a$). Any maximal stable set contains either all or none of a twin class; contraction gives a bijection on maximal stable sets preserving vertex marginals. An automorphism of the original incidence graph extends to the corresponding twin classes; permutations within each class are also automorphisms. Thus edge transitivity becomes transitivity on the generator shore. Property $C_t$ survives: project at most $t$ twins to their original vertices, then lift a common neighbor. Property $C_2$ implies connectedness and diameter at most three: same-shore pairs have a common neighbor; for an opposite-shore pair $u,v$, first take a neighbor of $v$ and use $C_2$ to join $u$ to it by a path of length at most two.

In the incidence graph, the map
$$
 B\longmapsto (V(H)\setminus B)\ \cup\ \{e\in H:e\subseteq B\}
$$
is a bijection between edge unions and maximal stable sets. The displayed set is stable; it is maximal because each point of $B$ lies in a contained generator, and each generator not contained in $B$ meets its complement. Conversely, a maximal stable set is determined by its point-shore intersection, and the complement of that intersection is the union of its chosen generators. Thus presence in the union corresponds to absence from the maximal stable set. If Frankl fails, take $\tau=1/2$: the resulting graph has **no** point-shore vertex belonging to at most half of the maximal stable sets. Failure on one shore suffices. The converse follows from the standard graph formulation [3, Conjecture 2 and Theorem 5], which asks for such a vertex in each shore.

## Short uniformization using Peng’s theorem

Peng [4, Theorem 1.2 and Appendix E] gives a union-closed family $A$ with all point frequencies equal to some $p_*<\tau$, whenever $\tau>p(F)$. Let $m=|A|$, and let $k$ range through multiples of $m$. Take as generators all words on $k$ disjoint copies of the ground set of $A$ that use each member of $A$ exactly $k/m$ times. Every generator has size $(k/m)\sum_{B\in A}|B|$, and each copied point is in a $p_*$ fraction of generators by positional symmetry. Every group of at most $k/m$ points shares a generator: place the top of $A$ in the relevant copies.

Let $U_k$ be the family of unions of nonempty collections of these generators. It lies inside $A^k$, is symmetric in the $k$ copies, and includes the balanced type class. The latter has uniform product probability at least $(k+1)^{-m}$: the exact mean type of a multinomial law is a mode, and there are at most $(k+1)^m$ types. Under the uniform product law, the empirical frequency in the $k$ copies of a fixed original point concentrates exponentially near $p_*$, by the Bernoulli Chernoff bound. Conditioning on $U_k$ costs at most a factor $(k+1)^m$ in exceptional probability, and is uniform counting. Positional symmetry now shows that the individual copied point frequencies converge to $p_*$, uniformly over the finitely many original points. Including the empty union only lowers frequencies. This proves the uniform regular generator reduction, with $C_t$ on the point shore alone. The strengthening to both shores is proved below.

## Exact balancing of both shores

**Calibrated rational markers.** Let $I=\bigcup F$ and let $z_i$ be the absence probability of $i$ for a uniform member of $F$. Set $z_0=1$. Choose rational $1-\tau<C<\min_{i\in I}z_i$. For an integer $L\ge t$ and $i\in I\cup\{0\}$, put $\rho_i=C/z_i$, choose rational
$$
 \rho_i^{1/L}<c_i<\min(1,\rho_i^{1/L}+L^{-2}),\qquad d_i=\rho_i/c_i^L.
$$
Both numbers lie in $(0,1)$ and tend to $1$ as $L\to\infty$, since $0<c_i^L-\rho_i\le1/L$. List the labels $c_i,d_i$ in a fixed set $T$ with $|T|=2(|I|+1)$, using separate labels even when values coincide. Write $v_h$ for the value of label $h$, and $W=\prod_{h\in T}v_h$. Fix $L$ large enough that $WC>1-\tau$.

For each $h$, form a helper family $B_h$ from a product of $j_h$ copies of $F$ on disjoint grounds, by keeping every product member and adjoining one additional member, the top with a fresh marker. It is union-closed. Give the $N_h=|F|^{j_h}$ unmarked states weight $1$ and the marked top weight $w_h=N_h(1-v_h)/v_h$. Because $|F|\ge2$, choose $j_h\ge1$ with $w_h\ge1$. The normalized law $\mu_h$ is rational, strictly positive and nondecreasing under inclusion. The marker is absent with probability $v_h$; each inherited bit of type $i\in I$ is absent with probability $z_i v_h$. View the marker as a bit of type $0$.

**Exact types and OR readings.** Use $L+3$ mutually disjoint pools for each label $h$, with $k$ positions in each pool. A tape fills each position of a pool of type $h$ by a member of $B_h$. Let $\mu$ be the product law using $\mu_h$ independently at all positions of type $h$. Let $\Gamma_k$ be the product over the pools of the exact type classes with $k\mu_h(B)$ occurrences of each state $B$, taking $k$ along multiples of all denominators. Every tape in $\Gamma_k$ has the same mass $q_k>0$. Also $\mu(\Gamma_k)$ is bounded below by a reciprocal polynomial in $k$. To see this, in each pool the exact integer mean counts form a multinomial mode: moving one count from an overfull state to an underfull state does not decrease the probability, by the neighboring multinomial probability ratio. There are at most $(k+1)^{|B_h|}$ types in that pool. The number of pools and all helper sizes are fixed as $k\to\infty$.

For each main pool of type $h$ and each bit of type $i$ in that helper, fix a list of other, mutually distinct pools: one of each label other than $h$, plus $L$ of label $c_i$ and one of label $d_i$. Use distinct pools for repeated labels, possible with $L+3$ of each. This choice defines a group of output coordinates, one per tuple of positions ranging over the Cartesian product of the main and selected mask pools. Each output is the OR of the main bit and the markers at the selected mask positions. Keep distinct coordinate labels, even when their values coincide on some tapes. The resulting map $\phi$ preserves unions. Each group of coordinates is an orbit under independent within-pool permutations; the permutations preserve the output family and act transitively on this group.

Under the uniform law on $\Gamma_k$, the selected bits are independent because they are selected from distinct pools. Each selected position has the prescribed law $\mu_h$ by permutation symmetry. Thus every output bit has exact absence probability
$$
 z_iv_h (W/v_h)c_i^L d_i=WC.
$$
For any *individual* tape in $\Gamma_k$, the fraction of absent output coordinates in each orbit is also exactly $WC$: product over all position choices in distinct pools multiplies their exact empirical absence rates. Consequently all type-tape images have the same size. Furthermore, fixing the main position and helper bit and taking the AND over its readings recovers that bit: each mask pool has a marker-free position, so among all the choices there is one where all masks are absent. Thus $\phi$ is injective on $\Gamma_k$, and $\phi(\Gamma_k)$, with each image counted once, is a simple uniform regular hypergraph $H_k$. Its edges are nonempty since $1-WC>0$. The pool permutations act transitively on the exact type tapes, so equivariance makes the hypergraph edge-transitive.

**Counting the expanded family.** Let $U_k$ be the union closure formed from nonempty collections of generators. Each $Z\in U_k$ has a preimage $y$ that is the coordinatewise union of a nonempty collection of type tapes, since $\phi$ preserves unions. This $y$ dominates one of these type tapes. The coordinatewise monotonicity of each helper probability therefore gives $\mu(y)\ge q_k$. Distinct outputs have distinct representatives, so for any output event $E$,
$$
 |U_k\cap E|q_k\le\mu(\phi^{-1}(E)),\qquad
 |U_k|\ge|\Gamma_k|,\qquad
 \frac{|U_k\cap E|}{|U_k|}\le \frac{\mu(\phi^{-1}(E))}{\mu(\Gamma_k)}.
$$
In an arbitrary tape the average absence in an orbit is the product of the empirical main-bit absence rate and the empirical mask-pool marker absence rates. Each factor lies in $[0,1]$. If all empirical rates are within $\eta$ of their means, each orbit’s product is within $(|T|+L+1)\eta$ of $WC$. Hence a bad orbit statistic implies that every representative has an atypical pool rate. Under $\mu$, any one rate is an average of $k$ independent Bernoulli variables, and there are a fixed finite number of rates; the probability of any deviation larger than $\eta>0$ decays exponentially in $k$. The representative inequality makes the bad proportion in $U_k$ tend to zero. Within-pool permutation invariance now gives that every individual output point’s absence frequency equals the expected absence statistic in its orbit. The convergence to $WC$ is uniform over the finitely many orbit types. For large $k$, all presence frequencies are below $\tau$. Adjoining the empty union only lowers them.

**The common-neighbor property.** For any group of at most $t$ output points, put the marked top into the at most $t$ prescribed main positions. Each pool has at least $t$ marked-top entries when $k$ is large, so this is consistent with some type tape. Its generator contains the designated points. For any group of at most $t$ generators, fix an output orbit and assign a different one of its $L$ pools labeled $c_i$ to each generator. In each assigned pool choose a marker-present position of that generator’s tape; choose the remaining positions arbitrarily. The resulting single output point belongs to all the designated generators. This proves $C_t$ on both shores.

## References

1. P. Frankl, “Extremal set systems,” *Handbook of Combinatorics*, Elsevier, 1995, 1293–1329.
2. M. H. El-Zahar, “A graph-theoretic version of the union-closed sets conjecture,” *J. Graph Theory* **26** (1997), 155–163, [DOI](https://onlinelibrary.wiley.com/doi/10.1002/%28SICI%291097-0118%28199711%2926%3A3%3C155%3A%3AAID-JGT6%3E3.0.CO%3B2-Q).
3. H. Bruhn, P. Charbit, O. Schaudt and J. A. Telle, “The graph formulation of the union-closed sets conjecture,” *European J. Combin.* **43** (2015), 210–219, [10.1016/j.ejc.2014.08.030](https://doi.org/10.1016/j.ejc.2014.08.030); [arXiv:1212.4175v2](https://arxiv.org/abs/1212.4175v2), Conjecture 2 and Theorem 5.
4. X. Peng, “Frequent elements in union-closed families via random prefixes and coupled unions,” 2026, [Hexagon:2612.00255v1](https://hexagonmath.org/2612.00255v1), Theorem 1.2 and Appendix E (regular families), §9 (increasing weights and type classes). 

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.
