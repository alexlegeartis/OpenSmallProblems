# Robust domination and the Caccetta–Häggkvist threshold

Alexey Kravatskiy · 7 December 2026

## Abstract

For every $\ell\ge3$ and every fixed $s\ge1$, the supremum of minimum outdegree divided by order among oriented graphs of directed girth greater than $\ell$ is unchanged by passing to a robust outregular subclass. Every density strictly below that supremum is exceeded at unbounded orders by outregular graphs that remain strongly connected after removal of a positive linear fraction of their vertices and in which each set of at most $s$ vertices has a positive linear number of common predecessors. Both fractions are independent of the order. The Caccetta–Häggkvist conjecture for each cycle length is consequently equivalent to its restriction to this subclass; this does not determine the unrestricted threshold.

## Statement

All graphs are finite and nonempty. An oriented graph has no loops, multiple arcs, or opposite arc pairs. Write $g(D)$ for directed girth (infinity for acyclic graphs) and $\delta^+(D)$ for minimum outdegree. For $\ell\ge3$ let

$$c_\ell=\sup_{g(D)>\ell}\frac{\delta^+(D)}{|V(D)|}.$$

A common predecessor of a nonempty set has an arc to every member of the set. An $N$-vertex graph is **$(\beta,s)$-robust** if it remains strongly connected after deletion of fewer than $\beta N$ vertices and each nonempty set of at most $s$ vertices has at least $\beta N$ common predecessors.

**Theorem 1.** Fix integers $\ell\ge3$ and $s\ge1$. For every real $0\le\alpha<c_\ell$, there is a $\beta>0$ and an unbounded sequence of orders $N$ admitting $(\beta,s)$-robust oriented graphs of directed girth greater than $\ell$, all outdegrees equal to an integer $d>\alpha N$. The value of $\beta$ may depend on $\ell,s,\alpha$.

**Corollary 2.** For every fixed $\ell\ge3$ and $s\ge1$, the finite Caccetta–Häggkvist assertion at length $\ell$ is equivalent to its restriction to outregular $(\beta,s)$-robust graphs, quantified over all $\beta>0$. If the conjecture fails at $\ell$, then for some single $\beta>0$ it has arbitrarily large counterexamples in that subclass.

The Caccetta–Häggkvist assertion [1] at length $\ell$ is that $\delta^+(D)\ge |V(D)|/\ell$ forces a directed cycle of length at most $\ell$. A loopless simple digraph which is not oriented already contains a directed cycle of length two. Standard outregularization deletes excess arcs; see [2, Observation 3.1 and Section 4]. Here we obtain additional linear bounds on connectivity and common predecessors. Our auxiliary input is [3, Theorem 11], which supplies high-girth digraphs with a common predecessor for every small set, without the density requirement used here.

## Proof of Theorem 1

**Seed and auxiliary graph.** Choose an oriented graph of directed girth greater than $\ell$ and minimum-outdegree density greater than $\alpha$. Delete excess outgoing arcs to make it outregular; take a sink strongly connected component, so no further outgoing arcs are lost. This gives a strongly connected graph $F$ of order $n_0$ and positive constant outdegree $d_0$ with $d_0/n_0>\alpha$. Fix $x\in V(F)$.

Use [3, Theorem 11] for directed girth at least $\ell+1$ and every set of at most $s$ vertices dominated by a common predecessor. Take a source strongly connected component $H$; a predecessor of a nonempty set in that component must still belong to it. Fix a vertex type $E\in V(H)$ and write $h=|V(H)|$ and $\Delta=\max_t d_H^+(t)>0$.

**Explicit parameters.** Put $b=\lfloor s n_0/d_0\rfloor+1$, $L=\binom{b}{s}$, $A=L\Delta$, and $C=hL$. Define

$$
\varepsilon=\tfrac12\min\left\{\tfrac13,\frac{d_0-s n_0/b}{A},\frac{d_0}{A+1},\frac{d_0-\alpha n_0}{\max\{1,\alpha C\}}\right\},
\qquad D_0=d_0-A\varepsilon,\qquad \sigma=D_0-s n_0/b .
$$

These choices give $\varepsilon,\sigma>0$, $D_0>\varepsilon$, and $d_0>\alpha(n_0+C\varepsilon)$. Take any $m\ge\max\{3,\lceil 2/\varepsilon\rceil,\lfloor s/\sigma\rfloor+1\}$ and set $K=\lfloor\varepsilon m\rfloor$, $d=md_0$. In particular $m\ge2K+1$ and $m\sigma>s$.

**Construction.** The old part is the balanced independent $m$-fold blowup of $F$: each vertex is replaced by $m$ independent copies, and each arc by all corresponding arcs between copies. Partition its $mn_0$ vertices into $b$ groups of sizes at most $\lceil mn_0/b\rceil$. The auxiliary part is the independent $LK$-fold blowup of $H$. In each type $t$, assign $K$ copies to each label consisting of an $s$-element subset of the old groups. A vertex of type $t$ has $LKd_H^+(t)$ outgoing arcs inside the auxiliary part.

Choose distinct old copies $x_1,\ldots,x_K$ of $x$ and distinct auxiliary copies $e_1,\ldots,e_K$ of $E$. Add the arcs $x_i\to e_i$, and delete exactly one old outgoing arc at each $x_i$. No other arcs go from the old to the auxiliary part. All old vertices still have outdegree $d$.

Let $a(t)$ be the directed distance from $E$ to $t$ in $H$ (zero for $t=E$). Type $t$ cannot send to an old target $y$ if $a(t)\le\ell-2$ and $y$ reaches some $x_i$ in the **untrimmed** old part in at most $\ell-2-a(t)$ steps; length zero is allowed. There are at least $d$ eligible old targets: every copy of an old outneighbor type of $x$ is eligible, since a forbidden return path would project to a walk which closes a nonempty walk of length at most $\ell-1$ with the arc from $x$ to that type.

Send each auxiliary vertex of type $t$ to exactly $d-LKd_H^+(t)$ distinct eligible old targets, including all eligible vertices in its labelled groups. This is feasible because

$$
d-LKd_H^+(t)\ \ge mD_0\ >s mn_0/b+s\ \ge s\lceil mn_0/b\rceil
$$

and the number required is at most $d$. Thus all outdegrees are $d$.

**Girth.** A short cycle internal to one part would project to a nonempty closed walk of no greater length in the corresponding base graph. A mixed cycle includes an old-to-auxiliary crossing. Following it, take the auxiliary path of length $a$ to a vertex of type $t$, the exit arc to old vertex $y$, and the old path of length $j$ to the next crossing tail $x_i$ (which may be the starting tail). If the whole cycle had length at most $\ell$, then $a+j+2\le\ell$ and $a(t)\le a$. By construction $y$ was a forbidden outgoing target of type $t$, contradiction. This also excludes opposite pairs.

**Common predecessors.** If a target set consists solely of auxiliary vertices, a common predecessor type in $H$ of its represented types gives $LK$ predecessor copies. Otherwise adjoin $E$ to the set of represented auxiliary types, obtaining at most $s$ types. A common predecessor type $t$ of these sends to $E$, so $a(t)>\ell-2$ by girth. All old vertices are therefore eligible from $t$. A label covering every old group represented in the target set gives $K$ common predecessor copies of the entire set.

**Connectivity and density.** Delete at most $K-1$ arbitrary vertices. At least $m-K-(K-1)\ge2$ unmodified copies survive in each old type. They form a strongly connected blowup of $F$; in particular a copy of a type can be reached from another copy of that type by lifting a nontrivial closed walk at the type. Each surviving modified old copy can reach an unmodified copy (it lost only one old arc), and is reached from an unmodified copy of a predecessor type. Every auxiliary type survives and its part remains strongly connected. One of the $K$ disjoint old-to-auxiliary arcs survives, and each auxiliary vertex had at least $mD_0>K-1$ old targets. Therefore the combined surviving graph is strongly connected.

Its order is $N=mn_0+CK\le m(n_0+C\varepsilon)$, so $d/N>\alpha$. Also $K\ge\varepsilon m/2\ge\beta N$ for $\beta=\varepsilon/[2(n_0+C\varepsilon)]$. This proves the theorem. □

## Proof of Corollary 2

The cyclic orientation on $\mathbb Z/(\ell d+1)\mathbb Z$ with steps $1,\ldots,d$ has directed girth greater than $\ell$, so $c_\ell\ge1/\ell$. Conversely, if a finite counterexample has order $n>1$ and minimum outdegree $d\ge n/\ell$, take its $j$-fold lexicographic power, using the standard product construction [4,5]. A cycle in more than one top-level copy projects to a nonempty closed walk in the base graph after omitting the steps within copies. Hence every power still has directed girth greater than $\ell$. Its order is $n^j$, its minimum outdegree is $d(1+n+\cdots+n^{j-1})$, and the ratio tends to $d/(n-1)>1/\ell$. Thus any finite violation makes $c_\ell>1/\ell$. Theorem 1 with $\alpha=1/\ell$ gives the robust counterexample family. The reverse implication is immediate. □

## AI Usage

OpenSmallProblems is a project in automated mathematical research. For this note, OpenAI’s Dot identified the auxiliary domination theorem, developed and checked the construction, and drafted the proof. Alexey Kravatskiy directs the project and curates its results.

## References

1. L. Caccetta and R. Häggkvist. *On minimal digraphs with given girth*. Congressus Numerantium **21** (1978), 181–187.
2. J. Hladký, D. Král’, and S. Norin. *Counting flags in triangle-free digraphs*. Combinatorica **37** (2017), 49–76. [doi:10.1007/s00493-015-2662-5](https://doi.org/10.1007/s00493-015-2662-5).
3. Y. Anbalagan, H. Huang, S. Lovett, S. Norin, A. Vetta, and H. Wu. *Large supports are required for well-supported Nash equilibria*. APPROX/RANDOM 2015, LIPIcs **40** (2015), 78–84. [doi:10.4230/LIPIcs.APPROX-RANDOM.2015.78](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.78). Theorem 11 in the proceedings is Theorem 4.4 in [arXiv:1504.03602](https://arxiv.org/abs/1504.03602).
4. J. A. Bondy. *Counting subgraphs: a new approach to the Caccetta–Häggkvist conjecture*. Discrete Math. **165–166** (1997), 71–80. [doi:10.1016/S0012-365X(96)00162-8](https://doi.org/10.1016/S0012-365X(96)00162-8).
5. A. Grzesik. *On the Caccetta–Häggkvist conjecture with a forbidden transitive tournament*. Electron. J. Combin. **24** (2017), no. 2, P2.19. [doi:10.37236/5954](https://doi.org/10.37236/5954).
