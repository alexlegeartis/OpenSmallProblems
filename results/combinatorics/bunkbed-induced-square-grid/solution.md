
**Question.** Can a finite induced subgraph of the square lattice violate the bunkbed inequality with independent, identically distributed vertical bonds and independent, identically distributed horizontal bonds?

**Answer.** Yes, with different parameters in the two orientations. For every sufficiently small $\delta>0$, there is a connected finite induced subgraph $G_\delta\subset\mathbb Z^2$ of maximum degree three with a strict reversal at horizontal retention $1-\delta$ and vertical retention $\delta^{5/4}$. The girth of $G_\delta$ tends to infinity.

## Proof

The bunkbed of a graph $G$ has two copies $G_0,G_1$ and a vertical bond $v_0v_1$ for every vertex $v$. Write $u_i\leftrightarrow v_j$ for connection in the retained graph. We show that there are vertices $u,v$ for which

$$
\mathbb P(u_0\leftrightarrow v_1)>\mathbb P(u_0\leftrightarrow v_0).
$$

The construction uses a finite planar graph $H$ with a strict reversal, horizontal retention $1/2$, and three fixed vertices $S$ whose vertical bonds are open; all other vertical bonds there are closed. This is Theorem 1.2 of Gladkov, Pak and Zimin [1].

**Planar routing.** Replace every vertex of $H$ by a path with a port for each incident edge, in its cyclic order around the vertex. The designated representative is an endpoint of this path. At representatives corresponding to $S$, add a leaf. This preserves planarity and keeps all degrees at most three. Give the resulting skeleton an orthogonal grid drawing [2] and scale it by $t=\lceil\delta^{-3/4}\rceil$. At each added leaf leave a private empty square of side proportional to $t$. In the interior of each edge representing a bond of $H$, also reserve a private empty rectangle of length and width proportional to $t$, around a straight section of that edge. Before scaling these reservations can be made disjoint by fixing a sufficiently fine grid drawing; after scaling, disjoint pieces of the drawing have separation at least two. At a common endpoint their rays depart in distinct coordinate directions.

Each edge of $H$ will be represented by a path (wire) with length

$$
L=\frac{\log(1/2)}{\log(1-\delta)}+O(1).
$$

To tune a wire's length, choose disjoint three-step horizontal spans along its reserved section, separated by at least three steps. A span can be left intact or replaced with a three-step cap and two vertical legs of equal height $h\ge2$, adding $2h$ steps. The same construction applies to a vertical section by rotation. Spacing makes the wire induced and prevents new adjacencies to other parts of the graph. With $M\asymp t$ spans and a maximum height $H_0\asymp t$, sums of $M$ terms in $\{0,2,3,\ldots,H_0\}$ contain every integer from $2$ to $MH_0$: for exactly $j$ nonzero terms the interval is $[2j,jH_0]$, and for $H_0\ge3$ the intervals overlap or touch. The original wire length is $O(t)$, while the available even increments span order $t^2$; the desired order $\delta^{-1}$ lies between these scales. Choosing the nearest admissible length gives the claimed estimate. Connector and leaf-arm lengths stay $O(t)$.

**Random vertical bonds.** Attach an induced tree comb at each of the three reserved leaves. It has a straight spine with teeth at every third vertex, all in one direction. The spine and teeth have length proportional to $t$, giving $\Theta(t^2)$ vertices at distance $O(t)$ from their corresponding representative along a specified path. A single stem connects each comb to its leaf, with enough clearance that there is no other adjacency to the rest of the drawing. Thus a comb can change connectivity on the core only by joining its representative to the corresponding representative in the other layer. Outside the three combs, the drawing has $O(\delta^{-1})$ vertices. Degree at most three and the induced-grid property hold throughout. Every cycle uses at least one complete wire, so the girth is $\Omega(\delta^{-1})$.

Set $q=1-\delta$ and $r=\delta^{5/4}$. The probability of an open vertical bond outside the combs is $O(r\delta^{-1})=O(\delta^{1/4})$. For any comb vertex the probability its prescribed path to the representative fails in at least one layer is $O(\delta t)=O(\delta^{1/4})$. By Markov’s inequality, with failure probability $O(\delta^{1/4})$ at least half of the comb vertices reach the representative in both layers. Conditional on the horizontal bonds, the probability that no such vertex has an open vertical bond is then at most

$$
\exp(-c r t^2)=\exp(-c\,\delta^{-1/4}).
$$

There are only three combs. All port connectors remain open except with probability $O(\delta t)$, by a union bound over both layers.

**Preservation of the reversal.** Contract the port connectors on the event that they are open. On the event that there are no vertical bonds outside the combs and that every comb joins its own representatives in the two layers, the connectivity of the representatives is exactly that of the fixed-post model in which a horizontal bond is open if its wire is all-open. Wire indicators, taken without conditioning on these events, are independent and have means $q^L=1/2+O(\delta)$. Couple each to its counterpart in $H$ using independent uniform random variables; since $H$ is fixed, the mismatch probability is $O(\delta)$. Adding the probabilities of the other failure events above proves convergence in total variation, at rate $O(\delta^{1/4})$, for the partition induced on all marked vertices. The two connection probabilities therefore converge to those of [1], whose difference is strictly positive. The asserted inequality follows for all sufficiently small $\delta$.

**Scope.** This places the reversal in the class of finite induced square-lattice subgraphs with common probabilities within each orientation. The base graph depends on $\delta$. The proof does not use a full rectangular box, and the two bond probabilities are not equal. No claim is made for boxes, the full lattice, or equal probabilities in the two orientations.

## References

1. N. Gladkov, I. Pak and A. Zimin, “The bunkbed conjecture is false,” *Proceedings of the National Academy of Sciences* **122** (2025), e2420725122. [DOI](https://doi.org/10.1073/pnas.2420725122).
2. R. Tamassia, “On embedding a graph in the grid with the minimum number of bends,” *SIAM Journal on Computing* **16** (1987), 421–444. [DOI](https://doi.org/10.1137/0216030).

