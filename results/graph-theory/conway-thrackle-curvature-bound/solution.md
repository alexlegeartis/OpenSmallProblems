# A curvature improvement for Conway's thrackle bound

Alexey Kravatskiy

## Abstract

A planar thrackle is a drawing in which any pair of edges meets exactly once. We improve the leading coefficient in the upper bound on its number of edges from $87/70$ to $128/103$. The proof turns a distinguished class of faces into a triangulated surface with boundary and uses its Euler characteristic to strengthen Song's discharging inequality. The proof uses existing computer-assisted subgraph exclusions, but no new computation.

## Statement and inputs

In a thrackle, adjacent edges meet only at their common endpoint, and independent edges cross exactly once. Conway conjectured in the 1960s that a planar thrackle has at most as many edges as vertices; see Woodall [1].

**Theorem.** If a graph on $n$ vertices and $m$ edges admits a planar thrackle drawing, then
$$
m\le \left\lfloor\max\left\{\frac65 n,\ \frac{256n-265\kappa}{206}\right\}\right\rfloor,
$$
where $\kappa=2$ for bipartite graphs and $\kappa=1$ in general. The leading coefficient $128/103$ improves on Song's $87/70$ by exactly $1/7210$.

We use two results of Filković [2, Theorem 1.1 and Lemma 4.2]. A connected thrackleable graph of minimum degree at least two that is not a cycle has a cellular embedding whose facial walks have even length at least six, on the sphere if bipartite and the projective plane otherwise. Also, every connected subgraph on at most 16 vertices contains at most one cycle, a condition denoted by (H). We use Song's computer-assisted exclusion of $\Theta(2,8,8)$, the union of three internally disjoint paths of lengths 2, 8 and 8 with the same endpoints [3, Section 6]. Song's Lemmas 2–4 give the discharging estimates below.

## The discharging slack

Fix a connected graph of minimum degree at least two that is not a cycle, with the embedding and property (H) just stated. Write $\chi$ for the Euler characteristic of the ambient surface. Assume it contains no $\Theta(2,8,8)$. Short faces have length 6, 8, or 10; other faces are long. The faces of length at most 16 have simple boundary cycles; distinct such faces have different boundary cycles. Octagon vertex sets are disjoint. There is neither a hexagon adjacent along an edge to a face of length 12, nor an octagon adjacent along an edge to a decagon. These are [3, Lemma 2].

A long face $F$ of length $d$ sends $2/3$ across each of its $h$ sides shared with a hexagon, and $1/4$ across each of its $o$ sides shared with an octagon. Let $u(F)=d-10-2h/3-o/4$, and set $u=0$ on short faces. Thus $U:=\sum_F u(F)=2m-10f$, since each short face ends at charge 10. No degree-two vertex has both corners short, by [3, Lemma 3] and the absence of $\Theta(2,8,8)$. A degree-two vertex distributes total weight one equally among its long corners. Sum these weights on $F$ to get $Q(F)$; write $a(F)$ for the number of its corners at vertices of degree at least four. Define
$$
 s_F=9u(F)+a(F)/4-Q(F) \quad(F\text{ long}),\qquad
 s_v=d_v-3-\ell_v/4 \quad(d_v\ge4),
$$
where $\ell_v$ counts long corners at $v$. Each $s_F\ge0$ by [3, Lemma 4], and each $s_v\ge0$ since $d_v/4\le d_v-3$. They are multiples of $1/4$. Each degree-two vertex paid one unit, so summing and applying Euler gives
$$
 S:= \sum_{F\ \mathrm{long}}s_F+\sum_{d_v\ge4}s_v
   =9U-(3n-2m)=87n-70m-90\chi.
$$

Call a 12-face *regular* in this proof if $o=6$, with no slack or vertex degree restriction. Its three two-edge runs facing three distinct octagons alternate three two-edge gaps [[3, Lemma 4], $d=12,o=6$ case]. The six run ends have degree at least three; the face is a simple cycle. Run midpoint weight is at most 1. A gap midpoint receives 0 if its degree is at least three, $1/2$ if degree two with a long opposite face, or 1 if degree two with a short opposite face, necessarily a decagon. In the last case call the gap exceptional: its two endpoints have degree at least four because a degree-three end would force that decagon to share an edge with the adjacent octagon, prohibited. Such gap endpoints are pairwise distinct on the face. With $I_F$ the exceptional gaps and $q_F$ a corner's contribution to $Q(F)$, this gives the exact decomposition
$$
s_F=\sum_{\mathrm{runs}}(1-q_F(\mathrm{mid}))+
 \sum_{\mathrm{gaps}\notin I_F}(\tfrac12-q_F(\mathrm{mid}))
 +(a(F)-2|I_F|)/4.
$$
The last term counts one quarter at each degree-at-least-four corner *other than* the exceptional ends. All summands are nonnegative.

## A triangle patch

For every regular face take a triangle whose corners correspond to its three different octagons and whose sides are its three gaps. Glue two triangle sides along their whole gap only if it is physically the same original two-edge path and both endpoints have degree three. In that case the octagon labels at either endpoint agree, since around the degree-three vertex the two regular faces share their gap edge and border the unique third face (the octagon) along their run edges. If any such side is unglued, call it a boundary side.

The corner intervals at any octagon are its disjoint two-side runs shared with regular faces. A gluing at that label can join only end-to-end consecutive intervals in the cyclic order of the eight sides, because a degree-three endpoint lies between those two runs. Do not identify intervals from their common octagon label alone; use solely the prescribed edge gluings. The resulting vertex links are connected chains of consecutive intervals. A closed chain uses all eight sides, so has exactly four intervals; an open chain has at most four, including the possible case of four around a full octagon with one join missing. Thus the patch components are compact triangulated surfaces, possibly nonorientable. No deep topological input is needed: before gluing, the links are intervals, each permissible gluing identifies endpoints; cyclic and linear components of these interval links give exactly disks and half-disks as vertex neighborhoods.

There are no loop sides, since their endpoint labels differ. There cannot be two distinct physical two-edge gaps joining the same pair of octagons $O,P$. Their internal vertices are off both octagons because distinct octagons are vertex-disjoint and not adjacent. If the two paths have different endpoints on at least one octagon, call it $O$. When the internal vertices differ, $O$, the two gaps, and a shorter arc (of length at most four, possibly trivial) between their endpoints on $P$ contain two cycles on at most $8+2+5=15$ vertices. If the internal vertices coincide, $O$ plus the two edges from its different endpoints to the common internal vertex already contains two cycles. If both pairs of endpoints agree but the paths differ, the two paths form a 4-cycle and together with $O$ contain two cycles on at most 11 vertices. All contradict (H).

Finally, the same physical gap cannot occur as two *unglued* sides with the same pair of octagon labels. Its two faces must share the two edges on opposite sides. At an endpoint, if their respective run edges both face the same octagon, that octagon has a single simple boundary corner there, bounded by the two run edges. This corner and the two gap faces exhaust the three sectors between the shared gap edge and the two distinct run edges; hence the endpoint has degree three. (If the run edges coincided, both gap faces would have the same two boundary edges there, leaving no octagon incident to that run edge.) Thus if their end labels agree at both ends, the two sides are glued. This rules out distinct boundary sides with the same label pair, in particular boundary digons. Every boundary circle has at least three sides.

For a component with $t$ triangles, $i$ interior vertices, $b$ boundary sides, and Euler characteristic $c$, there are exactly $b$ boundary vertices. Euler and side counting give $t=2i+b-2c$. As every interior or boundary link has at most four corners, $3t\le4(i+b)$, yielding $t\le2b+4c$. For a component with boundary, $c\le1$. If $b\ge4$, then $t\le3b$. If $b=3$, then $t\le10$ and $t$ is odd by the Euler identity, so $t\le9=3b$. Thus for the complete patch with no closed component, $T\le3B$ for total triangle and boundary side counts.

If a closed component exists, all its adjacent octagons have full cyclic links and all gaps are paired within the component. The corresponding set of original faces is closed under crossing any edge, and the dual adjacency of a connected cellular embedding on a connected surface is connected. Thus these are all faces. At gap endpoints the gluing requires degree three; a gap midpoint has degree two because the same two edges bound the two incident faces there. The same holds for every run midpoint, since the entire run is shared with an octagon, whose boundary is simple. Therefore after suppressing degree-two vertices the graph is cubic and exactly one suppressed vertex lay in each edge. Consequently $m/n=6/5$.

## Paying for boundary sides

Assume no closed component. A regular face has $u=1/2$, so their total $U$-mass is $T/2\le(3/2)B$. Classify every boundary gap in exactly one of the following cases, in order.

1. **Its midpoint has degree at least three.** This gap loses $1/2$ in an individual gap term of $s_F$. Pay its cost $3/2$ from that term, at rate 3 per unit of slack.
2. **Its midpoint has degree two facing a decagon.** Mark both ends. They have degree at least four and exactly one octagon around them. Each such vertex $v$ satisfies $s_v\ge1/4$, and can receive at most two marks, because only the two corners adjoining its unique octagon corner can mark it. A regular corner has at most one associated gap end. Thus the number of sides of this type is at most the number of marked vertices, which is at most $4\sum s_v$; the cost is at most $6\sum s_v$.
3. **Its midpoint has degree two facing a long face, but some endpoint has degree at least four.** Mark one such endpoint in the source regular face. Its corner is not an exceptional end, since distinct gaps of this face have different ends, so there is an individual $1/4$ term for it in $s_F$. Pay $3/2$ from that $1/4$ at rate 6. These terms are distinct from the midpoint terms in case 1 and from the $s_v$ in case 2; within one face each corner funds at most one side.
4. **Its midpoint has degree two facing a long face and both endpoints have degree three.** The opposite face cannot be regular, for it sees the same two contiguous non-octagonal sides, a complete gap in its own pattern, and then the side would have been glued. Charge this boundary side to that opposite, nonregular long face $F$. It contributes two successive side occurrences of $F$ that face neither a hexagon nor an octagon. For distinct sides charged to $F$, these pairs are disjoint, and their midpoints are distinct. Indeed, at a degree-two midpoint the other unique corner is in a distinct regular face, so the midpoint occurs only once on $F$, even when $F$ has a repeated vertex elsewhere. At each such midpoint $Q(F)$ receives exactly $1/2$, because the degree-two vertex has two long corners. Writing $b_F$ for the number charged, $b_F\le\lfloor(d-h-o)/2\rfloor$ and $Q(F)\le d-b_F/2$.

We now have
$$
 U\le 6\sum_{\mathrm{regular}\ F}s_F+6\sum_{d_v\ge4}s_v+
        \sum_{\mathrm{nonregular\ long}\ F}(u(F)+\tfrac32 b_F).
$$
To bound each last cost by $6s_F$, use the following checks.

* For $d=12,\ o=0,1,2,3,4,5$ there are at least $z=0,2,2,4,4,6$, respectively, corners between an octagon side and a non-octagon side. For $o=3,4,5$, this follows from at least two, two, or three distinct octagons (each has at most two sides, distinct octagons being vertex-disjoint), hence that many separated runs. For $o=1,2$ use at least one run, shorter than the whole boundary. These transition corners all have degree at least three, so give zero, and are disjoint from the $b_F$ charged middles, which have two non-octagon sides. Thus $s_F\ge 9u-12+z+b_F/2$. For $o=0,1,2,3,4,5$ the constant bounds $9u-12+z$ are $6,23/4,7/2,13/4,1,3/4$, respectively, and $u\le6(9u-12+z)$ in every case. The remaining cost $(3/2)b_F$ is at most $6b_F/2$.
* For $d=14$, [3, Lemma 4] gives $u\ge5/3$. The possibility $h=2,o=4$ gives $u=5/3$, $b_F\le4$, and at least two transitions between marked (hexagon or octagon) and unmarked sides. Thus $s_F\ge9u-14+2=3$, and the cost is at most $23/3<6\cdot3$. In every other case $u\ge23/12$: if neither type or one type occurs this follows from Song's separate estimates in [3, Lemma 4], and otherwise use $h\le2$, $h+o\le6$, and $(h,o)\ne(2,4)$. With $b_F\le7$, the ratio is at most
$(23/12+21/2)/(9\cdot23/12-14)=149/39<6$, using that $(u+21/2)/(9u-14)$ decreases with $u$.
* For $d=16$, $u\ge2$ from Song. The bound $s_F\ge9u-16+b_F/2$ suffices because $u\le6(9u-16)$ for $u\ge2$ and $(3/2)b_F\le6b_F/2$.
* For $d\ge18$, Song gives $u\ge d/3-3$, since the hexagon-free lower $3d/4-10$ is also at least this. With $s_F\ge9u-d$ and $b_F\le d/2$ the cost/deficit ratio is at most $(13d/12-3)/(2d-27)\le11/6<6$. The first comparison substitutes the lowest $u$ using monotonicity of $(u+3d/4)/(9u-d)$, and the second is tight at $d=18$ and improves thereafter.

Thus $U\le6S$. Inserting $3n-2m=9U-S$ yields $3n-2m\le53S$, hence $3708m\le4608n-4770\chi$, equivalently $206m\le256n-265\chi$.

## Arbitrary components

A connected graph with at most one cycle has $m\le n$. Otherwise leaf-pruning gives a connected core of minimum degree at least two, not a cycle; both $m\le6n/5$ and $206m\le256n-265\kappa$ transfer from the core after restoring leaves, whichever its type. If every component is of the weaker type, sum $6n/5$; otherwise use the better branch with intercept for one component, and $m\le(128/103)n$ for all others. The crossover is $n=1325\kappa/44$ (approximately $30.114\kappa$), so for integer $n\ge31$ in general and $n\ge61$ in the bipartite case, the linear branch dominates. Relative to Song, its exact real pre-floor improvement is $(n+5\kappa)/7210$; integer floors need not improve at every $n$.

## References

1. D. R. Woodall, *Thrackles and deadlock*. In D. J. A. Welsh (ed.), *Combinatorial Mathematics and its Applications*, Academic Press, 1971, pp. 335–347.
2. I. Filković, *Conway's thrackle conjecture: an upper bound of 5n/4*. [arXiv:2612.01414v1](https://arxiv.org/abs/2612.01414v1), 2026.
3. X. Song, *Decagon pairs and an improved upper bound for thrackleable graphs*. [arXiv:2612.06932v1](https://arxiv.org/abs/2612.06932v1), 2026.

## AI Usage

OpenAI’s Dot developed and checked the curvature argument and drafted this note as part of OpenSmallProblems. Alexey Kravatskiy directs and curates the project.
