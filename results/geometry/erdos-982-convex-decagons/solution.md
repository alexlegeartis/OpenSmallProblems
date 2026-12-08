# Erdős's Pinned-Distance Conjecture for Convex Decagons

Alexey Kravatskiy · 8 December 2026

**Question.** Must some vertex of a strictly convex decagon see at least five
distinct distances to the other vertices?

**Answer.** Yes, and a regular decagon shows the bound is sharp. This is the
ten-vertex case of Erdős's [pinned-distance conjecture, #982](https://www.erdosproblems.com/982),
for arbitrary real coordinates. The same exact value holds for eleven
vertices. The general conjecture remains open.

## Geometric constraints

Suppose every vertex sees at most four distances. A smallest enclosing
circle has a support of two antipodal polygon vertices or three vertices
whose successive circular arcs are all at most semicircles. Indeed its
center is in the convex hull of its contacts, or a small move toward
all contacts would decrease the radius. Apply planar Carathéodory to
the contacts.

Between each pair of successive support vertices $a,b$, the intervening
polygon vertices lie in the cap on their side of the chord $ab$.
For three contacts, the other support vertex lies on the opposite
side of the chord, and convexity puts the two polygonal chains on
opposite sides. Thus the relevant cap corresponds to the arc of at
most a semicircle (cf. [2, §2]).
The inscribed-angle theorem gives $\angle axb\ge\pi/2$ at any
intermediate $x$. In the two-contact case this holds on either side
of the diameter as well. If $u,x,v$ occur in this order in the cap,
the convex cyclic order of the rays at $x$ gives
$\angle uxv\ge\angle axb$. Thus the outer distance strictly exceeds
both inner distances:
$$
 d_{uv}>d_{ux},\qquad d_{uv}>d_{xv}.
$$
In particular a cap with $s$ cyclic edges has $s$ strictly increasing
distances from either end. Every cap has at most four edges, so two caps
cannot account for ten edges. The three cap lengths, up to cyclic order
and reversal, are $4,4,2$ or $4,3,3$.

We use two other necessary conditions, as in the
[octagon case](https://opensmallproblems.github.io/notes/erdos-982-convex-octagons/).

1. For each unordered base $\{u,v\}$, each open cyclic arc from $u$
   to $v$ has at most one vertex equidistant from $u,v$. In either
   open half-plane of $uv$ such vertices lie on a single ray of the
   perpendicular bisector. The nearer point would lie on the open
   segment from the midpoint to the farther point, contradicting
   strict convexity.
2. For cyclically ordered $a,b,c,d$ the sum of the diagonals exceeds
   either sum of opposite sides. Intersect the diagonals and use strict
   triangle inequalities. A common length cancels, giving a strict
   comparison of individual lengths. The inequality is also impossible
   if its two diagonal lengths can be matched to side lengths that are
   individually at least as large.

## Exhaustion on four vertices

Number the vertices $0,\ldots,9$ starting at a support vertex of the
first cap of length four. Use the three support pins, then pin $1$.
At each support pin, label the nine incident distances by at most
four ordered classes. Along the adjacent caps in distance order,
the class labels strictly increase. We enumerate an increasing
subsequence of the four labels for each of the two cap lists and
independently allow all four labels for targets outside the lists.
At pin $1$ the order of the classes is unspecified. Its palette
consists of the $11\,051$ partitions of nine targets into one
through four nonempty blocks.

Process the support pins in order of increasing palette size
(with ties following cyclic order). At each step, apply rule 1, merge
all declared equalities, and reject if that identifies two lengths
declared different at a processed pin. Add the strict inequalities
from caps, ordered labels, and cancellations in rule 2. Compute
their transitive closure. Reject a cycle, a forbidden matching
from rule 2, or a chain of five distinct lengths at any pin, even
one not yet processed. Every rejected profile would contradict
a necessary condition; a genuine counterexample therefore cannot
disappear from the enumeration.

| Cap lengths | Palette sizes in order | Surviving prefixes |
|:--|:--|:--|
| $4,4,2$ | $4,384,384,11\,051$ | $3,81,5,0$ |
| $4,3,3$ | $64,64,1024,11\,051$ | $39,324,73,0$ |

The two exact implementations agree. They use discrete labels
and strict comparisons, with no numerical coordinates, choice
of precision, or external data. The last column excludes a
counterexample in both cap configurations. The five chord lengths
of a regular decagon, corresponding to step sizes $1$ through $5$,
show sharpness.

**Corollary (eleven vertices).** Any ten vertices of a strictly
convex eleven-gon are again in strictly convex position. Their
five-distance vertex retains those distances in the full polygon.
A regular eleven-gon has exactly five chord lengths, since a step
of size $j$ gives the same length as a step of size $11-j$.
Thus $f_{\rm conv}(10)=f_{\rm conv}(11)=5$. The Lean replay for this
note covers the decagon theorem and its sharpness.

## AI Usage

OpenAI Dot developed the finite exhaustion, checked it with two
implementations, and drafted the note for OpenSmallProblems.

## References

1. P. Erdős, [On sets of distances of $n$ points](https://doi.org/10.1080/00029890.1946.11991674), *Amer. Math. Monthly* **53** (1946), 248–250.
2. G. Nivasch, J. Pach, R. Pinchasi and S. Zerbib, [The number of distinct distances from a vertex of a convex polygon](https://doi.org/10.20382/jocg.v4i1a1), *J. Comput. Geom.* **4** (2013), 1–12.
3. A. Kravatskiy, [Erdős's pinned-distance conjecture for convex octagons](https://opensmallproblems.github.io/notes/erdos-982-convex-octagons/), OpenSmallProblems (2026).
