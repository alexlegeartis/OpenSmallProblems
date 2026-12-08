# Covering a disk with disks of prescribed radii

**Alexey Kravatskiy · 8 December 2026**

## Question and result

How much total area guarantees that a family of disks of prescribed radii can be translated to cover a unit disk? The critical ratio \(\rho\) is at least \(9/4\): three disks of equal radius \(r<\sqrt3/2\) each cover at most \(2\arcsin r<2\pi/3\) radians of the unit circumference. Indeed a center at distance \(d>0\) from the origin can cover only directions with cosine at least \((1+d^2-r^2)/(2d)\ge\sqrt{1-r^2}\). Füredi conjectured that this obstruction is sharp, as reported at his 2006 Snowbird talk and recorded in Dumitrescu and Jiang [1, §2.1.3 and ref. 4]. Their 2010 upper bound was \(2.97\) [1, Theorem 2].

**Theorem.** Every finite or countable family of closed disks of total area at least \((49/20)\pi\) can be translated to cover the closed unit disk. In the countable case, a finite subfamily suffices. Thus
\[
\frac94\le \rho\le \frac{49}{20}=2.45.
\]
This is an upper-bound improvement, not a proof of the conjectured \(9/4\) threshold. The result is for an offline covering, with no upper bound on the number of disks and no restriction on the radii. Disks may protrude beyond the unit disk.

## Rectangle budgets

Use weight \(W=\sum_i r_i^2\), so actual area is \(\pi W\). Let \(w\ge h>0\) be sides of a rectangle and \(x\) an upper bound for the largest available radius. Any one of the following weight budgets suffices for covering it:

1. \([w(h+y)+h\min(h,y)]/2\), where \(y=(99/70)x\). Each radius-\(r_i\) disk contains an axis-aligned square of side \(\sqrt2r_i\). Apply Januszewski's rectangle bound, as quoted in [1, Lemma 1], using the upper bound \(y\) on the largest square side.
2. \((w^2+2h^2)/4\) if \(24w\ge25h\), and otherwise \(195w^2/256\). These follow from [2, Theorem 3.1]: \(25/24\) exceeds its aspect-ratio transition; in the near-square case cover the enclosing \(w\)-square.
3. \((195/256)t\max(w,t)\), where \(t=\max(h,(27/25)x)\). Enlarge the rectangle to \(t\times\max(w,t)\) and use [2, Lemma 3.3] at its normalized endpoint \(\hat\sigma=195\sqrt{5257}/16384>(25/27)^2\).
4. \((61/100)t\max(w,t)\), where \(t=\max(h,(8/3)x)\). Use the same padding with [2, Lemma 3.4], whose largest radius may be at most \(3/8\) of the shorter side.

Let \(B(w,h,x)\) be the minimum of these four budgets, interchanging \(w,h\) first if necessary. The tests apply to a finite family, and disks not used by a construction may be ignored.

## Two constructions

If a given radius is at least one, center its disk at the origin. Otherwise sort the radii \(1>r_1\ge r_2\ge\cdots\ge0\), adding zeros for missing indices in the formulas.

### Opposite caps, with optional shaving

Define \(u_i=\sqrt{1-r_i^2}\) and \(c_{ij}=u_i u_j-r_i r_j\). One disk of radius \(r_i\) covers the unit-disk cap \(Y\ge u_i\) using its diameter as the cut chord. Two disks of radii \(r_i,r_j\) cover the cap \(Y\ge c_{ij}\) [1, Lemma 2]. To see the latter, split the desired outer arc at a point \(s\) into successive arcs of lengths \(2\arcsin r_i,2\arcsin r_j\) with outer endpoints \(p,q\). The disks on diameters \(ps,sq\) respectively contain those arcs. The foot of \(s\) on the chord \(pq\) is on the segment (the two base angles are at most \(\pi/2\)) and belongs to both disks. Joining that foot to \(s\) splits the cap into the two pieces contained in the respective disks by convexity. This works also if the full cap is larger than a semicircle. Zero radius only gives a degenerate arc; with no disk a putative cap at height \(1\) can be left to the closed residual rectangle.

For \(j=0,1,2,3,4\), place the first \(j\) disks in a top and a bottom cap using these choices:
\[
(a_j,b_j)=(1,1),\;(u_1,1),\;(c_{12},1),\;(c_{12},u_3),\;(c_{12},c_{34}).
\]
The cut coordinates are \(Y=a_j\) and \(Y=-b_j\). If \(a_j+b_j\le0\) the caps cover the disk. Otherwise the residual \(D\cap\{-b_j\le Y\le a_j\}\) has an enclosing rectangle of height \(h=a_j+b_j\) and width
\[
w=2\sqrt{1-\max(0,-a_j,-b_j)^2}.
\]
If just one cap crosses the equator, the entire leftover strip lies on the other side, which gives the reduced width. Paying \(S_j=\sum_{i\le j}r_i^2\) for the caps leaves enough weight for the rectangle whenever the total available weight is at least \(S_j+B(w,h,r_{j+1})\). Alternatively, if \(2r_{j+1}\ge h\), the next disk can cover a full-height slice of width
\[
\ell=\sqrt{4r_{j+1}^2-h^2}.
\]
If \(\ell\ge w\), it finishes the cover. Otherwise cover the complementary rectangle with the remaining disks, using budget \(S_j+r_{j+1}^2+B(w-\ell,h,r_{j+2})\). Here the next disk is charged once and excluded from the remaining family.

### Central disk and an annulus

Place the largest disk centrally. Partition the annulus \(r_1\le |z|\le1\) into eight equal angular sectors. In coordinates aligned with each sector's bisector it lies in the rectangle
\[
r_1\cos(\pi/8)\le X\le1,\qquad |Y|\le\sin(\pi/8).
\]
Use \(\cos(\pi/8)\ge12/13\), \(2\sin(\pi/8)\le23/30\), and enlarge both sides to be at least \((8/3)r_2\). Thus eight rectangles of dimensions
\[
w=\max(23/30,(8/3)r_2),\qquad h=\max(1-(12/13)r_1,(8/3)r_2)
\]
suffice. Each takes weight \((61/100)wh\) by [2, Lemma 3.4]. Greedily allocate the remaining disks to the first seven rectangles, stopping each group when its weight first reaches the budget. Each overshoot is less than \(r_2^2\); the eighth rectangle gets the remainder. The sufficient total weight is
\[
r_1^2+8(61/100)wh+7r_2^2.
\]

## Exact certificate covering the continuum

The checker uses only \(r_1,\ldots,r_4\). After four cap disks are used it bounds all remaining radii by \(r_4\); shaving is tested only when the shaved disk has index at most four. The initial box is \([0,1]^4\), restricted to nonincreasing radii. Endpoints are represented as integers divided by \(N=2^{24}\). In each box tighten the endpoints using the order constraint, then try the constructions above. If none certifies the whole box, bisect a longest side at an integer grid point. The two closed child boxes cover their parent.

For a box with lower endpoints \(L_i/N\) and upper endpoints \(U_i/N\), evaluate the decreasing cap heights at the lower endpoints, rounding square roots and the pair formula upwards. If the resulting signed cuts are \(a,b\) in these upper bounds, the residual is contained in \(-b\le Y\le a\); hence both the height and the computed clipped width are upper bounds. Evaluate disk charges and unused radius bounds at upper endpoints. For a shave, evaluate its width with the lower radius and the upper height, and round down. Evaluate each rectangle criterion for the resulting enclosing rectangle, not by assuming the aspect-ratio branches of a formula are preserved under rounding. The rational inequalities for the constants and every budget comparison are checked by integer arithmetic.

The replay processes 57,723 boxes and closes 28,862 leaves at depth at most 37:

| Certified construction | Leaves |
|---|---:|
| Caps alone | 47 |
| Caps followed by a residual rectangle, after \(j=0,2,3,4\) disks | 312; 2,630; 1,126; 12,646 |
| Caps followed by a shave and a residual rectangle, after \(j=2,3\) disks | 2,315; 8,827 |
| Caps and a shave, without a remaining rectangle | 3 |
| Central disk and eight sector rectangles | 956 |

The largest paid budget over all accepted boxes is \(689613632695189/281474976710656<49/20\). The two direct-coverage branches need no tail weight. This proves the theorem for finite families, and the positive budget slack means a countable family with total weight at least \(49/20\) has a finite subfamily exceeding that largest paid budget. No limiting placement is needed.

## References

1. A. Dumitrescu and M. Jiang, [*Covering a disk by disks*](https://emis.de/ft/11182), Beiträge zur Algebra und Geometrie **51** (2010), 91–109. See Theorems 1–2, Lemmas 1–2, and §2.1.3 for the conjecture attributed to Z. Füredi's 2006 talk.
2. S. P. Fekete, U. Gupta, P. Keldenich, C. Scheffer, and S. Shah, [*Worst-Case Optimal Covering of Rectangles by Disks*](https://doi.org/10.1007/s00454-023-00582-1), Discrete & Computational Geometry **72** (2024), 1232–1283. See Theorem 3.1 and Lemmas 3.3–3.4.

## AI Usage

OpenAI Dot contributed to the geometric construction, exact integer checker, and drafting. Alexey Kravatskiy directed and curated the work.

