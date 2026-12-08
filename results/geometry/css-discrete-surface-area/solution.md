# Covering radii of non-hollow simplices and a counterexample to an equality conjecture

**Alexey Kravatskiy · 8 December 2026**

## Abstract

We prove the discrete surface-area conjecture of Codenotti, Santos and Schymura for simplices with rational vertex directions, in every dimension. Separately, we construct a lattice 12-simplex of covering radius 6 that is not a direct sum of translated standard terminal simplices. Thus the numerical upper bound in their Conjecture A holds, but its proposed equality classification fails.

## The discrete surface-area bound

For a full-rank lattice $\Lambda\subset\mathbb{R}^d$, let $\mu(K,\Lambda)=\inf\{\lambda\ge0:\lambda K+\Lambda=\mathbb{R}^d\}$. For a simplex $S$ with $0$ in its interior and with rational vertex directions relative to $\Lambda$, let $\ell_i$ be the length of the chord through the $i$th vertex and the origin, in units of the primitive lattice vector along that chord. Write $\operatorname{Surf}_\Lambda S=\sum_i\operatorname{Vol}_{\pi_i(\Lambda)}(\pi_i S)$, where $\pi_i$ projects along the $i$th ray and volumes are normalized so that a unimodular simplex has volume one. The equality of the two bounds below is the volume–chord identity of \[1, Lemma 4.1\].

**Theorem 1**. *For every such simplex, 

$$
\mu(S,\Lambda)\ \le\ \frac12\sum_{i=0}^{d}\frac1{\ell_i}
   \ =\ \frac12\,\frac{\operatorname{Surf}_\Lambda S}{\operatorname{Vol}_\Lambda S}.
$$

*

*Proof.* Write the vertices as $\omega_i p_i$, where $p_i\in\Lambda$ is primitive and $\omega_i>0$. Set $c_i=\omega_i^{-1}$ and choose positive integers $\alpha_i$ such that $\sum_i\alpha_i p_i=0$. This is possible since the $p_i$ span $\mathbb{R}^d$, have a rational one-dimensional space of relations and admit a relation with all coefficients positive. Let $D=\sum_i c_i\alpha_i$.

For any $x\in\mathbb{R}^d$ choose real $a_i$ with $x=\sum_i a_i p_i$ and put 

$$
F(t)=\sum_{i=0}^{d}c_i\{a_i+\alpha_i t\},\qquad
 \{u\}=u-\lfloor u\rfloor.
$$

 For every $t$, subtracting the lattice point $\sum_i\lfloor a_i+\alpha_i t\rfloor p_i$ from $x$ gives a nonnegative combination of the vertices whose coefficients sum to $F(t)$. Thus $x\in F(t)S+\Lambda$.

Put $b_i=\{a_i\}$. For $1\le k\le\alpha_i$, let $t_{i,k}=(k-b_i)/\alpha_i$ be the jumps of the $i$th term in $(0,1]$. At any $t$ in that interval, the number of its jumps up to and including $t$ is $\lfloor b_i+\alpha_i t\rfloor$. In particular, the $i$th term vanishes at each $t_{i,k}$.

For $i\ne j$, set $R_{ij}=\sum_{k=1}^{\alpha_i}\{b_j+\alpha_j t_{i,k}\}$. In $R_{ij}+R_{ji}$, the sum before subtracting the floors is 

$$
\sum_{k=1}^{\alpha_i}(b_j+\alpha_j t_{i,k})
 +\sum_{k=1}^{\alpha_j}(b_i+\alpha_i t_{j,k})
 =\alpha_i\alpha_j+\frac{\alpha_i+\alpha_j}{2}.
$$

 The sum of the floors counts each pair of an $i$-jump and a $j$-jump at least once: one jump occurs no later than the other, and ties are counted twice. Hence $R_{ij}+R_{ji}\le(\alpha_i+\alpha_j)/2$. Weighting each sample at $t_{i,k}$ by $c_i$ now gives 

$$
\min_t F(t)\le
 \frac{1}{D}\sum_i c_i\sum_{k=1}^{\alpha_i}F(t_{i,k})
 \le\frac{1}{2D}\sum_{i<j}c_i c_j(\alpha_i+\alpha_j)
 =\frac12\sum_i c_i-\frac{1}{2D}\sum_i\alpha_i c_i^2.
$$

 The barycentric coordinate of $0$ at the $i$th vertex is $b_i=\alpha_i c_i/D$. The opposite endpoint of its chord is $-b_i\omega_i p_i/(1-b_i)$, giving $\ell_i=\omega_i/(1-b_i)$. The last displayed bound is consequently $\tfrac12\sum_i\ell_i^{-1}$. This works for every $x$, and $F(t)S$ lies in that fixed dilate because $0\in S$. No assumption that the rays generate all of $\Lambda$ is needed. ◻

**Corollary 2**. *Every non-hollow $d$-dimensional lattice polytope has covering radius at most $d/2$. For $T_n=\operatorname{conv}(-\mathbf{1}_n,e_1,\ldots,e_n)$ its $j$th covering minimum is $\mu_j(T_n,\mathbb{Z}^n)=j/2$ for $1\le j\le n$.*

The first conclusion follows by \[1, Corollary 4.3\]. In the simplex case with an interior lattice point at $0$, it is immediate from $\omega_i\ge1$ and $\sum_i(1-b_i)=d$. In general, choose a simplex spanned by a minimal subset of the vertices containing $0$ in its relative interior (after translating an interior lattice point to $0$). If its dimension is $k<d$, project the polytope along the span of this simplex to the quotient lattice, where the origin is again interior. By induction the quotient costs at most $(d-k)/2$ in covering scale; an additional $k/2$ from the simplex covers the residual along the span. The scales add by convexity, as in \[1, Lemma 2.1\]. The second conclusion is the implication of \[1, Theorem 1.2\] and proves \[2, Remark 4.10\]. Here $\mu_j$ is the least scale for which every affine subspace of codimension $j$ meets the lattice translates of the dilated body. A public Lean proof by `@pmaster` \[3\] also establishes the numerical bound $d/2$ for non-hollow lattice polytopes. Its stated theorem does not include the discrete surface-area bound or an equality characterization.

## Equality without a sum of standard simplices

**Theorem 3**. *Let $\alpha=(1,5,5,3,3,3,3,2,1,1,1,1,1)$, indexed by $0,\ldots,12$. Set $p_j=e_j$ for $1\le j\le12$, $p_0=-(\alpha_1,\ldots,\alpha_{12})$, and $P=\operatorname{conv}(p_0,p_1,\ldots,p_{12})$. Then $\mu(P,\mathbb{Z}^{12})=6$. Yet $P$ is not obtainable by direct sums and lattice translations of standard terminal simplices.*

*Proof.* The rays are primitive and $\sum_i\alpha_i p_i=0$. Use the residue classes $r_i\bmod m_i$ in the following table, with the class $25\bmod30$ assigned to index $0$ and the others in the displayed order. 

$$
\begin{array}{c|l}
 m&r\\\hline
 6&2,4\\
 10&1,3,7,9\\
 15&0\\
 30&5,6,12,18,24,25
 \end{array}
$$

 These classes partition $\mathbb{Z}$ (check the residues modulo $30$), and $\alpha_i=30/m_i$. We take them from Schnabel \[4, Example 3.1\]. Put $a_i=-r_i/m_i$ and $x=\sum_i a_i p_i$. In the notation of the first proof, all weights $c_i$ are $1$. A jump of the $i$th term occurs at $t=k/30$ exactly when $k\equiv r_i\bmod m_i$. Thus $F$ has a unit jump at each of the $30$ equally spaced times and has slope $30$ in between, so all its post-jump values are equal. There are no ties, so every pairwise inequality in the first proof is an equality. The weighted average of the post-jump values is therefore $(13-1)/2=6$, as is their common value.

To see this is a lower bound for the scale covering $x$, suppose $x-z\in\lambda P$ with $z\in\mathbb{Z}^{12}$. Write $z=\sum_i u_i p_i$ with $u_i\in\mathbb{Z}$ and $x-z=\sum_i h_i p_i$ with $h_i\ge0$ and $\sum_i h_i=\lambda$. The only relation among the $p_i$ is the line spanned by $\alpha$, so $h_i=a_i-u_i+\alpha_i t$ for some $t$. In particular $h_i\ge\{a_i+\alpha_i t\}$ and $\lambda\ge F(t)\ge6$. The preceding corollary supplies the matching upper bound.

It remains to rule out the prescribed equality family. For any $y\in P\cap\mathbb{Z}^{12}$, its barycentric coordinate at $p_0$ is $s/30$ for an integer $s$ with $0\le s\le30$, since this coordinate is $(1-\sum_{j=1}^{12}y_j)/30$. The other coordinates satisfy $b_i=y_i+s\alpha_i/30$ for $i\ge1$. The cases $s=0,30$ give only vertices. If $6\le s<30$, the six coordinates with $\alpha_i=1$ already sum to at least $6s/30>1$. If $1\le s\le5$, every $s\alpha_i/30$ is strictly between $0$ and $1$, and gives a lower bound on the respective barycentric coordinate. Their sum is $s$. This permits only $s=1$, where every coordinate equals $\alpha_i/30$ and $y=0$. Thus $0$ is the only lattice point of $P$ other than its vertices.

Every positive-dimensional polytope built from standard terminal simplices by direct sums and lattice translations retains a nonvertex lattice point: the interior lattice point of any simplex leaf lies in an open segment, and that segment persists. In a final nontrivial direct sum (translate $P$ back if needed), the two factors lie in complementary subspaces and meet at the origin. Their nonvertex lattice points must agree, because $P$ has only one, so both factors have their origin as a nonvertex. Every vertex of either factor then survives as a vertex of the sum. Indeed, its projection onto its factor is a nonzero extreme point, and the fiber over it is a singleton. The sum has at least $(\dim P)+2$ vertices, contrary to $P$ being a simplex. A single standard terminal simplex also cannot give $P$: its sole nonvertex lattice point has all barycentric coordinates equal, whereas the coordinates here are $\alpha_i/30$. ◻

## AI Usage

This note is part of OpenSmallProblems. OpenAI’s Dot identified the covering-radius questions in the literature, developed and checked the arguments, and helped prepare the manuscript. Alexey Kravatskiy directs the project and curates its results.

## References

1. G. Codenotti, F. Santos, and M. Schymura, [*The covering radius and a discrete surface area for non-hollow simplices*](https://doi.org/10.1007/s00454-021-00330-3), Discrete & Computational Geometry **67** (2022), 65–111. [Preprint](https://arxiv.org/abs/1903.02866) (2019).
2. B. González Merino and M. Schymura, [*On densities of lattice arrangements intersecting every i-dimensional affine subspace*](https://doi.org/10.1007/s00454-017-9911-x), Discrete & Computational Geometry **58** (2017), 663–685.
3. @pmaster, [*Lean proof of the numerical covering-radius bound*](https://lefttosolve.com/p/arxiv-1903.02866), Left to Solve, 2 December 2026. [Lean source](https://github.com/lefttosolve2/open-math-agents/pull/128946).
4. O. Schnabel, [*On the reducibility of exact covering systems*](https://arxiv.org/abs/1402.3957), Integers **15** (2015), A34.
