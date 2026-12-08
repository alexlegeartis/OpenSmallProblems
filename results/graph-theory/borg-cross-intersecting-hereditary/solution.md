# Borg's sum and product conjectures for cross-intersecting families

## Abstract

For a finite hereditary family with $N$ members and largest star of size $s$, we prove that the maximum sum and product of the sizes of $k\ge2$ pairwise cross-intersecting subfamilies are $\max\{N,ks\}$ and $s^k$, respectively. This settles Borg's sum and product conjectures. The key bound controls the two family sizes jointly: we compress a Walsh projection to the hereditary family and bound both the trace and the squared trace of the compression.

## Theorem

Let $\mathcal H\subseteq 2^{[n]}$ be hereditary, meaning that it contains every subset of every member. Suppose it contains a nonempty set. Write $N=|\mathcal H|$ and let $s$ be the largest size of a star $\{X\in\mathcal H:i\in X\}$. The families $\mathcal A_1,\ldots,\mathcal A_k\subseteq\mathcal H$ are *pairwise cross-intersecting* if every set in $\mathcal A_i$ meets every set in $\mathcal A_j$ whenever $i\ne j$.

**Theorem.** For every $k\ge2$,
$$
\sum_{i=1}^k|\mathcal A_i|\le\max\{N,ks\},
\qquad
\prod_{i=1}^k|\mathcal A_i|\le s^k.
$$
Both bounds are attained. Repeating a largest star gives the product maximum and the sum $ks$; putting all of $\mathcal H$ in one family and leaving the others empty gives the sum $N$. This proves Borg's Conjectures 3.2 and 3.5, and hence Conjecture 3.1 [1]. Our proof adapts the Fourier-projection method of Ellis, Filmus and Friedgut [2] for Chvátal's conjecture, previously proved by Chang, Liu and Liu [3]. Here the ordinary trace constrains the eigenvalues not fixed by the two families.

## A two-family inequality

If $\mathcal A,\mathcal B\subseteq\mathcal H$ are cross-intersecting, write $a=|\mathcal A|$ and $b=|\mathcal B|$. We prove
$$
(N-s)\sqrt{ab}\le s\sqrt{(N-a)(N-b)}. \tag{1}
$$
It is immediate if $ab=0$. Assume $a,b>0$. Let $U$ be the upward closure of $\mathcal A$ in $2^{[n]}$, and put $u=|U|/2^n$. Because every $A\in\mathcal A$ is nonempty, $0<u<1$.

Index coordinates and Walsh characters by subsets of $[n]$, with $\chi_T(X)=(-1)^{|T\cap X|}$. Let $P$ be the orthogonal projection that keeps the Walsh characters indexed by $U$, and let $Q$ be its principal submatrix on $\mathcal H$. Every diagonal entry of $Q$ is $u$; for $X\ne Y$, the $(X,Y)$ entry equals $\widehat{1_U}(X\triangle Y)$, where $\widehat{1_U}$ denotes the Walsh coefficient with uniform normalization. For each nonempty $D$, the involution $X\mapsto X\triangle D$ pairs the sets $X\in\mathcal H$ with $X\triangle D\in\mathcal H$. Exactly one set per pair contains any fixed $i\in D$, so there are at most $2s$ such sets. With $Q_0=Q-uI$, Parseval gives
$$
\operatorname{tr}Q_0=0,\qquad
\operatorname{tr}(Q_0^2)\le 2s\sum_{D\ne\varnothing}\widehat{1_U}(D)^2
=2su(1-u). \tag{2}
$$

For $A\in\mathcal A$, the vector $X\mapsto (-1)^{|X|}1_{\{X\subseteq A\}}$ has Walsh support only on supersets of $A$, by summing its character coefficients over the subcube $2^A$. For $B\in\mathcal B$, the vector $X\mapsto 1_{\{X\subseteq B\}}$ has Walsh support only on sets disjoint from $B$, all outside $U$ by cross-intersection. Both types of vector are supported on $\mathcal H$ by heredity. Their restrictions therefore give eigenvectors of $Q$ with eigenvalues $1$ and $0$, respectively. Each list is linearly independent: in any nonzero relation evaluate at an inclusion-maximal set whose coefficient is nonzero.

Thus $Q_0$ has eigenvalue $1-u$ at least $a$ times and $-u$ at least $b$ times. Put $m=N-a-b\ge0$. If $m=0$, trace zero gives $u=a/N$ and $\operatorname{tr}(Q_0^2)=Nu(1-u)$, so (2) gives $2s\ge N$. Deleting the star coordinate within $\mathcal H$ gives $s\le N/2$, so $2s=N$ and (1) holds.

If $m>0$, the other $m$ eigenvalues sum to $bu-a(1-u)$. Cauchy–Schwarz bounds their squared sum from below by $(bu-a(1-u))^2/m$. Add the contributions of the first $a+b$ eigenvalues, use (2), and divide by $u(1-u)$. Writing $z=u/(1-u)$ gives
$$
2s\ \ge\ \frac{a(N-b)/z+b(N-a)z-2ab}{m}
\ \ge\ \frac{2\sqrt{ab(N-a)(N-b)}-2ab}{m}.
$$
The second step is AM–GM. Since $(N-a)(N-b)-ab=Nm$, the last bound is
$$
\frac{2N\sqrt{ab}}{\sqrt{(N-a)(N-b)}+\sqrt{ab}}.
$$
Rearranging proves (1).

## Product and sum

**Product.** Since $(N-a)(N-b)\le(N-\sqrt{ab})^2$, (1) implies $\sqrt{ab}\le s$. Multiplying this result over the unordered pairs of families and taking the $(k-1)$-st root gives the product bound.

**Sum.** For any intersecting $\mathcal B\subseteq\mathcal H$, put $b=|\mathcal B|$ and let $c$ count the members of $\mathcal H$ disjoint from at least one member of $\mathcal B$. We claim $c\ge (N/s-1)b$. The claim is trivial for $b=0$; otherwise $c>0$ because $\varnothing\in\mathcal H$. Applying the product bound to $(\mathcal B,\mathcal B)$ gives $b\le s$, which proves the claim if $c\ge N-s$. For $c<N-s$, set $r=s/(N-s)\le1$ and apply (1) with $\mathcal A$ the family of all members of $\mathcal H$ meeting every member of $\mathcal B$, so $a=N-c$. Squaring and rearranging gives
$$
\frac bc\le\frac{r^2N}{N-(1-r^2)c}\le r,
$$
where the denominator is at least $N-(1-r^2)(N-s)=rN$. This proves the claim.

Finally, let $\mathcal B$ be the members of $\bigcup_i\mathcal A_i$ that meet every member of that union. It is intersecting. Each member of the union outside $\mathcal B$ occurs in at most one of the families: if a set occurred in two, cross-intersection would make it meet every member of the union. Also, no member of the union is among the $c$ sets disjoint from some member of $\mathcal B$. Hence
$$
\sum_i|\mathcal A_i|\le N-c+(k-1)b\le N+(k-N/s)b.
$$
For $k\le N/s$ the latter is at most $N$; otherwise $b\le s$ bounds it by $ks$.

## AI Usage

OpenAI’s Dot identified the question in the literature, developed and checked the proof, and prepared this note. Alexey Kravatskiy directs the project and curates its results.

## References

1. P. Borg, *Cross-intersecting sub-families of hereditary families*, Journal of Combinatorial Theory, Series A **119** (2012), 871–881, Conjectures 3.2 and 3.5. [DOI](https://doi.org/10.1016/j.jcta.2011.12.002); [Author’s manuscript](https://staff.um.edu.mt/peter.borg/publications/x-int%20fam%20her_final.pdf#page=4).
2. D. Ellis, Y. Filmus and E. Friedgut, *Chvátal's conjecture: a proof from The Book* (2026). [arXiv:2609.28404v3](https://arxiv.org/abs/2609.28404v3).
3. F. Chang, H. Liu and M. Liu, *A proof of Chvátal's conjecture via a sharp correlation inequality* (2026). [arXiv:2609.19123](https://arxiv.org/abs/2609.19123).
