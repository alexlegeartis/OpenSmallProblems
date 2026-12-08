# Largest Sumsets of Primitive Roots under the Paley Conjecture

Alexey Kravatskiy · 8 December 2026

Let $P_p\subset\mathbb F_p$ be the set of primitive roots for an odd prime $p$, and let $\alpha=\varphi(p-1)/(p-1)$. Dartyge and Sárközy asked whether $P_p$ is additively indecomposable for sufficiently large $p$ [1]. We prove a sharper conditional bound for all sumsets contained in $P_p$, not just those equal to it. The antecedent is the double-character-sum Paley conjecture for all odd primes, in its quadratic-character case [2, Conjecture 1]. It is not merely a clique-number conjecture for the undirected Paley graphs.

**Theorem.** Suppose the Paley bound holds at one fixed cutoff $0<\varepsilon<1/2$: there is $\delta>0$ such that for all sufficiently large odd primes $p$ and all $A,B\subset\mathbb F_p$ of sizes exceeding $p^\varepsilon$,
$$
\left|\sum_{a\in A,b\in B}\chi_2(a+b)\right|\le p^{-\delta}|A||B|,
$$
where $\chi_2$ is the Legendre symbol extended by $\chi_2(0)=0$. Let $M(p)$ denote the largest cardinality of a sumset $A+B\subseteq P_p$ with $|A|,|B|\ge2$. Then
$$
M(p)=(2\alpha^2-\alpha^3)p+O\!\left(\sqrt p\,2^{3\omega(p-1)}\right).
$$
Every maximizing pair has a two-element summand for all sufficiently large $p$. In particular, $M(p)/|P_p|=2\alpha-\alpha^2+o(1)\le3/4+o(1)$, which implies the Dartyge–Sárközy conjecture.

## Proof

Put $W=2^{\omega(p-1)}$. For $r$ distinct shifts in $T\subset\mathbb F_p$, let $N_P(T)$ count the $x$ for which all $x+t$ are primitive roots, and $N_-(T)$ count the $x$ for which all $x+t$ are quadratic nonresidues. Uniformly in these shifts,
$$
N_P(T)=p\alpha^r+O(r\sqrt p\,W^r),\qquad
N_-(T)=p\,2^{-r}+O(r\sqrt p).
\tag{1}
$$
For the first estimate, expand the primitive-root indicator in multiplicative characters [3, Lemma 2.1]:
$$
1_{P_p}(x)=\alpha\sum_{d\mid p-1}\frac{\mu(d)}{\varphi(d)}
  \sum_{\mathrm{ord}\,\psi=d}\psi(x).
$$
All characters, including the principal character, are extended by zero at $0$. The sum of the absolute coefficients is $\alpha W$. After omitting the possible $r$ zeros of the shifted arguments, every term but the all-principal one is a complete character sum on a product of distinct linear factors with exponents in $\{0,\ldots,p-2\}$, using a generator of the character group. A nonzero exponent means this polynomial is not a $(p-1)$st power. The Weil bound in terms of the number of distinct roots, together with the excluded inputs, gives $O(r\sqrt p)$ per term [3, Lemma 2.3]. The main term is $\alpha^r(p-r)$. For the second estimate, use the same argument with $(1-\chi_2(x))/2$ away from $0$, whose coefficients have absolute sum $1$. We will use $\alpha\gg1/\log\log p$ and $\omega(p-1)=O(\log p/\log\log p)$.

Let $A+B\subseteq P_p$, with $2\le m=|A|\le |B|$. Since every primitive root is a nonresidue, the double sum is exactly $-|A||B|$. Thus Paley gives $m\le p^\varepsilon$. For an unconditional upper bound on $|A+B|$ at smaller $m$, replace $B$ by
$$
B_*=\{x:x+A\subseteq P_p\}.
$$
If $m=2$, translate the summands oppositely to take $A=\{0,d\}$ with $d\ne0$. The maximal sumset is the union of $P_p\cap(P_p-d)$ and $P_p\cap(P_p+d)$. Each set imposes two distinct shifts, and the intersection imposes three distinct shifts since $p$ is odd. By (1) its size is
$$
p(2\alpha^2-\alpha^3)+O(\sqrt p\,W^3).
\tag{2}
$$
The same estimate (1) with two shifts gives $|B_*|\ge2$ for large $p$, so (2) also gives an admissible lower bound for every nonzero $d$.

Set $L=\lceil10\log_2(\log\log p)\rceil$ and $R=\lceil(\log_2 p)/2\rceil$. If $3\le m<L$, the errors in (1), even after multiplying by $m$, are $p^{1/2+o(1)}=o(p\alpha^2)$ uniformly because $W^L=p^{o(1)}$.
For $m\ge4$, the union of the $m$ translates of $B_*$ has size at most $m p\alpha^m+o(p\alpha^2)\le4p\alpha^4+o(p\alpha^2)$. For $m=3$, subtract the overlap of any two of the three translates. Their two collections of shift conditions share the zero shift, so the intersection imposes at most five distinct shifts. By (1) this overlap has size at least $p\alpha^5-o(p\alpha^2)$. Thus in this case the union has size at most $p(3\alpha^3-\alpha^5)+o(p\alpha^2)$. Both estimates are separated from (2) by a positive multiple of $p\alpha^2$: for $0<\alpha\le 1/2$,
$$
2-\alpha-4\alpha^2\ge1/2,\qquad
2-4\alpha+\alpha^3\ge1/8.
$$

Finally suppose $L\le m\le p^\varepsilon$. If $m\le R$, apply the second estimate in (1) to all $m$ shifts. The bound $m|B|\le pL2^{-L}+O(R^2\sqrt p)$ is $o(p\alpha^2)$. If $m>R$, use any $R$ of the shifts in (1), giving $|B|=O(R\sqrt p)$. Then $m|B|=O(p^{\varepsilon+1/2}R)=o(p\alpha^2)$. These estimates exhaust all possibilities under Paley. The maximizing smaller summand therefore has size two and (2) proves the theorem. ∎

Without Paley, the proof still gives the same stability and sharp maximum on the range $\min(|A|,|B|)\le p^{1/2-\eta}$ for each fixed $0<\eta<1/2$. For the full equality problem, Dartyge and Sárközy already showed that any factorization has both sizes $p^{1/2+o(1)}$; plugging this into Paley yields the conditional indecomposability directly. The quantitative bound and two-point extremizer above use containment instead of equality and do not follow from that cardinality theorem. This is distinct from the ordinary Sárközy conjecture about the set of nonzero squares, now proved by Kalmynin [4].

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. C. Dartyge and A. Sárközy, [On additive decompositions of the set of primitive roots modulo $p$](https://link.springer.com/article/10.1007/s00605-011-0360-y), *Monatsh. Math.* **169** (2013), 317–328; published online 25 November 2011.
2. A. M. Güloğlu and M. R. Murty, [The Paley graph conjecture and Diophantine $m$-tuples](https://repository.bilkent.edu.tr/server/api/core/bitstreams/22057ab0-3a1d-4e52-be40-b4a7b25798c0/content#page=3), *J. Combin. Theory Ser. A* **170** (2020), 105155, Conjecture 1. [DOI: 10.1016/j.jcta.2019.105155](https://doi.org/10.1016/j.jcta.2019.105155).
3. H.-L. Wu and Y.-F. She, [On additive decompositions of primitive elements in finite fields](https://arxiv.org/pdf/2202.05021v3#page=3), *Int. J. Number Theory* **20** (2024), 603–613. [DOI: 10.1142/S1793042124500313](https://doi.org/10.1142/S1793042124500313).
4. A. Kalmynin, [On additive irreducibility of multiplicative subgroups](https://arxiv.org/abs/2504.10202), arXiv:2504.10202 (2025).
