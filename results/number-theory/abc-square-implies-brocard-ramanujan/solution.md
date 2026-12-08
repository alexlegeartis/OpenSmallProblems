# An explicit abc bound implies the Brocard–Ramanujan conjecture

Alexey Kravatskiy  
8 December 2026

**Abstract.** Brocard and Ramanujan asked for all integer solutions of $n!+1=m^2$. Browkin showed that its three known positive solutions are exhaustive if $c\le\operatorname{rad}(abc)^{1.8}$ holds for every positive coprime triple $a+b=c$. We obtain the same conclusion from the explicit square-exponent bound discussed by Granville and Tucker. Applying the bound to two consecutive factors of $n!/4$ gives $n<1024$, a range that can be checked directly with integer arithmetic.

## Theorem and proof

**Theorem.** Suppose that $c\le\operatorname{rad}(abc)^2$ whenever $a,b,c$ are pairwise coprime positive integers with $a+b=c$, where $\operatorname{rad}(x)$ is the product of the distinct prime divisors of $x$. Then the only solutions of $n!+1=m^2$ in integers $n\ge0,m\ge1$ are $(n,m)=(4,5),(5,11),(7,71)$.

This is the explicit square-exponent bound discussed by Granville and Tucker [4, p. 1227]. Overholt [5] had proved finiteness under a weak form of the Szpiro conjecture. Browkin [2, Theorem 6.1] derived the exact list under the explicit exponent $1.8$ using the triple $(1,n!,m^2)$. The proof below uses a different triple, whose radical consists only of primes at most $n$.

**Proof.** If $n\ge2$, then $m$ is odd. The positive integers $b=(m-1)/2$ and $c=(m+1)/2$ satisfy $1+b=c$, $\gcd(b,c)=1$, and $bc=n!/4$. Therefore
$$
 c\le\operatorname{rad}(bc)^2\le P(n)^2,
 \qquad P(n)=\prod_{p\le n}p.
$$

For completeness, $P(n)\le4^{n-1}$ for all integers $n\ge1$. Induct on $n$: the cases $n=1,2$ are immediate, and larger even integers add no prime. For $n=2r+1\ge3$, the primes $r+1<p\le2r+1$ divide $\binom{2r+1}{r}$. This coefficient is at most $4^r$ because the two central coefficients are equal and their sum is at most $2^{2r+1}$. Hence $P(2r+1)\le P(r+1)4^r\le4^{2r}$.

It follows that $c\le 16^n$. On the other hand, $c>\sqrt{n!}/2$. Since $\log(n!)\ge n(\log n-1)$, for $n\ge1024=2^{10}$,
$$
 \log\frac{\sqrt{n!}}{2\cdot16^n}
 \ge n\bigl(\tfrac12\log n-\tfrac12-4\log 2\bigr)-\log 2
 \ge n(\log 2-\tfrac12)-\log 2 >0.
$$
The last inequality uses $2/3<\log 2<1$, from strict convexity of $t\mapsto 1/t$ and integration over $[1,2]$. This contradicts $c\le16^n$, so $n<1024$.

For the finite range $0\le n<1024$, take the integer square root of $n!+1$ and square it back. The only equalities are $25,121,5041$, at $n=4,5,7$. The companion [verifier](verify.py) independently gives the same result by checking square residues modulo $1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093$. It tests the three surviving indices by direct substitution. This proves the theorem. $\square$

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. H. Brocard, “Question 166,” *Nouvelles Correspondances Mathématiques* **2** (1876), 287; [“Question 1532”](https://www.numdam.org/item/NAM_1885_3_4__391_0/), *Nouvelles Annales de Mathématiques*, 3rd series, **4** (1885), 391.
2. J. Browkin, [“A weak effective abc-conjecture”](https://doi.org/10.7169/facm/1229696557), *Funct. Approx. Comment. Math.* **39** (2008), 103–111.
3. H. M. Bui, K. Pratt, and A. Zaharescu, [“Power savings for counting solutions to polynomial-factorial equations”](https://doi.org/10.1016/j.aim.2023.109021), *Adv. Math.* **422** (2023), 109021.
4. A. Granville and T. J. Tucker, [“It’s As Easy As abc”](https://www.ams.org/notices/200210/fea-granville.pdf#page=4), *Notices Amer. Math. Soc.* **49** (2002), 1224–1231.
5. M. Overholt, [“The Diophantine equation $n!+1=m^2$”](https://doi.org/10.1112/blms/25.2.104), *Bull. London Math. Soc.* **25** (1993), 104.
6. S. Ramanujan, “Question 469,” *J. Indian Math. Soc.* **5** (1913), 59.

The 1876, 1885, and 1913 formulations are also discussed in [3, §1].
