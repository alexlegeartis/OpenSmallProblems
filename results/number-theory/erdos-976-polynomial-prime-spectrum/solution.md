## Abstract

Let \(f\) be an irreducible integer polynomial of degree \(d\ge2\), with positive leading coefficient \(A\) and fixed divisor \(D=\gcd_{m\in\mathbb{Z}}|f(m)|\). Under the single-polynomial Bateman--Horn conjecture, the largest prime dividing \(\prod_{1\le m\le N}f(m)\), divided by \(N^d\), converges to \(A/D\). More generally, we obtain an explicit asymptotic for the number of distinct prime divisors above \(tN^d\), for each fixed \(t>0\). The coefficient is a finite sum indexed by the possible cofactors. A separation argument shows that repeated primes from different cofactors do not affect it.

## 1. Result

Erdős asked whether the largest prime factor \(F_f(N)\) of the polynomial product is at least of order \(N^d\) [1]. Bhalla [2] derives this order from prime values in multiplicative intervals, and hence from Bateman--Horn. Here we determine the exact leading constant under Bateman--Horn and count the distinct primes at that scale.

For each prime \(p\), put \(\rho_p=\#\{a\bmod p:f(a)\equiv0\bmod p\}\). Let \(\mu_p(e)\) be the fraction of residues modulo \(p^{e+1}\) on which \(v_p(f(a))=e\). For \(D\mid c\), put
\[
 B_c=\frac1d
 \prod_{p\nmid c}\frac{1-\rho_p/p}{1-1/p}
 \prod_{p\mid c}\frac{\mu_p(v_p(c))}{1-1/p}.
\]
The product over primes is taken in increasing order. For fixed \(t>0\), assuming single-polynomial Bateman--Horn [3], the number \(H_f(N,t)\) of distinct prime divisors of the product that are at least \(tN^d\) satisfies
\[
 \frac{\log N}{N}H_f(N,t)
 \longrightarrow
 \sum_{\substack{D\mid c\\ c<A/t}} B_c
       \left(1-\left(\frac{tc}{A}\right)^{1/d}\right).
 \tag{1}
\]
In particular, \(F_f(N)/N^d\to A/D\). Neither conclusion asserts an unconditional bound of order \(N^d\).

## 2. Proof

A prime \(p\ge tN^d\) must divide a value \(f(m)>0\) with \(m\gg_{f,t}N\). Indeed, the finitely many initial values do not contribute for large \(N\), and \(f(m)\ll_f m^d\). Its cofactor \(c=f(m)/p\) is at most \((A+O_f(N^{-1}))/t\). Since \(p>D\) for large \(N\), we have \(D\mid c\). If \(c=A/t\) is an integer, the asymptotic \(f(m)=Am^d+O_f(m^{d-1})\) restricts it to \(m=N-O_{f,t}(1)\). This boundary cofactor contributes only \(O_{f,t}(1)\).

Fix one of the remaining \(c\). Set \(M=\prod_{p\mid c}p^{v_p(c)+1}\). For each residue \(a\bmod M\) with \(c\mid f(a)\), the polynomial \(g_a(X)=f(a+MX)/c\) is integral and irreducible over \(\mathbb{Q}\). Integrality follows from \(c\mid f(a)\) and \(c\mid M\). At every prime \(p\mid c\), all nonconstant coefficients are divisible by \(p\). Thus these primes give no local obstruction exactly when \(v_p(f(a))=v_p(c)\) for each \(p\mid c\). Other classes can only produce the obstructing prime itself and do not contribute above \(tN^d\). At \(p\nmid c\), substitution by \(a+MX\) is a bijection modulo \(p\), so the number of roots is \(\rho_p<p\). The productive fraction of classes is \(\prod_{p\mid c}\mu_p(v_p(c))\) by the Chinese remainder theorem.

In a productive class, Bateman--Horn gives the product of local factors times \(X/(d\log X)\) prime values for \(1\le j\le X\). By eventual monotonicity and the expansion for \(f\), the threshold \(g_a(j)\ge tN^d\) cuts the original index range at \(m=(tc/A)^{1/d}N+O_{f,t}(1)\). Differencing two fixed-proportion endpoint asymptotics gives the coefficient in (1) for the count of occurrences with cofactor \(c\). Each such \(m\) supplies at most one prime above threshold, since \((tN^d)^2>\max_{m\le N}|f(m)|\) for large \(N\).

**Deduplication.** Within one cofactor, eventual monotonicity excludes repetitions. For fixed distinct \(c,e\), a repetition gives \(f(m)/c=f(n)/e\) with \(m,n\gg_{f,t}N\). If the coefficient of \(X^{d-1}\) is \(dA b\), then
\[
 f(x)^{1/d}=A^{1/d}(x+b)+O_f(x^{-1}).
\]
Thus \(m=\alpha n+(\alpha-1)b+O_{f,t}(N^{-1})\), with \(\alpha=(c/e)^{1/d}\ne1\). If \(\alpha\) is rational, the line has rational coefficients, so the error forces exact equality for all sufficiently large \(N\). A nonzero polynomial \(f(\alpha X+(\alpha-1)b)-(c/e)f(X)\) can vanish only finitely often. It is nonzero because, after centering at the fixed point \(-b\), an identity under dilation by \(\alpha\) would force \(f\) to be a pure power, contrary to irreducibility.

If \(\alpha\) is irrational, there is \(\kappa>0\) such that \(|\alpha-a/q|\ge\kappa q^{-d}\) for all rational \(a/q\) with \(q\ge1\): evaluate the integer polynomial \(eX^d-c\) at \(a/q\) and bound its derivative near \(\alpha\). Subtracting the approximate line equations at two different collisions shows
\[
 \frac{\kappa}{|n_1-n_2|^d}\le
 \left|\alpha-\frac{m_1-m_2}{n_1-n_2}\right|
 \ll_{f,t} \frac{1}{N|n_1-n_2|}.
\]
Their \(n\)-indices are separated by \(\gg_{f,t}N^{1/(d-1)}\). Hence there are \(O_{f,t}(1+N^{1-1/(d-1)})=o(N/\log N)\) collisions for each cofactor pair. This proves (1) for distinct primes.

Finally \(B_D>0\), since each valuation defining the fixed divisor is attained at some residue and the resulting prime-value polynomial is admissible. Equation (1) gives a prime above \(tN^d\) for every fixed \(t<A/D\) and all sufficiently large \(N\). The unconditional cofactor restriction gives \(\limsup F_f(N)/N^d\le A/D\), completing the proof.

## AI Usage

OpenAI Dot developed the cofactor count and deduplication argument, checked the local factors, and drafted the note as part of OpenSmallProblems.

## References

1. P. Erdős, Some recent advances and current problems in number theory, *Lectures on Modern Mathematics*, Vol. III, Wiley, 1965, p. 217. [Problem statement and references](https://www.erdosproblems.com/976).
2. A. Bhalla, *A conditional note on an Erdős problem on large prime factors of polynomial products*, 2026, Lemma 2.1 and Theorem 3.2. [Source record](https://erdosproblems.ai/wiki/research/leads/polynomial_product_prime_value_condition).
3. P. T. Bateman and R. A. Horn, A heuristic asymptotic formula concerning the distribution of prime numbers, *Math. Comp.* **16** (1962), 363--367. [DOI](https://doi.org/10.1090/S0025-5718-1962-0148632-7).
