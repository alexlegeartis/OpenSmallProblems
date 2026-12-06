# Sun’s prime–pronic conjecture implies MacHale’s odd-order class spectrum

**Alexey Kravatskiy · December 2026**

Sun's Conjecture 3.4(i), documented in 2008, implies MacHale's 2022 Kourovka Notebook Problem 20.51: every odd integer greater than three is the number of conjugacy classes of some finite nonabelian group of odd order. In fact, the group may be chosen to have prime cyclic kernel and cyclic complement. This is a conditional implication, not an unconditional solution to either conjecture.

## The arithmetic hypothesis.

Sun [Sun, Conjecture 3.4(i)](https://arxiv.org/pdf/0803.3737v7#page=11) conjectures that for each residue $r\in\{1,3\}$ modulo~$4$, every odd $N>1$ has a representation $N=p+x(x+1)$ with $x\in\mathbf Z$ and $p$ prime, $p\equiv r\pmod4$, except for the integers in the corresponding explicit finite list. Both lists contain only multiples of three. We use this exact finite-exception statement, not only an eventual representation assertion.

## Lemma 1
For a prime $p$ and odd $m\ge3$ dividing $p-1$, there exists a finite nonabelian odd-order group with $m+(p-1)/m$ conjugacy classes.

**Proof.**
Take $G=C_p\rtimes C_m$, where $C_m$ acts by the order-$m$ subgroup of $\mathbf F_p^\times$ on the additive group of $\mathbf F_p$. This action is faithful, so $G$ is nonabelian. In the normal kernel, the identity and the $(p-1)/m$ free scalar orbits of nonzero vectors give the classes. In a coset corresponding to a scalar $a\ne 1$, conjugating by an additive element $w$ replaces the additive coordinate $v$ by $v+(1-a)w$. Thus the whole coset is one class. Distinct cosets cannot be conjugate since the quotient is abelian. The sum is $m+(p-1)/m$.

## Theorem 2
Assume Sun's Conjecture 3.4(i). Then the answer to MacHale's Question 20.51 [Kourovka Notebook](https://arxiv.org/pdf/1401.0300v51#page=165) is yes.

**Proof.**
It suffices to realize every prime $t>3$ and also $t=9$: class numbers multiply under direct products, and taking a direct product with a cyclic group cannot destroy noncommutativity or odd order. If an odd $t>3$ has a prime factor $\ell>3$, use the group for $\ell$ and a cyclic factor of order $t/\ell$; the remaining cases are $t=3^e$ with $e\ge2$. For $9$, use $C_{19}\rtimes C_3$.

For a prime $t=2u+1>3$, put $N=u(u+1)+1=(t^2+3)/4$. It is odd, exceeds one, and satisfies $N\equiv1\pmod3$, so neither exception list applies. Choose the residue $r\equiv -t\pmod4$ in Sun's conjecture. The resulting $p$ differs from $t$. Replace $x$ by $-x-1$ if necessary to arrange $x\ge0$. Since $p>1$, $x<u$; the case $x=u-1$ would give $p=t$, and is excluded. Consequently

$$
 p-1=(u-x)(u+x+1),\qquad (u-x)+(u+x+1)=t

$$
with both factors at least two. Their sum is odd, so exactly one factor $m$ is odd, and $m\ge3$. The lemma realizes $t$.

## A single semidirect product for every odd target.

The same factorization applies to composite $t$ whenever $N=(t^2+3)/4$ misses the chosen residue's exception list. Checking which of the 45 displayed $N$ have $4N-3$ an odd square gives $t=3,9,33$ for residue $1$ and $t=15,21,75$ for residue $3$. The condition $r\equiv-t\pmod4$ leaves only $t=21$ with $t>3$. This is realized by $C_{109}\rtimes C_9$, since $109$ is prime and $9+(109-1)/9=21$. This finite check is not needed for the preceding proof of MacHale's full conjecture from Sun's.

## Scope and credit.

The semidirect-product class count is standard. The implication uses the independent prime–pronic conjecture to force both factors of $p-1$ to be nontrivial in the prescribed sum. It does not assert priority or prove the arithmetic hypothesis.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

- [Sun](https://arxiv.org/pdf/0803.3737v7#page=11). Z.-W. Sun, On sums of primes and triangular numbers, *J. Combin. Number Theory* **1** (2009), no. 1, 65–76. Conjecture 3.4(i) appears in the 2008 preprint.
- [Kourovka Notebook](https://arxiv.org/pdf/1401.0300v51#page=165). D. MacHale, Problem 20.51, *The Kourovka Notebook*, 20th ed. (2022), p. 165 in the current arXiv version.
