# Odd prime-power elimination for Fuglede's conjecture

Alexey Kravatskiy  
8 December 2026

## Abstract

We extend Tan and Zhang's prime-coordinate elimination for spectral pairs to full odd prime-power factors. If a spectral pair in $H\times \mathbb Z/p^a\mathbb Z$ has size $m$ and $p$ divides neither $m$ nor the exponent of $H$, the projections to $H$ and its dual are injective and form a spectral pair. In cyclic groups, this reduces the spectral-to-tiling implication of Fuglede's conjecture to pairs whose size is divisible by every odd prime dividing the group order.

## 1. Statement

An $m$-point **spectral pair** $(A,B)$ in a finite abelian group $G$ and its dual $\widehat G$ consists of two sets of size $m>0$ whose character matrix $F$, with entries $F_{x,\chi}=\chi(x)$, satisfies $F^*F=FF^*=mI$. A **tile** is a set admitting a unique-representation translational complement.

**Theorem 1.** Let $p$ be an odd prime, $a\ge1$, and $H$ a finite abelian group of exponent $e$ with $p\nmid e$. Suppose $(A,B)$ is an $m$-point spectral pair in $H\times\mathbb Z/p^a\mathbb Z$ and its dual, with $p\nmid m$. The projections of $A$ to $H$ and of $B$ to $\widehat H$ are injective and form a spectral pair.

The case $a=1$ is [Tan–Zhang, Theorem 2.3 and Corollary 2.4](https://arxiv.org/html/2610.02218v1#S2). We use their block argument and apply it to one frequency digit at a time. The original conjecture is due to [Fuglede (1974)](https://doi.org/10.1016/0022-1236(74)90072-X); the present note concerns its finite cyclic spectral-to-tiling direction.

## 2. Block rigidity and deletion of a digit

**Lemma 2 (Tan–Zhang).** Let $R=\mathbb Z[\zeta_L]$, for any $L$, let $p$ be an odd prime with $p\nmid m$, and fix a common row and column block partition. Let $Q_d=D_d+B_0$, $0\leq d<p$, where $D_d$ is block diagonal and $B_0$ vanishes on the diagonal blocks. If $Q_d^2=mQ_d$ for every $d$ and $\sum_d D_d=mI$, then $B_0=0$.

**Proof.** Sum the quadratic identities and take off-diagonal blocks to obtain
$$
p(B_0^2)_{\mathrm{off}}=m(p-2)B_0.
$$
Suppose all entries of $B_0$ are in $p^jR$. The left-hand side is in $p^{2j+1}R$, hence in $p^{j+1}R$. Since $p$ is odd and $p\nmid m$, Bézout's identity shows that $B_0$ has entries in $p^{j+1}R$. Starting with $j=0$ and using that $R$ is a free abelian group of finite rank gives $B_0=0$. In particular, the lemma does not require $p\nmid L$. $\square$

**Proof of Theorem 1.** Set $\zeta=\exp(2\pi i/p^a)$. Use original row labels $(x,i)\in A$ and column labels $(\chi,j)\in B$, taking $i,j$ in $[0,p^a)$. For $0\le b\le a$ let $F_b$ be the matrix with entries $\chi(x)\zeta^{i j_b}$, where $j_b=j\bmod p^b$ is represented in $[0,p^b)$. The original pairing makes $F_a$ scaled unitary. We show by downward induction that $F_bF_b^*=mI$, keeping the same $\zeta$, $i$, and $m$ row and column labels at every step.

Assume $b\ge1$, and put $r=a-b$, $h=p^{b-1}$. Write $j_b=s+dh$, $0\le s<h$, $0\le d<p$, so $j_{b-1}=s$. Let $W_d$ be the columns of $F_{b-1}$ having digit $d$, and $Q_d=W_dW_d^*$. The corresponding columns of $F_b$ differ from $W_d$ by a diagonal unitary on the rows, with entries $\zeta^{idh}$, independent of the column within that digit block. Thus $W_d^*W_d=mI$ and $Q_d^2=mQ_d$, including the empty-block case.

Partition the rows by $i\bmod p^{r+1}$. On the diagonal blocks the removed phase $\zeta^{(i-i')dh}$ is $1$, so the diagonal blocks of $\sum_d Q_d$ equal those of $mI$.

For two rows in different blocks let $v=v_p(i-i')\le r$, and put
$$
c_u=\sum_{(\chi,j)\in B: j_b=u}\chi(x)\overline{\chi(x')},\qquad
P(X)=\sum_{u<p^b}c_uX^u .
$$
By row orthogonality in $F_b$, $P(\zeta^{i-i'})=0$. This root is primitive of order $p^{a-v}$; its minimal polynomial over $\mathbb Q(\zeta_e)$ is $\Phi_{p^{a-v}}$, by the cyclotomic degree formula and $p\nmid e$.

If $v<r$, that degree is at least $p^b>\deg P$, so all $c_u$ vanish. If $v=r$, then $P$ is divisible by $\Phi_{p^b}(X)=1+X^h+\cdots+X^{(p-1)h}$ with quotient of degree $<h$. Therefore $c_{s+dh}$ is independent of $d$ for each $s$. In both cases
$$
(Q_d)_{(x,i),(x',i')}=\sum_{s<h}c_{s+dh}\zeta^{(i-i')s}
$$
is independent of $d$. The matrices satisfy Lemma 2 over $\mathbb Z[\zeta_{\operatorname{lcm}(e,p^a)}]$. Their common off-diagonal part vanishes, and $F_{b-1}F_{b-1}^*=\sum_d Q_d=mI$. Square shape also gives $F_{b-1}^*F_{b-1}=mI$.

At $b=0$ the entries are just $\chi(x)$. Nonsingularity excludes coincident spatial projections (duplicate rows) and coincident dual projections (duplicate columns). This proves the theorem. $\square$

## 3. The cyclic reduction

**Corollary 3.** Let $(A,B)$ be an $m$-point spectral pair in a cyclic group of order $N$. Remove every odd prime-power factor of $N$ whose prime does not divide $m$, obtaining $M$. The projections in the Chinese remainder decomposition form an $m$-point spectral pair in the group of order $M$. The original $A$ tiles if and only if its projection tiles, and likewise for $B$. In particular, the full finite cyclic spectral-to-tiling implication is equivalent to its restriction to pairs whose size is divisible by every odd prime factor of the ambient order.

**Proof.** Apply Theorem 1 repeatedly. If $\pi(A)$ tiles the retained group with complement $T$, then $T$ times the entire deleted factor tiles with $A$, because $\pi$ is injective on $A$. For the reverse direction, consider one deleted factor $P=\mathbb Z/p^a\mathbb Z$ with retained factor $H$. If $A$ tiles $H\times P$, apply Tijdeman's dilation lemma $a$ times (the prime $p$ is coprime to $m$). This shows that $p^a A$ also tiles $H\times P$. It lies in $H\times\{0\}$. The slice of its complement at $P$-coordinate $0$ shows that $p^a\pi(A)$ tiles $H$. Multiplication by $p^a$ is an automorphism of $H$, which proves the converse. Iteration gives the statement, and the dual argument is identical. $\square$

**Corollary 4.** Using [Song–Wang, Theorem 1](https://arxiv.org/html/2611.38476v1), every spectral set of prime-power cardinality in a finite cyclic group tiles. More generally, the conclusion holds when $m$ has at most two distinct prime divisors and either $N$ is odd or $m$ is even.

**Proof.** The retained order $M$ has at most two prime divisors in all the stated cases. The group of order $1$ is trivial; the prime-power-order case is classical. For the remaining case apply the spectral-to-tiling theorem of Song and Wang (November 2026 preprint) to the pair projected to order $M$, then lift by Corollary 3. $\square$

The oddness and coprimality assumptions cannot be omitted from the block argument: its equation gives no descent when $p=2$ or $p\mid m$. The reduced conjecture still allows arbitrarily many distinct odd primes and arbitrary exponents.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. B. Fuglede, *Commuting self-adjoint partial differential operators and a group theoretic problem*, J. Funct. Anal. **16** (1974), 101–121. [DOI](https://doi.org/10.1016/0022-1236(74)90072-X).
2. H. Tan and Y. Zhang, *Fuglede's conjecture for cyclic groups of square-free order* (2026), §2. [arXiv:2610.02218v1](https://arxiv.org/abs/2610.02218v1).
3. E. M. Coven and A. Meyerowitz, *Tiling the integers with translates of one finite set*, J. Algebra **212** (1999), 161–174, Lemma 3.1 (Tijdeman's dilation lemma). [arXiv:math/9802122](https://arxiv.org/abs/math/9802122).
4. I. Łaba, *The spectral set conjecture and multiplicative properties of roots of polynomials*, J. London Math. Soc. **65** (2002), 661–671, Theorem 1.5 and Corollary 1.6. [DOI](https://doi.org/10.1112/S0024610702003149).
5. Z.-J. Song and W.-J. Wang, *Fuglede's conjecture holds on $\mathbb Z_{p^a q^b}$* (2026), Theorem 1. [arXiv:2611.38476v1](https://arxiv.org/abs/2611.38476v1).

