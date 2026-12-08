# Eventual Strong Rudin from Baker’s Strengthened abc and GRH

**Author:** Alexey Kravatskiy.  
**Date:** 8 December 2026.

## Theorems

Let \(Q(N)\) be the maximum number of squares among the terms of any nonconstant length-\(N\) integer arithmetic progression. Let \(Q_{24}(N)\) be the count for \(1,25,\ldots,24(N-1)+1\). The strong Rudin conjecture [1] asserts equality for every \(N\ge6\).

**Theorem 1.** Assume classical \(abc\) at a fixed exponent \(1+\varepsilon<4/3\), and GRH for Dedekind zeta functions. For each fixed \(0<\theta<1/24\), a sufficiently long primitive counterexample with common difference \(q>0\) satisfies
\[
\log q \ge \exp(c_\theta N^\theta)
\]
for some \(c_\theta>0\). For the GRH input it suffices to assume GRH for the fields \(F'\) in Section 3; these fields may be nonabelian.

**Theorem 2.** Assume GRH as above and Baker's strengthening of \(abc\) in the following form: for some fixed \(0<\tau<1\), and a fixed constant, all coprime positive integer triples \(U+V=H\) satisfy
\[
\log H-\log\operatorname{rad}(UVH)\ll 1+(\log H)^\tau.
\]
Then \(Q(N)=Q_{24}(N)\) for every sufficiently large \(N\). The conclusion is exact, not just the leading constant. The finite range between the published checks and the eventual threshold is not covered.

## 1. Supply of primes and a symmetric quartet
Reduce a remaining squarefree common gcd by passing to the unique index residue class allowing squares and dividing values by its square. This cannot hurt eventual equality: if reduced length stays bounded the number of hits is bounded, and the benchmark is nondecreasing when reduced length grows. In a coprime contender select exactly \(K=Q_{24}(N)+1=(\sqrt{8/3}+o(1))\sqrt N\) positive hits (zero impossible for q>1).

The four-repeated-gap theorem [2] under fixed \(abc\) gives polynomial q if a gap repeats four times. Uniform CRT then excludes the contender: coefficient away from 24 is at most \(4\sqrt{2/15}<\sqrt{8/3}\), with residual \(N^{o(1)}\), and \(q=24\) is exactly optimized by the initial window. Hence all positive gaps repeat ≤3 in a sufficiently large contender. Threshold depends on the fixed abc constant.

For any fixed \(0<\gamma<1/2\), all odd \(p\le N^{1/2-\gamma}\) divide q. Otherwise hits occupy at most \(s=(p+1)/2\) index classes modulo p. Take gaps of neighbor depth ≤\(t=\lfloor N^{\gamma/2}\rfloor\) within each class after dividing gaps by p. There are \(L\ge tK-s t(t+1)/2\); total rescaled gap size is \(\le s(N/p)t(t+1)/2\) by telescoping, but is \(\ge L(L+1)/6\) because each scaled gap repeats at most three times globally. This gives \(K\le\sqrt{3(s/p)N(1+1/t)}+s(t+1)/2\le(\sqrt2+o(1))\sqrt N\), impossible. The same argument without residue partition and with gap multiplicity ≤2 proves existence of a threefold positive gap d. Among three distinct starts select two whose difference \(e\ne d\), necessarily possible. Thus \(r,r+d,r+e,r+d+e\) are four distinct hits.

## 2. A point reducing to the identity
Let \(x_i^2=a+qi\) be the four selected values. Set \(T=2(a+qr)/q+d+e\) and \(R=x_r x_{r+d}x_{r+e}x_{r+d+e}/q^2\). Direct multiplication gives
\[
(4R)^2=(T^2-(d+e)^2)(T^2-(d-e)^2).
\]
Thus \(P=(T^2,4TR)\) is rational on
\[
 E:\quad y^2=x(x-(d+e)^2)(x-(d-e)^2).
\]
The curve is nonsingular because \(d,e\) are positive and unequal; model discriminant and coefficients are \(N^{O(1)}\). At every odd good \(p\mid q\), \(v_p(T)=-v_p(q)\) by coprimality, so \(P\bmod p=O\). There are such good primes: all odd p below \(N^{1/2-\gamma}\) are mandatory, while only \(O(\log N)\) divide the model discriminant. The formal group kernel at good odd p over \(\mathbb Q_p\) is torsion-free (the formal logarithm on \(p\mathbb Z_p\)); hence \(P\ne O\) is non-torsion. One can instead use two good primes and injectivity of prime-to-p torsion reduction.

## 3. Effective local-global divisibility witness
For any prime \(\ell\), let \(F\) split the division fiber \([\ell]^{-1}P\), a torsor under \(E[\ell]\). Its Galois image lies in \(\operatorname{AGL}_2(\mathbb F_\ell)\), degree \(<\ell^6\). If \(P\notin\ell E(\mathbb Q)\), some element fixes no point of the torsor. A nonzero translation in the kernel of the linear projection suffices. If kernel trivial, the cocycle on \(G\subset\operatorname{GL}_2(\mathbb F_\ell)\) is nontrivial, since a coboundary is a common fixed point. Restriction to a Sylow ℓ-subgroup is injective (corestriction times restriction is index prime to ℓ; cohomology killed by ℓ). That Sylow is cyclic of order at most ℓ. Its generator cannot fix a point, or the whole restriction would be a coboundary. This is prime divisibility only, not a local-global assertion for arbitrary prime powers.

F unramified at every good p≠ℓ: E extends to a proper smooth elliptic scheme, P extends by properness, and its ℓ-fiber is finite étale. To force Chebotarev to avoid 2, ℓ and every prime dividing the given model discriminant Δ, adjoin the square root of the positive squarefree \(b=\operatorname{rad}(2\ell|\Delta|)\); it ramifies at each of them (b even). The composite \(F'\) has degree \(n<2\ell^6\) and its Galois group surjects onto that of F. In any Galois field of degree n, \(v_p(D)\le n(1+v_p(n))\): after the maximal unramified local step, an Eisenstein generator gives different exponent \(\le e-1+e v_p(e)\) since the derivative terms at the uniformizer have distinct valuation residues modulo e; sum residue degrees and use \(e\mid n\). Hence
\[
 \log|D_{F'}|\le n(\log b+\log n)\ll \ell^6\log(2N\ell).
\]
Assuming GRH for \(\zeta_{F'}\), least-prime Chebotarev in a lift of the fixed-point-free conjugacy class yields an unramified rational prime \(p\ll (\log|D_{F'}|)^2\ll\ell^{12}(\log(2N\ell))^2\). This is the least-prime Chebotarev bound of Lagarias and Odlyzko [4], in the GRH form stated by Ahn and Kwon [5, Theorem A]. At such good p≠ℓ the Frobenius has no fixed point on the geometric reduction of the division torsor, so \(P\bmod p\notin\ell E(\mathbb F_p)\).

Take \(\gamma\) with \(12\theta<1/2-\gamma\). For every \(\ell\le N^\theta\) the witness prime would be mandatory in q once N large, contradicting \(P\bmod p=O\). Hence \(P\in\ell E(\mathbb Q)\) for every such prime. By Bézout, divisibility by pairwise coprime integers combines in an abelian group, so \(P=M S\) with \(M=\prod_{\ell\le N^\theta}\ell=\exp(\Omega(N^\theta))\) and S non-torsion. No need to know a Mordell–Weil basis.

## 4. Height lower and q lower
For \(E:y^2=x(x^2+Ax+B)\) the duplication x-map is \((x^2-B)^2/[4x(x^2+Ax+B)]\). The degree-four homogeneous numerator and denominator have no common zeros (\(B\ne0,A^2\ne4B\)); coefficients and resultant \(N^{O(1)}\). Upper height comparison follows from coefficients; lower via the Bezout resultant identities controlling both common gcd and archimedean norm loss. Thus \(h(x(2S))=4h(x(S))+O(\log(2N))\), and telescoping gives \(h(x(S))=2\hat h(S)+O(\log(2N))\), uniformly. Elementary lower \(\hat h(S)\gg N^{-C}\) for all non-torsion S: otherwise the first \(N^{C/2}\) positive multiples have \(\hat h\le1\) and distinct x's (equality implies equal or opposite points). Each has rational naive multiplicative height \(O(N^{C_0})\), so there are \(O(N^{2C_0})\) possibilities, contradiction if \(C>4C_0+2\). Thus \(\hat h(P)=M^2\hat h(S)\ge\exp(cN^\theta)\).

Translate to first square \(A_0=x_0^2\). By the exact prime-power split in [6], for each pair the opposite-sign divisor divides the sum of the two roots, and the complementary divisor divides their difference. The weighted sign cuts across all unordered pairs separate at most \(K^2/4\) per factor. Some opposite-sign divisor has log weight at most \(K\log q/(2(K-1))\), and its actual root sum is ≤\(4N\) times that divisor. So \(A_0+qN\ll N^2 q^{K/(K-1)}\ll N^2 q^{11/10}\) for \(K\ge11\). Since \(x(P)=T^2\), \(\hat h(P)\ll\log q+\log N\). This proves the double-exponential q barrier.

## 5. Self-contained Baker upper, after Cilleruelo–Granville §9
This is the strengthening attributed to Baker in Cilleruelo and Granville [3, §9, (9.1)]. Their suggested \(\tau=1/2+o(1)\) implies the fixed \(\tau<1\) used here. Ordinary abc alone does not suffice for this variable polynomial degree argument.

For five distinct square sites \(t_i\in[0,N-1]\) write \(\Lambda=\prod_{i<j}|t_i-t_j|\). Integer barycentric weights \(e_i=\Lambda/\prod_{j\ne i}(t_i-t_j)\) have \(|e_i|\le N^6\), vanish on powers 0 through 3 and sum to \(\Lambda\) on fourth powers, by Lagrange interpolation. Let \(D=\sum e_i^+\le5N^6\) and \(\mathcal B_\pm=\prod(A_0+qt_i)^{e_i^\pm}\). The first nonzero coefficient of the difference \(\prod(1+t_i z)^{e_i^+}-\prod(1+t_i z)^{e_i^-}\) is at z^4 and equals \(-\Lambda/4\), by subtracting logarithmic power series then exponentiating (constant terms one). Thus if \(\mathcal B_+-\mathcal B_-=0\), the reduced rational root \(z=q/A_0\) after stripping z^4 has numerator \(q\le\Lambda/4\le N^{10}\), polynomial. Otherwise the nonzero difference is a multiple of \(q^4\). Divide the common gcd (coprime to q) to get primitive abc triple with largest term H and reduced difference \(C'\). Because the 5 affine values are squares,
\[
 \mathrm{rad}\le(A_0+qN)^{5/2}\,q\,|C'|/q^4 \le H\exp(-\tfrac14\log q+O(\log N)).
\]
The coefficient gap is \(3-(5/2)(11/10)=1/4\). And \(\log H\ll D(\log q+\log N)\), so Baker forces \(\log q\ll N^{6\tau/(1-\tau)}+\log N\), contradicting the preceding lower bound eventually. A much weaker alternative would be any uniform height ceiling \(\log(a+qN)\le\exp(o(N^\theta))\) in the relevant positive-square family, retaining ordinary abc and the same Dedekind-GRH. The proof yields an eventual threshold, not an overlap with the checked range through \(N=157\).


## References

1. E. González-Jiménez and X. Xarles, [*On a conjecture of Rudin on squares in arithmetic progressions*](https://doi.org/10.1112/S1461157013000259), LMS J. Comput. Math. **17** (2014), 58–76.
2. A. Kravatskiy, [*Four equal differences and a conditional bound for Rudin's problem*](equal-differences.pdf), OpenSmallProblems, 2026.
3. J. Cilleruelo and A. Granville, [*Lattice points on circles, squares in arithmetic progressions and sumsets of squares*](https://arxiv.org/abs/math/0608109), in *Additive Combinatorics*, CRM Proc. Lecture Notes **43**, Amer. Math. Soc., 2007, 241–262, §9.
4. J. C. Lagarias and A. M. Odlyzko, [*Effective versions of the Chebotarev density theorem*](https://websites.umich.edu/lagarias/PUBLICATIONS/algebraic.html), in *Algebraic Number Fields*, Academic Press, 1977, 409–464.
5. J.-H. Ahn and S.-H. Kwon, [*An explicit upper bound for the least prime ideal in the Chebotarev density theorem*](https://doi.org/10.5802/aif.3274), Ann. Inst. Fourier **69** (2019), 1411–1458, Theorem A.

6. A. Kravatskiy, [*Large steps in a counterexample to the strong Rudin conjecture*](large-step.pdf), OpenSmallProblems, 2026.

## AI Usage

OpenAI's Dot developed and checked the argument and drafted the note. Alexey Kravatskiy directs OpenSmallProblems and curates its results.

