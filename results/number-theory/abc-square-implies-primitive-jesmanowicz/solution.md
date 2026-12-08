# The Square-Exponent $abc$ Bound Implies the Primitive Jeśmanowicz Conjecture

Alexey Kravatskiy · 8 December 2026

**Abstract.** The primitive Jeśmanowicz conjecture follows from the explicit bound $C\le(2\operatorname{rad}(ABC))^{63/25}$ for coprime positive triples $A+B=C$. The stronger square-exponent $abc$ bound is a special case.

**Theorem.** Suppose every coprime positive triple $A+B=C$ satisfies $C\le(2\operatorname{rad}(ABC))^{63/25}$. Then for every primitive positive Pythagorean triple $a^2+b^2=c^2$, the only positive integer solution of $a^x+b^y=c^z$ is $(2,2,2)$.

Granville and Tucker [1, p. 1227] discuss the stronger square-exponent inequality with coefficient $1$. In Browkin’s parameterized formulation [2, §2], the cases $abc(2)$ and $abc(21/10)$ are precisely these two bounds, because no triple in his Table 1 has quality above $2$. Baker’s explicit $abc$ conjecture [3, Conjecture 4] also suffices by Laishram–Shorey [4, Theorem 1]. This theorem resolves the full primitive statement of Jeśmanowicz’s conjecture [6, 7] under the stated hypothesis. The version for arbitrary simultaneous scalings is outside its scope. Kitayama, Tagawa and Urahashi [8] give a related conditional result for a family of scaled triples with primitive core $(4k^2-1,4k,4k^2+1)$, where $k$ is a power of a prime congruent to $3$ modulo $4$.

## 1. Restricting the exponents

Use the primitive parametrization $a=m^2-n^2,\ b=2mn,\ c=m^2+n^2$, with $m>n\ge1$, $\gcd(m,n)=1$, and opposite parities. Both legs exceed $\sqrt c$: $a\ge m+n>\sqrt c$, and $b^2\ge4(c-1)>c$. Consequently $x,y<2z$. At $z=1$, even $x=y=1$ gives $a+b>c$. At $z=2$, any solution other than $x=y=2$ has one exponent 3 and the other 1 by termwise comparison with $a^2+b^2$. For these exponents the equation reads $u+v^3=c^2=u^2+v^2$, so $v^2\mid u-1$, impossible since $v^2>c>u>1$. These elementary bounds also appear in Le [5, Lemmas 2–3].

For $z>2$ at least one exponent exceeds $z$, because $a^z+b^z<c^z$. Let $t=\max(x,y)>z$, $v$ a leg with exponent $t$, and $u$ the other leg with exponent $h$. Then $v<c^{z/t}$, and the coprime additive triple $(a^x,b^y,c^z)$ has radical $R=\operatorname{rad}(abc)<c^{2+z/t}$. Its quality is strictly greater than $z/(2+z/t)\ge z(z+1)/(3z+2)$. If $z\ge6$ this is at least $21/10$, as
$$
10z(z+1)-21(3z+2)=(z-6)(10z+7)\ge0.
$$
Thus $z\in\{3,4,5\}$ under the stronger coefficient-one bound with exponent $21/10$. The ensuing exclusions of $z\le5$ are independent of that bound. Section 6 handles the additional cases needed for the weaker hypothesis.

The two triples with $c<17$ are $(3,4,5)$ and $(5,12,13)$; the accompanying verifier checks all 330 exponent triples in $1\le z\le5,\ 1\le x,y<2z$. Henceforth $c\ge17$. As $(c/\sqrt2)^{z+1}>c^z$ for $z\le5$, the two exponents cannot both exceed $z$; the larger exponent is on the smaller leg.

Neither leg can have exponent $z$. If $x=z$ and $z$ is odd, put $s=v_2(m)+v_2(n)\ge1$. The quotient $(c^z-a^z)/(c-a)$ is odd, giving $y(s+1)=1+2v_2(n)$, either 1 or $2(s+1)-1$, impossible. If $x=z=4$, the three factors $c-a,c+a,c^2+a^2$ give $y(s+1)=2s+3$, also impossible. If $y=z$ and $z$ is odd, reduce modulo $m+n$: $c\equiv-b$, $a\equiv0$, so $m+n\mid2b^z$, contrary to $\gcd(m+n,2b)=1$ and $m+n\ge3$. If $y=z=4$, then $a^x=a^2(c^2+b^2)$, with $c^2+b^2>1$ coprime to $a$, a contradiction. Thus $1\le h<z<t<2z$.

## 2. The first size and congruence test

Write $j=z-h\ge1$ and $\alpha=2z/t-1>0$. If $v=b$, then $2^t m^t n^t<c^z<2^zm^{2z}$ implies $n<m^\alpha$, and reducing $b^t=c^z-a^h$ modulo $m^2$ gives
$$
m^2\mid n^{2j}-(-1)^h.
$$
If $j\alpha\le1$, then $n^j<m$; even $n^{2j}+1<m^2$ by the integer square gap. The zero case requires $n=1$ and even $h\in\{2,4\}$. For $h=2$, subtraction of the original Pythagorean identity gives $b^2\mid c^{z-2}-1$. But $b^2=4m^2$, $c=m^2+1$, and $m$ is even. For $z=3,4,5$ the respective quotients $(c^{z-2}-1)/m^2$ are $1,m^2+2,m^4+3m^2+3$, none divisible by 4. For $h=4$, the only possible $z$ is 5; $t\ge6$ would give $m^4\mid c^5-a^4$, while $(1+m^2)^5-(m^2-1)^4\equiv9m^2\bmod m^4$, impossible for positive even $m$.

If $v=a$, let $S=m+n$, $D=m-n$ be coprime positive odd integers. Then $a=SD,\ b=(S^2-D^2)/2,\ c=(S^2+D^2)/2<S^2$, giving $D<S^\alpha$. After multiplying $a^t=c^z-b^h$ by $2^z$, its reduction modulo $S^2$ gives
$$
S^2\mid D^{2j}-(-1)^h2^j.
$$
If $j\alpha\le1$, then $D^j\le S-2$ by parity. Here $S\ge5$, $j\le4$, hence $S^2-D^{2j}\ge4S-4>2^j$ except possibly $S=5,j=4$; in that exception $D^4<5$ forces $D=1$ and $S^2-D^{2j}=24>16$ anyway. The expression has magnitude less than $S^2$ and is odd, so cannot be zero. This eliminates $j\alpha\le1$ in both orientations.

For $z=3$, this exhausts the range since $j\le2,\alpha\le1/2$. For $z=4$, only $(h,t)=(1,5),(2,5),(1,6)$ remain. For $t=5$, reduction modulo $u$ using $c^2\equiv v^2$ gives $v^5\equiv v^4$ and $u\mid v-1$, impossible since $v<c^{4/5}<c/\sqrt2<u$. If $h=1,t=6$ the difference of squares $c^4-v^6=(c^2-v^3)(c^2+v^3)>c$ cannot be $u$. For $z=5$ the surviving pairs are $t=6$ with $h=1,2,3$, $t=7$ with $h=1,2$, and $t=8$ with $h=1$.

## 3. The cases t=6 and t=8 at z=5

For $t=6$ and $v=b$, reduction modulo $m-n$ and $m+n$ makes both coprime moduli divide $2n^2-1$, as $c\equiv b\equiv2n^2$ in the first modulus, $c\equiv-b\equiv 2n^2$ in the second, and 6 is even. Thus $m^2-n^2\mid2n^2-1$. But $b/c<c^{-1/6}<\sqrt3/2$, so $m^2>3n^2$: for $1\le m/n\le\sqrt3$, $2(m/n)/(1+(m/n)^2)\ge\sqrt3/2$. This contradicts the divisibility. For $t=6,v=a$, reduce modulo $m$ and $n$ to get $mn\mid D^2-1$ with $D=m-n$. If $D^2\ge mn$, then $c\ge3mn$ and $a/c\ge\sqrt5/3>c^{-1/6}$, a contradiction. Thus $D^2-1<mn$, and $D=1$. Now $b=c-1,a^2=2c-1$; since $h\le3$, $c^5-b^h\ge c^5-(c-1)^5\ge c^4>8c^3>a^6$.

For $t=8$ and $v=b$, reduction modulo $m\pm n$ gives $m^2-n^2\mid 8n^6-1$ since 8 is even. The earlier size estimate gives $n<m^{1/4}$. If $m\ge81$, then $m^2-n^2>m^2-\sqrt m>8m^{3/2}-1> 8n^6-1$, impossible. The verifier checks the exactly 72 coprime opposite-parity pairs with $m<81$ and $n^4<m$. For $t=8,v=a$, the reductions modulo $m,n$ imply $mn\mid D^6-1$, and $D<S^{1/4}$. If $S\ge25$, then $mn=(S^2-D^2)/4>(S^2-\sqrt S)/4>S^{3/2}>D^6$, forcing $D=1$. If $S<25$, odd $D<S^{1/4}<3$ also gives $D=1$. Then $b=c-1$, $a^8=(2c-1)^4<16c^4$, and $c^5-b>c^4(c-1)\ge16c^4$.

## 4. The paired congruences for t=7

At $z=5,t=7$, only $h=1,2$ remain. Congruences modulo 1 are vacuous and the corresponding quotient integrality is automatic.

**Odd leg ($v=a$).** Put $L=m+n$, $w=m-n$. Modulo $m,n$, respectively, obtain $m\mid w^4+1$ and $n\mid w^4-1$. Let $A=(w^4+1)/m,\ B=(w^4-1)/n$. Since $n=m-w$ and $m=n+w$, modulo $m^2,n^2$ the quotients $(n^4+1)/m$ and $(m^4-1)/n$ reduce to $A-4w^3$ and $B+4w^3$ modulo $m,n$, respectively. Here:
- If $h=2$, reducing $a^7+b^2=c^5$ modulo $m^2,n^2$ gives $m^2\mid n^4+1,\ n^2\mid m^4-1$ directly, because the other factors $n^{10},m^{10}$ are coprime to the respective moduli. Hence
$$
Q=\frac{A-4w^3}{m}+\frac{B+4w^3}{n}
=\frac{w^4+1}{m^2}+\frac{w^4-1}{n^2}+\frac{4w^4}{mn}
$$
is a positive integer.
- If $h=1$, dividing the congruences for $a^7+b=c^5$ by $m$ and $n$ yields $n^9(A-4w^3)\equiv2\bmod m$ and $m^9(B+4w^3)\equiv-2\bmod n$. In both moduli $w^9\equiv w$, as $w^4\equiv-1,1$, respectively, and $n\equiv-w\bmod m,\ m\equiv w\bmod n$. Hence
$$
I=wQ+2/m+2/n
$$
is an integer.

**Even leg ($v=b$).** Put $L=m$, $w=n$, $D=m-n$, $S=m+n$. These odd moduli are coprime to $2n$, and $c-b=D^2,\ c+b=S^2$. Reducing modulo $D,S$ gives $D\mid4w^4-1,\ S\mid4w^4+1$. Put $A=(4w^4-1)/D,\ B=(4w^4+1)/S$. Modulo $D,S$, the quotients $(b^2-1)/D$ and $(b^2+1)/S$ are $A+8w^3$ and $B-8w^3$, respectively, by $b=2w(D+w)=2w(S-w)$.
- If $h=2$, reducing $b^7+a^2=c^5$ modulo $D^2,S^2$ shows that these quotients vanish modulo $D,S$, respectively. Thus
$$
Q=\frac{A+8w^3}{D}+\frac{B-8w^3}{S}
=\frac{4w^4-1}{D^2}+\frac{4w^4+1}{S^2}+\frac{16w^4}{DS}
$$
is a positive integer.
- If $h=1$, from $a=DS$ and $c\equiv b,-b\bmod D^2,S^2$, division by $D$ or $S$ gives the quotient residues $-Sb^{-5}\bmod D$ and $-Db^{-5}\bmod S$, respectively. As $b^4\equiv1$ in both, $S\equiv2w,b\equiv2w^2\bmod D$, and $D\equiv-2w,b\equiv-2w^2\bmod S$, both residues are $-1/w$. Therefore
$$
I=wQ+1/D+1/S
$$
is an integer.

## 5. Exact large-parameter contradiction and the finite replay

Set $e=w/L$, $\eta=e^2$, and $\kappa=4$ for the odd high-power leg, $\kappa=1$ for the even high-power leg. In both orientations $0<w<L^{3/7}$ by §2. Directly substituting the two symmetric denominators into the displayed formulas for $Q$ gives
$$
J=\frac{1-\eta/3}{(1-\eta)^2},\qquad
Q=\frac{24w^4}{L^2}J-\frac{4\kappa e}{L^2(1-\eta)^2}.
$$
For $L\ge2^{17}$, $\eta<L^{-8/7}<1/16$ and $J\le1+2\eta\le9/8$, by expanding the fraction. For $h=2$, this gives $0<Q<27 L^{-2/7}<1$ since $27^7<2^{34}$, contradicting integrality.

For $h=1$, it is enough to assume $L\ge2^{16}$. Write $\delta=L^{-8/7}$; then $\eta<\delta<1/1000$. Define $\mu=32,\lambda=32$ in the odd case and $\mu=128,\lambda=1$ in the even case. The original equation gives exactly
$$
w^7=\frac{L^3}{\mu}F,\qquad
F=(1+\eta)^5-\frac{\lambda u}{L^{10}}.
$$
Since $1\le w$, $u<L^2$, and $\lambda\le32$, one has $F-1\ge 5/L^2-32/L^8>0$; also $F-1<7\delta$, by the binomial expansion or $5(17/16)^4<7$. In particular $w>L^{3/7}/2$ since $\mu\le128$. The expressions for $I$ simplify to
$$
I=\frac{24w^5}{L^2}J+\frac{2\kappa}{L(1-\eta)}
   \left(1-\frac{2\eta}{1-\eta}\right)
 =\frac{24w^5}{L^2}(1+E).
$$
The correction in parentheses is positive. Also $0\le J-1\le 2\eta$, $L/w^5<32\delta$, and $\kappa\le4$, so
$$
0<E<2\delta+\frac{32\delta}{3(1-\eta)}<14\delta .
$$
Cubing $I$ and substituting $w^7=L^3F/\mu$ gives
$$
\begin{cases}
2I^3=27w F^2(1+E)^3 & (\text{odd high-power leg}),\\
32I^3=27w F^2(1+E)^3 & (\text{even high-power leg}).
\end{cases}
$$
Indeed $24^3/32^2=27/2$ and $24^3/128^2=27/32$. Because $1<F<1+8\delta$ and $0<E<14\delta$, with $\delta<1/1000$ we have $1<F^2(1+E)^3<1+100\delta$: the factors are at most $1+17\delta$ and $1+43\delta$. Thus $2I^3-27w$ or $32I^3-27w$ is a strictly positive integer smaller than $2700w\delta<2700L^{-5/7}\le2700\cdot 2^{-80/7}<1$, since $2700^7<2^{80}$. This is impossible.

For either orientation and either $h$, it therefore suffices to check $L<2^{17}$, where $w^7<L^3<2^{51}$ gives $w<160$. The accompanying verifier enumerates the divisors satisfying the two first-level congruences above, as well as the primitive conditions and $w^7<L^3$. In the even orientation, trial division of $4w^4-1$ lists each possible $m-w$, and $m+w\mid4w^4+1$ is checked. In the odd orientation, trial division of $w^4+1$ lists each possible $m$, and $n=m-w\mid w^4-1$ is checked. The even orientation has exactly nine pairs $(m,n)$, the odd orientation exactly one. Direct substitution with $h=1,2$ gives no solution. All comparisons and divisibility tests in the replay use exact integer arithmetic.

Thus every remaining case is excluded.

## 6. A weaker explicit hypothesis

The earlier exclusions for $z\le5$ are unconditional. We now exclude all $z=6$ and the case $(z,t)=(7,8)$.

**The case $z=6$.** Write $a=m^2-n^2$, $b=2mn$, $c=m^2+n^2$, with $m>n\ge1$, coprime and of opposite parity. Both legs exceed $\sqrt c$ ($a\ge m+n>\sqrt c$, $b^2\ge4(c-1)>c$), so $x,y<12$. The only such triples with $c<17$ are $(3,4,5),(5,12,13)$, exhausted by the 242 exact integer comparisons in `verify.py`. Assume $c\ge17$. At least one exponent exceeds 6 because $a^6+b^6<c^6$; both cannot, since $(c/\sqrt2)^7>c^6$. Put $t=\max(x,y)$ on leg $v$ and $h$ on the other leg $u$; then $7\le t\le11$ and $h\le6$. In particular $v<c^{6/7}<c/\sqrt2<u$.

If $h=6$ is on $a$, the quotient $(c^6-a^6)/(c^2-a^2)=c^4+c^2a^2+a^4$ is odd; the identity $c^2-a^2=b^2$ forces $t=2$ by the 2-adic valuation. If $h=6$ is on $b$, then $a^{t-2}=c^4+c^2b^2+b^4\equiv3b^4\pmod a$, so $a\mid3$, forcing $a=3$ and $c=5$. Thus $h\le5$.

When $t=7$, reducing modulo $u$ and using $c^2\equiv v^2\pmod u$ gives $u\mid v-1$, impossible. When $t=8$ or $10$, the larger factor in
$u^h=(c^3-v^{t/2})(c^3+v^{t/2})$
already exceeds $c^3$, so $h\ge4$. When $t=9$, the corresponding factorization
$u^h=(c^2-v^3)(c^4+c^2v^3+v^6)$
gives $h>4$. All first factors in these two displays are positive integers.

For the rest, put $j=6-h$ and $\gamma=12/t-1$. The size and congruence test in §2 of the published note specializes as follows. If $v=b$, then $2^tm^tn^t<c^6<2^6m^{12}$ gives $n<m^\gamma$, while reduction modulo $m^2$ gives $m^2\mid n^{2j}-(-1)^h$ (cancel the unit $n^{2h}$). If $v=a$, put $S=m+n$ and $D=m-n$; these are coprime odd integers. As $c<S^2$, one has $D<S^\gamma$. Reduction of $2^6a^t=(S^2+D^2)^6-2^j(S^2-D^2)^h$ modulo $S^2$ gives $S^2\mid D^{2j}-(-1)^h2^j$.

For $t=8,9,10$ the previous factor bounds give $j\le2$ and $j\gamma\le1$. For $v=a$, therefore $D^j\le S-2$ by parity, so the odd, nonzero residue has magnitude at most $(S-2)^2+4<S^2$. When $t=11$, $j\le5$ and $D^{2j}\le D^{10}<S$. If $S\ge7$ the magnitude is $<S+32<S^2$. The only smaller possible $S$ is 5, since $c\ge17$; then $D^{11}<S$ forces $D=1$, which gives $c=13$, impossible.

For $v=b$, in every remaining case $j\gamma\le1$, so $n^j\le m-1$ and $|n^{2j}-(-1)^h|<m^2$. Thus the residue can only vanish, which requires $n=1$, $m$ even, and $h\in\{2,4\}$. Reduction modulo $m^4$ of $(2m)^t=(m^2+1)^6-(m^2-1)^h$ gives $m^2\mid 6+h$. No even square divides $10$; the only even square dividing $8$ is 4, which forces $m=2$ and $c=5$. This completes the exclusion.


**The case $z=7,t=8$.** Assume $c\ge17$. Since $a^7+b^7<c^7$, the larger exponent $t\ge8$, and both exponents cannot exceed $7$ since $(c/\sqrt2)^8=c^8/16>c^7$. The smaller exponent $h$ cannot be 7. Indeed, if the exponent of $a$ is 7, then $v_2(c^7-a^7)=v_2(c-a)=1+2v_2(n)$, since the difference-of-powers quotient is odd. With $s=v_2(m)+v_2(n)\ge1$, this is either $1$ or $2s+1$, neither divisible by $v_2(b)=s+1$. If the exponent of $b$ is 7, modulo $m+n$ one has $a\equiv0,\ c\equiv-b$, forcing $m+n\mid 2b^7$, impossible since $m+n>1$ is odd and coprime to $b$. Thus $h\le6$.

Suppose $t=8$, on $v$. Then $v/c<c^{-1/8}\le17^{-1/8}$, and $17^{-1/8}<\min\{\sqrt3/2,\sqrt5/3\}$ because $17\cdot81>256$ and $17\cdot625>6561$.

- **$v=b$.** Write $D=m-n,\ S=m+n$. Modulo $D$ and $S$ one has $c\equiv2n^2,\ b\equiv\pm2n^2$, respectively; both moduli divide $a$ and are coprime to $2n^2$. From $b^8=c^7-a^h$ each modulus divides $2n^2-1$. As $D,S$ are coprime, $a=DS$ divides $2n^2-1$. But $b/c<\sqrt3/2$ yields $3(m^2+n^2)^2-16m^2n^2=(3m^2-n^2)(m^2-3n^2)>0$, hence $a>2n^2$, contradiction.
- **$v=a$.** Reducing $a^8=c^7-b^h$ modulo $m$ gives $n^{14}(n^2-1)\equiv0$, and modulo $n$ gives $m^{14}(m^2-1)\equiv0$. Thus $m\mid n^2-1,\ n\mid m^2-1$, so $mn\mid D^2-1$. If $D^2\ge mn$, then $c=D^2+2mn\ge3mn$, so $b/c\le2/3$ and $a/c\ge\sqrt5/3$, contradiction. Consequently $0\le D^2-1<mn$ and $D=1$. Then $a^2=2c-1,\ b=c-1$, giving $c^7-b^h\ge c^7-(c-1)^7\ge c^6>16c^4>a^8$, also a contradiction.

The $338$ small-case pairs at $z=7$ are also checked in `verify.py`. The $z=7$ branch therefore needs $t\ge9$, so $z/(2+z/t)\ge63/25$. For $z\ge8$, the ratio is at least $z(z+1)/(3z+2)\ge36/13>63/25$, by $(z-8)(13z+9)\ge0$. With the same strict radical inequality $2\operatorname{rad}(abc)\le abc<c^{2+z/t}$, every hypothetical nontrivial primitive solution gives a coprime triple $A+B=C$ with $C>(2\operatorname{rad}(ABC))^{63/25}$. Thus the full primitive conjecture follows from the inclusive reverse bound at exponent $63/25$ (coefficient $2^{63/25}$). Neither the other $z=7$ cases nor a scaled version is asserted here.


## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. A. Granville and T. J. Tucker, [It’s as easy as $abc$](https://www.ams.org/notices/200210/fea-granville.pdf#page=4), *Notices Amer. Math. Soc.* **49** (2002), 1224–1231.
2. J. Browkin, [A weak effective $abc$-conjecture](https://doi.org/10.7169/facm/1229696557), *Funct. Approx. Comment. Math.* **39** (2008), 103–111.
3. A. Baker, [Experiments on the $abc$-conjecture](https://doi.org/10.5486/PMD.2004.3348), *Publ. Math. Debrecen* **65** (2004), 253–260.
4. S. Laishram and T. N. Shorey, [Baker’s explicit $abc$-conjecture and applications](https://doi.org/10.4064/aa155-4-6), *Acta Arith.* **155** (2012), 419–429.
5. M. Le, [A note on Jeśmanowicz’ conjecture concerning primitive Pythagorean triplets](https://doi.org/10.4064/aa138-2-3), *Acta Arith.* **138** (2009), 137–144.
6. L. Jeśmanowicz, [Kilka uwag o liczbach pitagorejskich](https://doi.org/10.14708/wm.v1i2.2796), *Wiad. Mat.* **1** (1956), 196–202.
7. T. Miyazaki, [On the conjecture of Jeśmanowicz concerning Pythagorean triples](https://doi.org/10.1017/S0004972709000471), *Bull. Austral. Math. Soc.* **80** (2009), 413–422.
8. H. Kitayama, H. Tagawa, and K. Urahashi, [Jeśmanowicz’ conjecture for non-primitive Pythagorean triples](https://doi.org/10.1007/s10998-022-00482-6), *Period. Math. Hungar.* **86** (2023), 442–453; online 2022.
