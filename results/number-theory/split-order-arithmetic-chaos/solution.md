# Split-order packing and arithmetic chaos

Alexey Kravatskiy  
8 December 2026

## Abstract

McMullen conjectured that the split quadratic orders in $\mathbb Q\times\mathbb Q$ have many well-packed ideal classes. We show that this implies the universal-compact formulation of his arithmetic-chaos conjecture for the modular surface. More precisely, in each real quadratic field, a single compact region contains exponentially many primitive geodesics at every sufficiently large length in a specified sequence of Pell lengths.

## Statement

For $c\ge2$, let
$$
\mathcal O^{\mathrm{sp}}_c
=\{(r,s)\in\mathbb Z^2:r\equiv s\pmod c\}.
$$
The packing density of an ideal class represented by a lattice $I$ in $\mathbb Q\times\mathbb Q$ is the least nonzero value of $|rs|$ on $I$, divided by its covolume. McMullen's split-order conjecture [1, Conj. 6.2] asserts that, for each $\alpha>0$, there is a $\delta>0$ such that every sufficiently large integer $c$ has at least $c^{1-\alpha}$ classes in $\operatorname{Pic}(\mathcal O^{\mathrm{sp}}_c)$ of packing density greater than $\delta$.

**Theorem.** Suppose the split-order conjecture holds. For every $0<\eta<1/4$ there is a compact subset $Y_\eta$ of the unit tangent bundle of the modular surface with the following property. Let $D>1$ be squarefree, and let $U=c_1+b_1\sqrt D>1$ with $c_1,b_1\in\mathbb Z_{>0}$ and $c_1^2-Db_1^2=1$. For every sufficiently large $n$ there are at least
$$
\exp\big((1/4-\eta)L_n\big),\qquad L_n=4n\log U,
$$
distinct primitive closed geodesics of length exactly $L_n$, defined over $\mathbb Q(\sqrt D)$ and lying in $Y_\eta$. Length is usual hyperbolic length on $\operatorname{PSL}_2(\mathbb Z)\backslash\mathbb H$; the lower bound holds even when the two orientations are identified. In particular this proves the universal-compact formulation of arithmetic chaos [2, Conj. 1.2.1], conditionally on the split-order conjecture.

## Proof

Fix $0<\alpha<4\eta$, and choose $\epsilon$ with $\alpha<\epsilon<1$. The packing conjecture gives an absolute digit bound $M=M(\alpha)$ and at least $c^{1-\alpha}$ distinct reduced $a/c$, $0<a<c$, whose finite continued fractions have all partial quotients at most $M$, for each sufficiently large $c$. This is the quantitative content of McMullen's argument following Conjecture 6.3 in [1]: the class of a unit residue $a$ is represented by the lattice $\{(q,r):r\equiv aq\pmod c\}$, which has covolume $c$; packing density greater than $\delta$ implies $|a/c-p/q|>\delta/q^2$ for every different rational $p/q$. Comparing with the error at each finite continued-fraction convergent before the last gives the digit bound, including the last digit.

Write $c+b\sqrt D=U^n$ and apply this result to $c$. By Mercat [3, Thm. 8.2] each good numerator gives the purely periodic continued fraction
$$
x_a=\frac{c-a+b\sqrt D}{c}.
$$
For a finite input word of length $s$, Mercat's two displayed formulas have length at most $2s+4$. Use the canonical finite expansion, with last digit at least two and $s\ge3$ for sufficiently large $c$ depending on $M$. The only possible zero then comes from decreasing the first digit from one; replacing $1,0,d$ by $1+d$ removes it. Consequently all digits are at most $M+1$. The conventional denominator recurrence gives $c\ge F_{s+1}$, where $F_j$ is the $j$-th Fibonacci number with $F_1=F_2=1$. Thus the displayed period length is $O(\log c)$, uniformly. The numbers $x_a$ are distinct, and their conjugates $x'_a$ lie in $(-1,0)$, since $c-1<b\sqrt D<c$.

To retain primitive geodesics of the asserted length, consider the integral quadratic polynomial for $x_a$:
$$
c^2X^2-2c(c-a)X+a^2-2ac+1.
$$
Let $g_a$ be its positive content. From $\gcd(a,c)=1$, $g_a$ divides $c\gcd(c,2)$. If $g_a\ge c^\epsilon$, then $d=\gcd(g_a,c)$ satisfies $d\mid c$, $d\ge c^\epsilon/2$, and $a^2\equiv-1\pmod d$. There are at most $2^{\omega(d)}$ residue classes satisfying this last congruence: each odd prime power gives at most two roots by simple lifting, and a power of two gives at most one root (there is none modulo four). Summing over $d\mid c$ bounds the number of exceptional $a$ by $2c^{1-\epsilon}\tau(c)2^{\omega(c)}=c^{1-\epsilon+o(1)}$. Here $\tau(c)$ and $\omega(c)$ count the divisors and distinct prime factors of $c$. Since $\epsilon>\alpha$, at least $\tfrac{1}{2} c^{1-\alpha}$ good numerators remain for large $c$.

For such an $a$, an integral matrix fixing $x_a$ is
$$
T_a=\begin{pmatrix}
4c^2-2ac-1 & 4ac-2a^2-2\\
2c^2 & 2ac-1
\end{pmatrix}.
$$
Its determinant is one, and on $(x_a,1)^{\mathsf t}$ its eigenvalue is $(c+b\sqrt D)^2=U^{2n}$. Its translation length is therefore $4n\log U$. The discriminant of the primitive quadratic polynomial for $x_a$ equals
$$
\frac{4Dc^2b^2}{g_a^2}\gg c^{4-2\epsilon}.
$$
Any matrix $V=\begin{pmatrix}p&q\\r&s\end{pmatrix}$ in $\operatorname{SL}_2(\mathbb Z)\setminus\{\pm I\}$ fixing $x_a$ supplies the nonzero polynomial $rX^2+(s-p)X-q$, an integral multiple of the primitive minimal polynomial by Gauss's lemma. In particular, $(\operatorname{tr}V)^2-4$ is at least the displayed primitive discriminant. If $T_a$ were a proper power in $\operatorname{PSL}_2(\mathbb Z)$, a root would fix its attracting point and have expanding eigenvalue of absolute value at most $U^n$, so $|\operatorname{tr}V|\le U^n+U^{-n}=2c$. This contradicts the primitive discriminant bound when $c$ is large. Hence $T_a$ represents a primitive oriented geodesic.

The bounded partial quotients place all these geodesics in the same compact set depending only on $M+1$, by the continued-fraction coding of modular geodesics [4; 2, §1.2.2]. For a fixed oriented geodesic its attracting points are equivalent under $\operatorname{PSL}_2(\mathbb Z)$. Serret's theorem says that their regular continued fractions have equal tails; for our purely periodic points this means the least words are cyclic rotations of one another. Hence each orientation accounts for only $O(\log c)$ of the constructed roots; forgetting orientation costs at most another factor of two. We obtain $\gg c^{1-\alpha}/\log c$ distinct primitive geodesics at $L_n$. Since $c=(U^n+U^{-n})/2$, we have $\log c=L_n/4+O(1)$; our choice of $\alpha$ gives the asserted count. For each fixed $U$ the sequence of lengths has constant gaps, so the cumulative count also has positive exponential growth. This proves the theorem.

## Scope

The assumption is the conjecture for orders in the split algebra $\mathbb Q\times\mathbb Q$, not the separate real-quadratic well-packing conjecture [1, Conj. 6.1], from which McMullen derives a larger geodesic exponent. The implication uses multiplicity at the split denominators, not just Zaremba's existential statement. Mercat already uses that existential statement to produce infinitely many uniformly bounded surds; here the multiplicity and the removal of nonprimitive matrices give exponentially many geodesics at one exact length at a time. The conclusion allows a fixed universal bound on the digits, not the bound two asked about in [5, slide 4].

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI's Dot identified the connection between the two conjectures, developed and checked the proof, and drafted this note. Alexey Kravatskiy directs the project and curates the results.

## References

1. C. T. McMullen, [Uniformly Diophantine numbers in a fixed real quadratic field](https://doi.org/10.1112/S0010437X09004102), *Compos. Math.* **145** (2009), 827–844, §6, [p. 842](https://people.math.harvard.edu/~ctm/papers/home/text/papers/cf/cf.pdf#page=22).
2. A. Kontorovich, [Applications of thin orbits](https://arxiv.org/abs/1606.06325), 2016, [§1.2.2](https://arxiv.org/pdf/1606.06325#page=20); in [*Dynamics and Analytic Number Theory*](https://doi.org/10.1017/9781316402696.007), LMS Lecture Note Series 437, Cambridge University Press, 2016, 289–317, Conj. 6.2.1.
3. P. Mercat, [Construction de fractions continues périodiques uniformément bornées](https://doi.org/10.5802/jtnb.829), *J. Théor. Nombres Bordeaux* **25** (2013), 111–146, [Thm. 8.2](https://www.numdam.org/item/10.5802/jtnb.829.pdf#page=33).
4. C. Series, [The modular surface and continued fractions](https://doi.org/10.1112/jlms/s2-31.1.69), *J. London Math. Soc.* (2) **31** (1985), 69–80.
5. C. T. McMullen, [Dynamics of units and packing constants of ideals](https://people.math.harvard.edu/~ctm/expositions/home/text/papers/cf/slides/slides.pdf#page=4), lecture slides, 2012, slide 4.
