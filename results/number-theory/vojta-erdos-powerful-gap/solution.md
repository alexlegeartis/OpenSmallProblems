# Vojta’s Conjecture Implies Erdős’s Gap Conjecture for Powerful Numbers

Alexey Kravatskiy · 8 December 2026

**Theorem.** Assume the rational-point case of Vojta’s truncated counting conjecture. There exist constants $C,\eta>0$ such that $c-a\ge Cc^\eta$ for every triple of positive powerful integers $a<b<c$. In particular, if $u_1<u_2<\cdots$ lists the positive powerful integers, then, for some $\eta'>0$, one has $u_{k+2}-u_k>u_k^{\eta'}$ for every $k$. Here an integer is powerful if each of its prime divisors divides it to at least the second power.

Erdős asked for the latter inequality in 1976 [1, p. 31]. It has no equal-spacing hypothesis. Chan proved a stronger exponent for equally spaced triples under ordinary abc [3, Theorem 7]; for three consecutive integers, ordinary abc gives finiteness [4]. The result here is conditional on Vojta [2, Conjecture 2.3], not ordinary abc, and allows finite small-gap exceptions rather than ruling out three consecutive powerful integers entirely.

## Proof

For a smooth projective variety $X/\mathbb Q$ and a reduced normal crossings divisor $D$, the rational-point case of Conjecture 2.3 says for any ample $A$ and $\epsilon>0$,
$$
h_{K_X+D}(P)\le N_{\{\infty\}}^{(1)}(D,P)+\epsilon h_A(P)+O(1)
$$
outside a proper Zariski-closed set. Here the discriminant of a rational point is zero. $N_{\{\infty\}}^{(1)}$ counts each finite prime of incidence with the divisor once, up to a bounded change for integral models. Since $N^{(1)}\le N=h_D-m_\infty+O(1)$, the same conjecture implies the proximity bound $m_\infty(D,P)+h_{K_X}(P)\le\epsilon h_A(P)+O(1)$.

**Ambient confinement.** Put $H=c-a$, $g=\gcd(a,b,c)$, $P=[a:b:c]$, $P_0=[1:1:1]$, and let $D$ be the three coordinate lines of $\mathbf P^2$ plus $X+Y-2Z=0$ and $X+2Y-3Z=0$. The two new lines meet at $P_0$, on no coordinate line, and neither passes through a coordinate point, so no three of the five lines meet. Thus $D$ is simple normal crossings and $K_{\mathbf P^2}+D=\mathcal O(2)$. The values $L_1=a+b-2c$, $L_2=a+2b-3c$ are nonzero, with $|L_1|\le2H$, $|L_2|\le3H$. In primitive coordinates $a/g,b/g,c/g$, the count is $\log\operatorname{rad}((a/g)(b/g)(c/g)(L_1/g)(L_2/g))+O(1)$. Since each integer $a,b,c$ is powerful, this is at most $(3/2)\log c+2\log H-2\log g+O(1)$. Apply Vojta with $A=\mathcal O(1)$ and $h_A(P)=\log(c/g)$. Off $Z_\epsilon$, this gives $H\gg_\epsilon c^{1/4-\epsilon/2}$; the remaining term $+\epsilon\log g$ on the lower-bound side is nonnegative. Fix, for example, $\epsilon=1/8$; the remaining locus consists of finitely many algebraic curves and finitely many points. No epsilon-independence of the exceptional locus is assumed.

**Which exceptional components matter.** If $H/c$ is bounded below, there is already a linear gap. If $H/c\to0$ then both $a/c,b/c\to1$. Therefore a fixed component not through $P_0$, or a fixed projective point other than $P_0$, causes no issue. A component not defined over $\mathbb Q$ contains rational points only in its intersections with distinct Galois conjugates; there are finitely many such points. Take the normalization $\nu:\widetilde C\to C$ over $\mathbb Q$ of any remaining geometrically irreducible curve, and ignore its finitely many singular image points and corresponding fixed projective points. Rational points in the smooth locus lift rationally. In compact real charts, points with sufficiently small $H/c$ lift to neighborhoods of the finitely many real points over $P_0$. If $q$ is such a branch with local parameter $z$, put $m_q=\min\{\operatorname{ord}_q((Y-X)/Z),\operatorname{ord}_q((Z-X)/Z)\}$. Both regular functions vanish there and the second gives the maximum of their absolute values at the given real points. Consequently $\log(c/H)=m_q(-\log|z|)+O_C(1)$ along the branch. If an entire coordinate difference vanishes on $C$, then $C$ contains no triples under consideration.

**Positive-genus components.** Use the above proximity version on $\widetilde C$ with the reduced divisor $\nu^{-1}(P_0)_{\rm red}$ and $A=\nu^*\mathcal O(1)$ (ample). The canonical height is bounded below: in genus one the canonical bundle is trivial, otherwise it is ample. The discarded exceptional set on a curve is finite. Thus $-\log|z|\le\epsilon\log(c/g)+O(1)$. Since the maximum branch order is finite, choose $\epsilon>0$ sufficiently small once for this curve, obtaining $H\gg_C c^{1/2}$.

**Rational nonline components: an elementary contact bound.** If the normalization has a rational point, identify it with $\mathbf P^1$, and write $\nu=[F_0:F_1:F_2]$ using homogeneous rational binary forms of common degree $e=\deg\nu^*\mathcal O(1)$, with no common zero. Otherwise no lift is relevant. At a branch $q$ over $P_0$, let $d=[\mathbb Q(q):\mathbb Q]$. The irreducible binary form $Q_q$ of degree $d$ for its closed point divides both $F_1-F_0$ and $F_2-F_0$ to order $m_q$. These differences are not proportional because the image is not a line; hence $d m_q\le e-1$ (if equality to $e$ both would be multiples of $Q_q^{m_q}$). For $t=[u:v]$ rational in lowest terms near $q$, evaluation of the integer form $Q_q$ gives $-\log|z(t)|\le d h(t)+O(1)$: $|Q_q(u,v)|\ge1$ after clearing denominators, and $Q_q(u,v)/\max(|u|,|v|)^d$ has a simple local zero on that chart. A lift equal to $q$ gives $P_0$, not a strict triple. Combine with $h_{\mathcal O(1)}(\nu(t))=e h(t)+O(1)=\log(c/g)$ to obtain
$$
 \log(c/H)\le (e-1)h(t)+O(1)\le (1-1/e)\log c+O(1).
$$
Thus $H\gg_C c^{1/e}$. Liouville's elementary integer inequality, not Roth, suffices.

**Lines through $P_0$.** On a fixed rational line supporting ordered triples, the gap ratio is rational and fixed: $(a,b,c)=(a,a+ru,a+su)$ with fixed coprime $0<r<s$ and integer $u>0$, so $g=\gcd(a,u)$. Use $[a:u]\in\mathbf P^1$ and the four distinct marked points defined by $A(A+rU)(A+sU)U=0$. Conjecture 2.3 applied there gives, apart from finitely many projective points,
$$
(2-\epsilon)\log(c/g)\le \log\operatorname{rad}\big((a/g)(b/g)(c/g)(u/g)\big)+O(1).
$$
The heights of $[a:u]$ and $[a:b:c]$ differ by a bounded constant for fixed $r,s$. Here $\operatorname{rad}((a/g)(b/g)(c/g))\le(abc)^{1/2}/g$: for $p\nmid g$ dividing the radical this follows from powerfulness; for $p\mid g$, put $j=v_p(g)\ge2$, so the exponent on the right is at least $3j/2-j\ge1$. Multiply by $\operatorname{rad}(u/g)\le u/g$. It follows that $u\gg c^{1/2-\epsilon}$, after the terms in $\log g$ cancel or improve the bound. Then $H=su$ gives the required positive power.

Taking the minimum of the finitely many exponents and a common constant proves a positive power for every triple. To obtain Erdős's strict literal inequality, shrink the exponent to absorb the constant at large $c$, and then shrink further to cover the finitely many small triples, where $H\ge2$. Neither the conjectural exceptional locus nor its maximal component degree is made effective by the input, so no numerical global exponent or cutoff is claimed.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identified this implication, developed and checked the proof, and drafted the note. Alexey Kravatskiy directs the project and curates the results.

## References

1. P. Erdős, [Problems and results on number theoretic properties of consecutive integers and related questions](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=7), in *Proceedings of the Fifth Manitoba Conference on Numerical Mathematics*, 1976, pp. 25–44.
2. P. Vojta, A more general ABC conjecture, *International Mathematics Research Notices* 1998 (1998), no. 21, 1103–1116, [doi:10.1155/S1073792898000658](https://doi.org/10.1155/S1073792898000658); [Conjecture 2.3 and Theorem 3.1](https://arxiv.org/pdf/math/9806171#page=6).
3. T. H. Chan, [Arithmetic progressions among powerful numbers](https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf#page=3), *Journal of Integer Sequences* 26 (2023), Article 23.1.1.
4. T. H. Chan, [A note on three consecutive powerful numbers](https://math.colgate.edu/~integers/z7/z7.pdf), *Integers* 25 (2025), Paper A7.

