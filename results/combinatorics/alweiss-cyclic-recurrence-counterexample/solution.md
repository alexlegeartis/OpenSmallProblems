# Polynomial obstructions and cyclic progression colorings

**Alexey Kravatskiy · 7 December 2026**

We answer Question 3.3 of Ryan Alweiss's *New Obstacles to Multiple Recurrence* in the negative. The proof transfers his integer recurrence example to finite cyclic groups; it does not assert that his original infinite construction is itself defined over a fixed finite field.

## Theorem

Write \(\mathbb T=\mathbb R/\mathbb Z\). There is an integer \(C\) such that, for every pair of positive integers \(k,d\) and every \(\varepsilon>0\), some finite nonempty \(F\subset\mathbb N\) has the following properties for every integer \(N>4\max F\).

1. The hypergraph on \(\mathbb Z/N\mathbb Z\) with edges \(\{x,x+s,x+2s\}\), \(s\in\bar F\), is \(C\)-colorable.
2. For any \(k\) polynomials \(P_i\) over \(\mathbb Z/N\mathbb Z\), of degree at most \(d\) and with zero constant terms, there is \(s\in F\) with
   \[
   \max_{i\le k}\left\|P_i(\bar s)/N\right\|_{\mathbb T}<\varepsilon.
   \]
   Any integer representative of a residue may be used in this quotient modulo one.

## Proof

[Alweiss, Theorem 1.14 and Definitions 1.8 and 1.10](https://arxiv.org/pdf/2511.21680v4#page=5), give \(S\subset\mathbb N\) and a fixed \(r\)-coloring \(c\) of \(\mathbb N\) having no monochromatic three-term progression of difference in \(S\). For every finite family of ordinary real polynomials with zero constant terms, the values of all polynomials are simultaneously arbitrarily close to zero modulo one at some \(s\in S\). This is the ordinary-polynomial special case of nil-Bohr recurrence in every degree: one may apply recurrence to the individual monomials at tolerance \(\varepsilon/d\) and use the torus triangle inequality.

Fix \(k,d,\varepsilon\). The open sets
\[
 U_s=\left\{(\alpha_{ij})\in\mathbb T^{kd}:
     \max_{i\le k}\left\|\sum_{j=1}^d s^j\alpha_{ij}\right\|_{\mathbb T}
       <\varepsilon\right\}\qquad(s\in S)
\]
cover the compact coefficient torus. Let \(F\subset S\) index a finite subcover and put \(D=\max F\).

For \(N>4D\), color the representatives \(0\le x<N\) by \((c(x+1),\mathbf1_{2x\ge N})\). If \(x+2s<N\), the three vertices lift to an integer progression, which is not monochromatic in \(c\). Otherwise the first representative satisfies \(x\ge N-2s>N/2\); the last representative \(x+2s-N\) is below \(2s<N/2\). The extra coloring bit separates them. As \(0<s<N/4\), the three vertices are distinct. Thus \(C=2r\) works, independently of all parameters.

Lift the nonconstant coefficients of \(P_i\) to integers \(b_{ij}\). The class of \(P_i(\bar s)/N\) equals \(\sum_{j=1}^d s^j (b_{ij}/N)\) in \(\mathbb T\). The property of \(F\) applied to \(\alpha_{ij}=b_{ij}/N\bmod1\) proves the second conclusion.

## Consequence for the stated question

With \(k=m,\ d=\max(2,m),\ \varepsilon=1/m\), obtain \(F_m\) and choose increasing odd primes \(p_m>4\max F_m\). Any proposed uniform integer \(K\) must work at \(m\ge K\). Pad any list of \(K\) quadratics by zero polynomials. There is \(s\in F_m\) with all \(K\) normalized values of norm \(<1/m\le1/K\), so its reduction is outside the proposed covering union of the \(K\) sets. This refutes [Question 3.3](https://arxiv.org/pdf/2511.21680v4#page=17). It does not address Question 3.4 (fixed characteristic, growing dimension) or the first-order Katznelson question.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI's Dot identified the finite cyclic question, developed the transfer from the integer theorem, checked the quantifiers, and drafted this note. Alexey Kravatskiy directs the project and curates the results.

## References

1. R. Alweiss, *New Obstacles to Multiple Recurrence*, [arXiv:2511.21680v4](https://arxiv.org/abs/2511.21680v4), 8 November 2026 (first posted 26 November 2025). [Theorem 1.14](https://arxiv.org/pdf/2511.21680v4#page=5); [Question 3.3](https://arxiv.org/pdf/2511.21680v4#page=17).
