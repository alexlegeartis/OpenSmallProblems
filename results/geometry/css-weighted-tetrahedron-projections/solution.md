# A non-coordinate extremal projection of a weighted tetrahedron

**Alexey Kravatskiy · 8 December 2026**

**Abstract.** The second covering minimum of the weighted tetrahedron $S(1,1,t,t)$ is $1/2+1/(1+t)$ for every $t\ge1$. For $t>1$ this strictly exceeds the largest coordinate covering radius. A non-coordinate quotient attains the exact value, refuting Codenotti, Santos and Schymura's Conjecture 5.3.

**Question.** Are the covering minima of every weighted standard terminal simplex attained by coordinate projections? Codenotti, Santos and Schymura posed this as Conjecture 5.3 in their 2019 preprint, published online in 2021 and in the 2022 journal issue. Krivokuća restated it in January 2026.

**Answer.** No. For weights \((1,1,t,t)\), \(t>1\), the second covering minimum is exactly \(1/2+1/(1+t)\), strictly above the best coordinate projection's \((t+2)/(2t+1)\). At \(t=2\), the two numbers are \(5/6\) and \(4/5\).

## The extremal quotient

Write \(S(\omega)=\operatorname{conv}(-\omega_0\mathbf1_d,\omega_1e_1,\ldots,\omega_de_d)\). The \(j\)th covering minimum is the least dilate whose lattice translates meet every affine subspace of codimension \(j\). By Kannan–Lovász's quotient characterization, it is the largest covering radius among the corresponding rank-\(j\) lattice quotients.

The integral map \(\pi(x_1,x_2,x_3)=(-x_1,x_1-x_2-x_3)\) sends \(\mathbb Z^3\) onto \(\mathbb Z^2\) and \(S(1,1,t,t)\) onto
\[
Q_t=\operatorname{conv}\{(-1,1),(1,1),(0,-t)\}.
\]
The horizontal section of \(\lambda Q_t\) at \(s\in[-\lambda t,\lambda]\) is an interval with center \(0\) and half-width \((s+\lambda t)/(1+t)\). At each height modulo \(1\), the top representative in \((\lambda-1,\lambda]\) gives the widest section, if there is any. That section covers all horizontal coordinates modulo \(1\) precisely when its half-width is at least \(1/2\). This holds at every height when \(\lambda=1/2+1/(1+t)\). For a smaller \(\lambda\), choose a height just above \(\lambda-1\), where either no section is available or the half-width is less than \(1/2\). Thus \(\mu(Q_t,\mathbb Z^2)=1/2+1/(1+t)\).

The largest coordinate radius is that of \(S(1,1,t)\), namely \((t+2)/(2t+1)\) by Codenotti–Santos–Schymura, Theorem 1.4 and equation (13). The difference is \((t-1)/(2(t+1)(2t+1))\).

## Upper bound for all rank-two quotients

We use the following triangle inequality: for \(T=\operatorname{conv}(\omega_0p_0,\omega_1p_1,\omega_2p_2)\) containing \(0\) in its interior, with \(p_i\) primitive vectors of the lattice and \(b_i\) the origin's barycentric coordinates,
\[
\mu(T)\le \frac12\sum_i \frac{1-b_i}{\omega_i}.
\]
Here is a short proof. Set \(c_i=1/\omega_i\) and choose a positive integral relation \(\sum_i\alpha_i p_i=0\). For \(x=\sum_i a_i p_i\), subtracting the integer parts of \(a_i+\alpha_i s\) in the directions \(p_i\) shows \(x\) is covered at scale \(F(s)=\sum_i c_i\{a_i+\alpha_i s\}\). The braces denote fractional parts. The slope of this periodic function between jumps is \(D=\sum_i c_i\alpha_i\). The net change of \(F^2/2\) over a period gives
\[
\sum_s J_sF(s)=D\int_0^1F(s)\,ds-\tfrac12\sum_sJ_s^2
\]
for the positive combined jump sizes \(J_s\). Their sum is \(D\) and their squares sum to at least \(\sum_i\alpha_i c_i^2\). Since \(F\) has mean \(\tfrac12\sum_i c_i\), some post-jump value is at most \(\tfrac12\sum_i c_i(1-\alpha_i c_i/D)\). The origin's barycentric coordinates are \(b_i=\alpha_i c_i/D\), proving the inequality.

In an arbitrary rank-two quotient, denote the images of \(e_1,e_2,e_3\) by \(q_1,q_2,q_3\), and put \(q_0=-q_1-q_2-q_3\). The image polygon is \(Q=\operatorname{conv}(q_0,q_1,tq_2,tq_3)\). Call \(q_0,q_1\) short and \(tq_2,tq_3\) long, according to their weights. Any nonzero short point has primitive radial length at least \(1\), and a long point at least \(t\).

- **Antipodal pair.** The line section through the pair has lattice length at least the sum of their two weights. The other two unweighted vectors project to opposite nonzero lattice vectors on the one-dimensional quotient, and its interval has length at least the sum of their weights. The covering scales of the section and quotient add as an upper bound, by covering in the quotient and then along the line. Thus the total is at most \(2/(1+t)\) for a mixed pair, or \(1/2+1/(2t)\) otherwise.
- **A triangle with at most one short point.** If the triangle contains \(0\) in its interior, the triangle inequality gives at most \(\tfrac12(1+1/t)\), since the three coefficients \(1-b_i\) sum to \(2\) and none exceeds \(1\).
- **Dependent short vectors.** Removing zero vectors and taking a minimal positive relation gives either an antipodal pair or a triangle containing \(0\) in its interior. The triangle cannot use two dependent vectors, so the previous cases suffice.

If \(q_0,q_1\) are independent, use them as a basis and write \(q_2=(u,v)\), \(q_3=(-1-u,-1-v)\). If one of the long rays is in the closed negative quadrant, one such ray has coordinate sum at most \(-1\). Indeed, if the first candidate's sum is greater than \(-1\), both coordinates are greater than \(-1\), so the other ray has both coordinates negative and sum less than \(-1\). A zero coordinate gives an antipodal pair. Otherwise the chosen ray gives a triangle with both short points and \(0\) in its interior. The linear functional equal to \(1\) at the short points is at most \(-t\) at the long point, so its barycentric coordinate \(b\) at \(0\) is at most \(1/(1+t)\). The triangle bound gives
\[
\mu(Q)\le \frac{1+1/t}{2}+\frac{1-1/t}{2}b
\le\frac12+\frac{1}{1+t}.
\]

If neither long ray is in the closed negative quadrant, exchange coordinates if needed so \(u>0\) and \(v<-1\). Then
\[
(-1-v)q_2+(-v)q_3=(v-u)q_0 .
\]
The left coefficients are positive and the right coefficient is negative. The two long rays are independent, so they form a triangle containing \(0\) with the single short point \(q_0\). Its bound was proved above. This completes the upper bound for every quotient and hence the exact formula.

## References

1. G. Codenotti, F. Santos, and M. Schymura. [The covering radius and a discrete surface area for non-hollow simplices](https://doi.org/10.1007/s00454-021-00330-3). *Discrete & Computational Geometry* **67** (2022), 65–111. Preprint 2019; published online 17 November 2021.
2. K. Krivokuća. [Upper bounds on covering minima of convex bodies](https://arxiv.org/abs/2601.15173v1). arXiv:2601.15173v1, 21 January 2026.
3. R. Kannan and L. Lovász. [Covering minima and lattice-point-free convex bodies](https://annals.math.princeton.edu/1988/128-3/p06). *Annals of Mathematics* **128** (1988), 577–602.

## AI Usage

This note is part of OpenSmallProblems. OpenAI's Dot identified the weighted covering-minimum question, developed and checked the arguments, and helped prepare the manuscript. Alexey Kravatskiy directs the project and curates its results.
