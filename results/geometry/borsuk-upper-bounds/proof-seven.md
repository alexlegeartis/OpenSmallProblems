---
title: "Proof Appendix: Forty-Four Pieces in Dimension Seven"
author: Alexey Kravatskiy
date: 6 December 2026
documentclass: article
fontsize: 11pt
geometry: [left=0.8in, right=0.8in, top=0.72in, bottom=0.72in]
hyperrefoptions: hidelinks
---

For every bounded diameter-one subset of seven-dimensional Euclidean space, 44 sets of strictly smaller diameter suffice. This is the proof appendix to [Improved Borsuk Upper Bounds in Low Dimensions](note.pdf), Theorem 5. The proof uses the acute six-dimensional angular cover in Theorem 4 of that note. The intermediate eight-contact case in the final section closes the gap left by the preceding radius ranges.

The companion exact checkers can be replayed with Node.js:

```sh
for f in verify-seven/*.cjs; do
  node "$f" || exit
done
```

# Angular cover with forty-three labels

**Theorem.** \(K(6,1/10)\le43\), where \(K(m,\mu)\) is the smallest number of closed covering sets of \(S^{m-1}\) with pairwise products at least \(-\mu\) inside each label. Consequently every bounded diameter-one \(X\subset\mathbb R^7\) of circumradius at most \(9/14\) admits a strict 44-part partition. This step alone only covers a restricted interval; Section 4 completes the unconditional bound on \(b(7)\).

## Starting angular cover and notation

Use the prior acute six-dimensional 44-label cover with original signed axes of weight 2 and even sign words, followed by transfers from negative halfcube tails with \(B=2\). Its proof and the six-dimensional parity exception are in the acute-block note. Recall the properties used here. Every old halfcube label works in its signed frame, all coordinates nonnegative except possibly one negative of magnitude \(g\); every other magnitude is then at least \(g\), and the sum \(W\) of positives satisfies
\[
 W-2b\ge2g\qquad \text{at every positive coordinate }b .
\tag{1}
\]
Every such label also obeys \(2|x_i|\le S_x\), with \(S_x\) the signed sum, from weight-two axes. An old signed axis label contains (Q) original members normalized to axial coordinate 1, all tail magnitudes \(\le1\), where tail minimum \(c\) and sum \(W\) satisfy \(W-2c\le1\). It also contains (P) transfers whose axial coordinate \(b\ge2+\sum p_i=2+P\) and whose five tails have magnitudes \(1+p_i\), \(p_i\ge0\), with odd full sign parity. At zero-negative-coordinate transfers the tail \(\ell_1\) norm is instead at most the axial coordinate; these can be grouped with (Q), since all their coordinatewise/difference inequalities used below hold. Each original axis label is already acute.

Put \(m_0=1/10\), \(h=17/25\). All signs and minima can be chosen inclusively at ties. Delete the \(+e_1\) label. Call any halfcube label with sign \(+\) at position 1 a plus label, and the others minus labels.

## Rules and checks for halfcube labels

**Deleting the plus axis.** For each point of the deleted label, match the sign word if even; if odd flip a least-magnitude tail coordinate, obtaining a plus halfcube label. Call such a moved vector \(u\). In its new signed frame \(u_1\ge |u_i|\), and it has at most one negative, at a least tail magnitude. The \(u\)'s were previously in a single acute label.

In an old plus halfcube label, keep points with signed first coordinate \(\ge -m_0\) (unit vectors). They pair with all new \(u\)'s at angle defect at most \(m_0\). If the old point has negative first coordinate \(-\delta\), \(\delta\le m_0\), a nonnegative \(u\) gives product \(\ge-\delta u_1\). An odd \(u\) of negative tail magnitude \(e\) opposite old positive coordinate \(b\) gives at least \(-\delta u_1+e(W-2b)\ge-\delta\) by (1). When the old point's first coordinate is nonnegative, the only nontrivial case is distinct negative tails of \(u\) and the old point. Write the old negative magnitude as \(g\) at coordinate \(j\), with positive coordinate \(b\) opposite the negative \(u\) of magnitude \(e\); among the common positives the first coordinate contributes an extra \((u_1-e)y_1\). Hence the product is at least
\[
 -u_jg+e(W-2b)+(u_1-e)y_1
 \ \ge -u_jg+2eg+(u_1-e)g\ge0.
\]
If only the old point is negative at a tail coordinate \(j\), the first product pays \(-u_jg\); if only \(u\) is negative, use the lower region's \(2|y_i|\le S_y\). The other cases are automatic.

**Moving old plus labels with a substantial negative first coordinate.** For a point with signed first coordinate \(-\delta\), \(\delta\ge .1\), let \(r\) be its largest tail magnitude. If \(r\ge h\), move to that signed tail axis (type X-axis). Otherwise (\(r\le h\)) flip the sign of its first coordinate and also the sign of a least-magnitude tail, thus moving it to a minus halfcube label (type X-core). In this new frame it has signed first coordinate \(\delta\ge .1\), one negative tail magnitude \(e\), and other tails of magnitude at least \(e\ge\delta\), all positive. Its tail sum of magnitudes still satisfies \(W_x-2b\ge2\delta\) at every tail magnitude \(b\), by (1) in its old label.

Two X-core directions of the same minus label with distinct negative positions (the other case is immediate) have product at least
\[
 \delta\delta'+ef+fJ_{\delta}(e,u)+eJ_{\delta'}(f,v),\qquad
 J_{\delta}(e,u)=\sqrt{1-\delta^2-u^2-3e^2}-u ,
\tag{2}
\]
where \(u,v\) are the respective positive tail coordinates opposite each other's negatives, and \(e,f\) the negative magnitudes. Indeed, the three common positive products sum to at least \(f\sum x_{\rm common}+e\sum y_{\rm common}-3ef\). The sum of three common \(x\) coordinates is at least \(2e+\sqrt{1-\delta^2-u^2-3e^2}\), by placing all squared excess above \(e\) in one coordinate. The same holds for \(y\). With \(D=1/\sqrt6\), one has \(.1\le\delta,\delta'\le D\). For fixed \(\delta,e\), minimize \(J\) at \(u=\min(h,\sqrt{1-\delta^2-4e^2})\). Put \(E(\delta)=\frac12\sqrt{1-\delta^2-h^2}\) and \(L_h(\delta)=2E(\delta)-h\). For \(e\le E\), this minimized \(J\) is \(\sqrt{1-\delta^2-h^2-3e^2}-h\), concave, and for \(e\ge E\) it is \(e-\sqrt{1-\delta^2-4e^2}\), increasing. In particular \(J+e\ge L_h(\delta)\ge-\delta/3\), the latter following by squaring \(1-\delta^2-h^2\ge(h-\delta/3)^2\) over \([0,D]\) (a concave quadratic, check endpoints). For fixed \(f\ge .1\), (2) increases as a function of \(e\) above \(E\): the derivative of \(J\) is at least 1, and \(f+J_{\delta'}(f,v)\ge-\delta'/3\); using \(J'\ge1+4E(D)/h>2\) gives a strict positive derivative. On \([0,E]\) the expression is concave, so use \(e=0\) or \(E\). If \(e=0\), the bound is \(\delta\delta'+f L_h(\delta)\ge\delta(\delta'- f/3)>-.021\), since \(f\le1/\sqrt5<.448\). If \(e=E>.30\), repeat in \(f\), and the nonzero corner is
\[
 \delta\delta'+3E(\delta) E(\delta')-h(E(\delta)+E(\delta')).
\]
It is concave in each of \(\delta,\delta'\) separately on \([.1,D]\), since \(3E(D)>h\). At the four corners it is respectively \(>-.089,>-.082,>-.082,>.030\) (the accompanying angular checker verifies these bounds). Hence every X-core/X-core pair passes.

**Old minus halfcube directions and new X-core points.** If the old point has negative first coordinate \(-g\), the mixed product is at least \(g(2e-\delta)\ge0\) by (1). Otherwise write its signed first coordinate as \(A\ge0\). Normalize the largest positive tail coordinate to 1 (this largest exists in the nonzero old cone). If it has an actual negative tail of magnitude \(g>0\), let \(C_*\) be the sum of its three other positive tail entries besides the largest; set \(T=C_*-2g\), \(L=T+g=C_*-g\). If all coordinates are nonnegative, use \(g=0\) and let \(T=L\) be the sum of the four other tails. In the odd case \(T\ge g\), \(A\ge g\); in both cases \(A+T\ge1\), by (1) or its nonnegative original-axis comparison. For a comparison to an X-core whose negative is opposite a smaller positive rather than the chosen largest, replacing that positive by the largest in the lower bound only weakens the estimate. If the two negatives coincide the comparison is nonnegative. Otherwise writing the old common positive entries as \(g+p_i\) gives the lower bound
\[
 x\cdot y\ge \delta A-e(1-T)+g(2E(\delta)-h).
\tag{3}
\]
For \(g=0\) this follows directly from lower bounds \(e\) for the other tail coordinates. For \(g>0\) use the same common-coordinate sum estimate as for (2) at the \(x\) coordinate opposite the negative of \(y\), to get \(J+e\ge2E(\delta)-h\). The function \(\delta A+g(2E(\delta)-h)\) increases on \([.1,D]\): its derivative is \(A-g\delta/\sqrt{1-\delta^2-h^2}\ge0\). Also \(2E(.1)-h>.045\) and \(e\le1/\sqrt5<.448\). Keep this old minus direction if
\[
 1-T\le .22(A+\|y\|)+.10g.
\tag{4}
\]
Equation (3) then gives \(x\cdot y\ge-.1\|y\|\), because \(.448\cdot .22<.1\) and \(.448\cdot .1<.045\). Otherwise move the old direction (call it Y) to its signed max-tail axis if \(A\le6/5\), and to signed \(-e_1\) if \(A\ge6/5\). For closure allow equality (4) also in the moved part. These piecewise rules are all weak continuous tests on a finite union of coordinate/sign cases; the unit sphere is compact.

## Checks for all enlarged axis labels

For every Y, (the reversed) (4), \(A+T\ge1\), and \(\|y\|\ge1\) imply \(T\le28/39<.718\). Also \(g<.51\): if \(g\ge.51\), use \(T\ge g\), \(A\ge g\), \(\|y\|\ge\sqrt{1+5g^2}>1.51\) in the reversed test, contradiction \(T\le .5046<.51\). For all such Y their absolute tail other than first and the chosen positive max-tail coordinate has sum \(R_Y^{(1)}=T+3g\) (odd) or \(T\) (even), and its squared norm is at most \(T^2+3g^2\). This follows by writing the four remaining tail magnitudes as \(g+p_i\) with \(P=\sum p_i=T-g\) (for even set \(g=0,P=T\)).

* **X-axis/X-axis**: their signed axes agree, and their physical first coordinates both negative. Cauchy–Schwarz on the other four coordinates gives product at least \(2(h^2+.1^2)-1=-.0552\). An old Q direction is nonnegative against X-axis because the new tail sum \(\le \delta+2\sqrt{1-r^2-\delta^2}<3r\) and each magnitude \(\le r\), so its adverse product against Q, by Q's minimum-tail decomposition, is at most \(\max(r,\sum |x_{\rm tail}|/3)=r\). Against any old P direction, both have odd parity, and tails match in at least one sign; this pays at least \(2\delta\) off the baseline tail sum. Thus adverse product is at most \(2\sqrt{1-r^2-\delta^2}-\delta+Pr\le (2+P)r\), using \(\sqrt{1-h^2-.1^2}<.73\).
* **Y/Y in the same tail axis**: both physical first signs are negative. Write \(g+p_i,g'+p_i'\) for the remaining four residual magnitudes of the respective Y directions. Their adverse inner product is at most \(TT'+3gg'\) by expanding and bounding \(\sum_i p_i p_i'\le PP'\). Since \(AA'\ge gg'\), their raw product including axis and first coordinate is at least \(1-TT'-2gg'>-.04\).
* **X-axis/Y in a tail axis**: the raw product with unit X-axis is at least \(h+.1A-.73\sqrt{T^2+3g^2}\). For \(g\le.45\), use \(\sqrt{T^2+3g^2}<1.06\) (giving \(>-.1\)); for \(g>.45\), use \(A>.45,\ \|y\|>1.4,\ \sqrt{T^2+3g^2}<1.14\) (giving \(>-.1\|y\|\)).
* **Old Q/Y in a tail axis**: write \(c\) for the Q tail minimum and \(u\) for its absolute first coordinate. Its other four tail excesses over \(c\) have sum at most \(1-u-2c\), so adverse product is at most \(1+(A-1)u+c(R_Y^{(1)}-2)\) because every residual Y magnitude \(\le1\). In all cases \(R_Y^{(1)}<2.035\): apply the badness inequality with \(A\ge g,\ \|y\|\ge\sqrt{1+5g^2}\) to get \(R_Y^{(1)}\le1+2.68g-.22\sqrt{1+5g^2}\), increasing on \([0,.51]\), then use the endpoint. If \(A\le1.15\), the normalized adverse deficit is at most \(.15/2+.035/3<.1\): \(\|Q\|\ge\sqrt{1+u^2}\) and when \(A>1\) also \(\|y\|\ge\sqrt2\). If \(A\ge1.15\), use \(\|y\|>1.5\) and the badness inequality to get \(R_Y^{(1)}\le1-.22(1.15+1.5)+2.9(.51)<2\). Then the deficit is at most \(.20/2=.1\).
* **Old P/Y in a tail axis**: baseline adverse up to \(A+L\): in the odd case at least one tail sign match pays \(2g\); in the even case the residual sum is \(L\) directly. Extra \(p_i\)'s cost at most \(P+(A-1)_+p_1\). The raw adverse deficit is thus at most \((A+L-2)_++(A-1)_+p_1\). Here \(A+L-2\le .78A+.90g-1-.22\|y\|\le .175\), and \(\|P\text{-vector}\|\ge (3+2p_1)/\sqrt2\). The intercept \(.175<(3/\sqrt2)\cdot .1\) and the slope \(.20\le\sqrt2\cdot.1\|y\|\) when \(A>1\) verify the normalized bound.
* **Y in signed \(-e_1\) axis**: then \(A\ge1.2\), so the badness criterion gives \(T<.393\) using \(\|y\|>1.56\); also \(g\le T\). Its adverse product against old Q is at most 1 (largest tail 1, total tail \(1+T+3g<3\)), against old P at most \(1+T+g+P<(2+P)A\) (the odd case uses a mandatory sign match among the five tails). Between two such Y, if both are odd, expand their five tail magnitudes as \(g+p_i\) and \(g'+p_i'\) and use tail parity to pay \(2gg'\). The increment products are at most \((1-g)(1-g')+(T-g)(T'-g')\) by rearranging their largest entries together, then multiplying the residual sums. Altogether the adverse tail product is at most \(1+TT'+gg'<1.31<AA'\). If at least one is even then it is at most \(1+TT'<1.16<AA'\) by the residual maximum/sum bounds, aligning their largest entries to get the upper bound. These pairs are acute.

All labels now have defect at most .1 and there are 43 of them.

## Radius-adjusted lens

For any compact diameter-one set of circumradius at most \(R=9/14\), the usual enclosing-ball contact enlargement gives the lens \(B(0,R)\cap B(Re_7,1)\). On the lower portion use the 43 angular cones; the upper cap is a separate 44th set. Put \(t_0=\sqrt{R^2-1/4}\), \(b_0=(1-2R^2)/(2R)\), and \(B=\sqrt{R^2-b_0^2}=t_0/R=4\sqrt2/9\). The usual opposite-height rectangle bound on squared distance is \(2R^2+2\alpha b+2\mu\sqrt{R^2-\alpha^2}\sqrt{R^2-b^2}\) for \(\alpha\le t_0,b\le b_0\); it has no positive interior critical point, and the outside edges increase to \((t_0,b_0)\), as the direct endpoint derivative comparisons verify. Deeper negative heights reduce the bound by the second-ball constraint. The corner is \(2R^2+(1-2R^2)B+\mu B<1\), since \((17/98)(9/(4\sqrt2)-1)>.1\) by squaring \(81/(32)>(134/85)^2\). Same-sign bound \(2R^2(1+\mu)<1\) also holds. Thicken slightly above \(t_0\) by continuity (or the explicit radial projection argument in [Tolmachev, Proposition 3.3](https://arxiv.org/html/2611.16775v1#S3.SS2)) to make the added cap diameter strictly less than one, with all 43 lower diameters still strict.

## Sharpening the lower-radius endpoint to \(651/1000\)

In the same 43-label construction, replace \(m_0\) by \(\mu=17/200=.085\), \(h=84/125=.672\), and the Y axis cutoff \(6/5\) by \(117/100=1.17\). Keep all old structure, including (1) and the formulas (2),(3). The X-core corners become \(>-.082,>-.080,>-.080,>.037\), and \(\sqrt{1-h^2-\mu^2}<.736\); the derivative and concavity proof is unchanged. For the latter use \(E(D)>.30\), \(L_h(\delta)\ge-\delta/3\), and the first product for two X-axis \(2(h^2+\mu^2)-1=-.082382>-\mu\).

Use the Y safe test \(1-T\le c(A+\|y\|)+d g\), with \((c,d)=(.189,.14)\) for \(g\le.25\) and \((.23,.17)\) for \(g\ge.25\). At the boundary, either sign of the acceptable condition can be treated inclusively; either pair of coefficients verifies validity. For the first use \(L_h(\mu)>.063\), \(e<.448\). For the second, the minimum of the bound before replacing \(J+e\) by \(L_h\) occurs for \(e=0\) or \(E\). Below \(E\) the expression is concave in \(e\); above \(E\) its derivative is \(T-1+g(2+4e/\sqrt{1-\delta^2-4e^2})>0\), since \(T\ge g\ge.25\) and \(E(D)>.30\). At the nonzero corner use \(E(\mu)<.368\), \(L_h(\mu)>.063\); then \(c E(\mu)<\mu\) and \(dE(\mu)<.063\). The \(\delta\) part increases as before.

Every moved Y now has \(T<.767\) in the weak-g case and \(T<.647,\ g<.50\) in the strong-g case, by \(A+T\ge1,\ T\ge g,\ A\ge g,\ \|y\|\ge\sqrt{1+5g^2}\) (for \(g=.50\) the strong-g RHS is strictly below .50).
- Tail Y/Y is acute: \(T^2+2g^2<1\) for either pair of brackets, so Cauchy–Schwarz bounds \(TT'+2gg'<1\). Tail X/Y under weak g uses \(\sqrt{T^2+3g^2}<.882\); under strong g and \(g\le.43\) use \(<.99\), and otherwise \(<1.083\) with \(A>.43,\|y\|>1.38\). The angular checks follow from \(h+\mu A-.736\sqrt{T^2+3g^2}\).
- Tail Q/Y now has \(T+3g<2\) in both branches. In strong g use \(T+3g\le1+2.60g-.23\sqrt{1+5g^2}\le1+1.30-.345<2\) (the function increases to \(g=.5\)). Then old Q defect at most \((1.17-1)/2=.085\). Old P/Y has intercept \((A+T+g-2)_+\le .187\) under weak g, and \(\le .086\) under strong g by the badness inequality. In the first branch, if \(A\le1\) the bound improves to .017; if \(A\ge1\) the norm \(\|y\|\ge\sqrt2\) suffices for the .187 intercept. The slope check is the same \((1.17-1)/2=.085\).
- For Y sent to the first axis (\(A\ge1.17\)), the weak case gives \(T<.49,\ g\le.25\) (use \(\|y\|>1.53\)), while the strong case gives \(T<.319,\ g\le T\) (use \(\|y\|>1.61\)). Thus every such vector has \(T^2+g^2<.303<(1.17)^2-1\); the Y/Y adverse formula and Cauchy–Schwarz yield acuteness. Also \(1+T+3g<3\) and \(1+T+g<2(1.17)\), verifying Q/P joins.
- Old transfer P against a new X-axis direction is no longer claimed acute, but the only raw deficit after fixing unit X is \(2\sqrt{1-r^2-\delta^2}-\delta-2r \le 2(.736)-.085-2(.672)=.043\); divide by old P norm \(\ge3\), safely below \(\mu\). Q still pays since \(\delta+2\sqrt{1-r^2-\delta^2}<3r\).
All other proof and closure clauses are unchanged. For \(R=.651\), the two-ball corner threshold \((1-2R^2)(1-B)/B\), where \(B=\sqrt{1-1/(4R^2)}\), exceeds .085 by a direct positive rational square after rearranging \(B<(1-2R^2)/(1-2R^2+.085)\). Thus \(b(X)\le44\) whenever the circumradius is \(\le .651\). In particular all \(X\) with at most six minimal active circumcontacts are covered (their Jung bound is \(\sqrt{5/12}<.651\)).



# Supporting simplices with at most seven sites

**Theorem.** A bounded set of diameter one in \(\mathbb R^7\) has a partition into at most 44 strictly smaller-diameter sets if some at most seven points of its closure support its minimum enclosing ball (i.e. their convex hull contains the ball center and all lie on the ball). The complete middle band between the preceding \(.651\) bound and the seven-contact Jung limit \(\sqrt{3/7}\) is included. This is not a universal bound in 7D: the centered contact simplex can need eight vertices.

This proof uses the established 43-label angular cover \(K(6,17/200)\le43\) (the first section of this appendix), with one specific retained axis label. The precise rational arithmetic is replayable in verify-seven/seven-contacts.cjs (2046 checks).

## Contact Gram geometry

Pass to the compact closure and put its circumcenter at zero. Write \(r\) for the circumradius, and choose a minimal supporting contact simplex \(p_0,\dots,p_{m-1}\), with \(\|p_j\|=r\), barycentric weights \(\lambda_j>0\), \(\sum\lambda_j=1\), \(\sum\lambda_jp_j=0\). Then \(2r^2\le1-\sum \lambda_j^2\le1-1/m\). The previous theorem already covers \(r\le651/1000\), thus \(m\le6\), so assume \(m=7\) and \(651/1000<r\le R=\sqrt{3/7}\). Take the pole \(p_0=r e_7\) with \(\lambda_0=\max \lambda_j\). Write \(W=\operatorname{span}(p_0,\ldots,p_6)\) (dimension six), and choose the first horizontal direction \(e_1\) along its one-dimensional perpendicular. Set \(D_{ii}=0,\ D_{ij}=1-\|p_i-p_j\|^2\) otherwise, and \(\ell=1-2r^2\in[1/7,381/2500]\). The contact equations give
\[
  \lambda_i+\sum_j D_{ij}\lambda_j=\ell.
\]
If \(q=\min_j\lambda_j\) is attained at \(i\), symmetry and nonnegativity give
\[
 q(\ell-q)=\sum_{j\ne i}D_{ij}\lambda_i\lambda_j
 \le\sum_{j\ne i}\lambda_j(\ell-\lambda_j)
 \le\ell(6\ell-1+q).
\]
Thus \(q^2\ge\ell(1-6\ell)>(571/5000)^2\); also \(\lambda_0\ge(1-q)/6\), \(q\le1/7\) and \(\max_i\sum_jD_{ij}\le(\ell-q)/q\).

For any \(w\in W\), make \(z_j=w\cdot p_j\), and let \(P\) subtract the coordinate mean on \(\mathbb R^7\); then
\[
 \|w\|^2\le\frac{2\|Pz\|^2}{\,2-\ell/q\,}.
 \tag{1}
\]
Indeed the Gram matrix of the \(p_i\) is \((r^2-1/2)J+(I+D)/2\). The map \(v\mapsto\sum v_i p_i\) from \(\mathbf1^\perp\) to \(W\) has squared minimum singular value at least \((2-\ell/q)/2\) by the absolute row-sum bound, and its adjoint sends \(w\) to \(Pz\). The denominator is positive.

## Identify the only points that need reassigning

Use coordinates \(x=\alpha e_7+\xi e_1+w\), where \(w\in W\cap e_7^\perp\). Put \(L=\|x\|^2\), \(S=\sqrt{L-\alpha^2}\); hence \(S\) is the horizontal norm. Let
\[
 \mu=.085,\quad t=.390,\quad U=.454,\quad \gamma=.068,\quad
 b_0=(1-2r^2)/(2r),\quad B=\sqrt{r^2-b_0^2},\quad \epsilon=10^{-5}.
\]
The lens containment \(X\subset B(0,r)\cap B(p_0,1)\) follows immediately. For a lower point at height \(-b\), \(b\ge0\), squared norm is bounded by \(\min(r^2,1-r^2-2rb)\). Suppose a positive point \(x\) has horizontal angular defect at most \(\nu\le\mu\) against all lower points in its assigned label. At \(b=b_0\) the upper bound on the squared distance is
\[
 F_\nu(x)=L+r^2+2\alpha b_0+2\nu BS.
 \tag{2}
\]
For \(b\ge b_0\) the bound decreases: the linear dependence is \(-2(r-\alpha)b\) and the remaining horizontal radius is nonincreasing. For \(0\le b\le b_0\) it increases if \(\alpha\ge1/50\), since \(\nu S\, b_0/B\le\mu(.655)(.1171)/.64<1/50\). For \(0\le\alpha\le1/50\) use the separate crude strict bound \(2R^2+2(.02)(.1171)+2\mu R^2<1\). Pairings at heights of the same sign and the same angular defect are bounded by \(2R^2(1+\mu)<1\).

Keep all nonpositive points in the original angular cover. Keep positive points at height \(<U\) in the corresponding angular labels if \(F_\mu(x)\le 1-\epsilon\). Points of height at least \(U\) will use the one cap label. Only **unsafe middle points** remain, with \(0<\alpha<U\), \(F_\mu(x)>1-\epsilon\). They satisfy \(\alpha>t\). To see this, replace \(L\) by \(r^2\) in (2). The bound then increases with \(r\) because \(4r>2U(1+1/(2r^2))\), while \(B,S\) increase; it increases with \(\alpha\) up to \(U\) since \(b_0\ge .109\) and \(\mu B\alpha/\sqrt{r^2-\alpha^2}<.109\). The value at \((r,\alpha)=(R,t)\) is \(<1-\epsilon\) by the accompanying rational checks. The same monotonicity applies to \(F_\gamma\) on this rectangle, and \(\max F_\gamma\) at \((R,U)\) is strictly less than 1.

## Projected width of unsafe middle points

For an unsafe middle point, \(L>.405\) and \(S>.445\). Indeed \(F_\mu(x)\le L+R^2+2\sqrt L\sqrt{b_0^2+\mu^2B^2}\), with \(b_0<.1171,\ \mu B<.0549\), and this is \(<1-\epsilon\) for \(L\le.405\). Define \(c=(1-r^2-L)/2\) and \(u=(c-\alpha b_0)/S\). Its numerator is nonnegative since \(L\le r^2,\alpha\le r\). By unsafety, \(u<\mu B+\epsilon/(2S)<.0549\).

Each other contact has height \(h_j=-b_0+D_{0j}/(2r)\). The inequalities \(\|x-p_j\|\le1\) for \(j=1,\ldots,6\) yield
\[
  z_0=0,\quad z_j/S=-u-d_j+s_j,\quad d_j=\frac{\alpha D_{0j}}{2rS}\ge0,\quad s_j\ge0.
\]
The orientation \(e_1\perp W\) is essential in this formula. Since \(\sum\lambda_j z_j=0\) and \(\sum_jD_{0j}\lambda_j=\ell-\lambda_0\), we have
\[
 \sum_j d_j\le V,\quad \sum_j s_j\le Au+V,\quad
 A=\frac{5/q+1}{6},\qquad V=.784\left(\frac16-\frac{1/6-\ell}{q}\right).
\]
Here \(\alpha/(2rS)<.784\), and \((\ell-\lambda_0)/q\le 1/6-(1/6-\ell)/q\).

We claim \(\|w\|<.715 S\). Here is a finite rational check with no sample assumptions. For \(q\) in each interval \([i/5000,(i+1)/5000]\), \(i=571,\ldots,714\), enlarge \(A\) using its left endpoint; enlarge \(V\) using \(\ell=381/2500\) and its right endpoint; lower \(2-\ell/q\) using its left endpoint and \(\ell=381/2500\). For fixed \(u\), the maximum of the convex function \(\|P(z/S)\|^2\) for the two nonnegative increment vectors in their independent simplices occurs at vertices. Thus \(s\) is zero or all at a single coordinate, of size \(Au+V\); \(d\) is zero or puts \(V\) at the same or a different index. Respectively take \(s\)'s index 1 and \(d\)'s index 0 (absent), 1 or 2, using permutation symmetry of the six non-pole coordinates. For each of these cases the function is convex in \(u\), so check \(u\in\{0,.0549\}\). The checker verifies \(2\|P(z/S)\|^2<(.715)^2(2-\ell/q)\) using the stated envelopes at every case. Now apply (1).

## The retained minus axis and the cap

For the unmodified azimuthal coordinates, the retained \(-e_1\) label in the 43-cover obeys
\[
 \frac{\|\text{five-dimensional tail}\|}{|\text{first coordinate}|}\le k=\sqrt5/2.
 \tag{3}
\]
The label contains only its original \(Q,P\) types and added \(Y\) types from the 43-cover. For \(Q\), with first coordinate normalized to one, lower tail minimum \(c\), the sum of five tail excesses above \(c\) is at most \(1-3c\); hence the squared tail is at most \(8c^2-4c+1\le1\) for \(0\le c\le1/3\). For \(P\), write \(P_0\) for the sum of its five nonnegative increments, so the ratio squared is at most \((5+2P_0+P_0^2)/(2+P_0)^2\le5/4\). For \(Y\) its first coordinate magnitude \(A\) (before normalization) satisfies \(A\ge1.17\), with tail squared at most \(1+T^2+3g^2\). In the weak branch \(T<.49,\ g\le.25\); in the strong branch \(T<.319,\ g\le T\). Both give squared ratio \(<5/4\).

Assign unsafe middle points with \(\xi<0\) to this retained \(-e_1\) label. Their unit horizontal directions have tail norm \(<.715\); the \(-e_1\) component has magnitude \(>\sqrt{1-.715^2}\). For an original azimuthal member of (3) the worst mixed adverse product is bounded by
\[
 \max\left(0,\frac{k(.715)-\sqrt{1-.715^2}}{\sqrt{1+k^2}}\right)<.068=\gamma,
\]
because the adverse product is decreasing in the magnitude of the original direction's \(-e_1\) component, at least \(1/\sqrt{1+k^2}\). Thus the mixed pairs with lower points pass (2), and same-height-sign mixed pairs pass \(2R^2(1+\gamma)<1\). All newly assigned middle points have positive height and any two in this piece have horizontal unit inner product at least \(1-2(.715)^2\), by their shared first sign. Their squared distances are at most \(2(R^2-t^2)(1+\max\{0,2(.715)^2-1\})<1\).

Assign unsafe middle points with \(\xi>0\) to the cap, together with all points of height \(\ge U\). Within the middle family the same bound applies; \(\xi=0\) is impossible by the strict projection bound. Any cap pair with one point of height \(\ge U\) and the other \(\ge t\), regardless of azimuth, has squared distance bounded by
\[
 2R^2-2tU+2\sqrt{R^2-t^2}\sqrt{R^2-U^2}<1
\]
(the bound decreases with either positive height). This includes high-high pairs. All inequalities have uniform strict slack, so choose a label arbitrarily at boundary ties to obtain a strict partition. There are exactly the 43 angular labels plus a single cap. This completes the proof for all sets with a supporting simplex of at most seven vertices. Section 4 handles the intermediate-radius eight-contact regime.



# Eight sites at large circumradius

**Theorem.** A compact diameter-one set \(X\subset\mathbb R^7\) of circumradius \(r\ge411/625=.6576\) can be divided into at most 44 sets of strictly smaller diameter. This lowers the all-contact high-radius threshold from the earlier \(\sqrt{7/16-1/2200}\approx.661094\). Together with the separate result for all supports of size at most seven and the low-radius result \(r\le.651\), the regime left to Section 4 is a minimal support with eight vertices and \(.651<r<.6576\). The replay `verify-seven/eight-high.cjs` checked 7,424 rational boxes and 178,192 inequalities.

Use the definitions and contact identities from `the supporting-simplex section of this appendix` (the accompanying seven-contact proof), now with eight contacts spanning \(\mathbb R^7\), \(\lambda_0=p=\max_i\lambda_i\), and \(q=\min_i\lambda_i\). Put \(R^2=7/16\) by Jung. The minimal support must have eight vertices since \(r>\sqrt{3/7}\). Here \(\ell=1-2r^2\in[1/8,1081/8000]\); the weighted deficit row argument for eight contacts gives
\[
 q^2\ge\ell(1-7\ell)>(171/2000)^2,\quad
 q\le 1/8,\quad p\ge(1-q)/7.
\]
Use the 43 angular labels of defect \(\mu=.085\), with all sites at height \(\alpha\ge U=.4331\) instead in one cap. Its diameter is at most \(2\sqrt{R^2-U^2}<1\). For any positive point \(x=\alpha e_7+w\) below the cap define \(L,S,F_\mu\) as in the seven-contact proof, now with \(S=\|w\|\) because the contacts span all seven dimensions. The same opposite-height split applies: for \(\alpha\ge1/50\) (2) bounds all opposite-height distances, and below \(1/50\) use the crude \(2R^2+2(.02)(.103)+2\mu R^2<1\). Indeed \(b_0<.103,\ B>.649,\ r<.662\), so \(\mu S b_0/B<1/50\). Same-height-sign pairings are bounded by \(2R^2(1+\mu)<1\). It suffices to show there are no unsafe positive points below \(U\), meaning \(F_\mu>1-10^{-5}\).

Suppose such a point exists. The same risk argument gives \(L>.405,\ S>.466\), because \(b_0^2+(\mu B)^2<(.118)^2\); hence \(u=(c-\alpha b_0)/S\) lies in \([0,.0557]\), since \(B\le\sqrt{3/7}\). Also \(\alpha/(2rS)<.708\). For its vector \(z_i=w\cdot p_i\), use \(z_0=0,\ z_j/S=-u-d_j+s_j\). As before, \(d_j,s_j\ge0\), \(\sum d_j\le V,\ \sum s_j\le Au+V\) with \(A=(1-p)/q,\ V=.708(\ell-p)/q\).

The stronger Gram estimate for eight contacts is
\[
 \|w\|^2\le\frac{2\|Pz\|^2}{1-\sqrt{(\ell/q-1)(\ell/q_2-1)}},
\]
where \(q_2\) is the second least barycentric weight. To prove it, let \(a_i=(D\lambda)_i/\lambda_i=\ell/\lambda_i-1\). As \(D\) is nonnegative with zero diagonal, \((D^2\lambda)_i/\lambda_i\le a_i\max_{j\ne i}a_j\le(\ell/q-1)(\ell/q_2-1)\). Conjugating \(D^2\) by \(\operatorname{diag}(\lambda)\) and taking the maximum row sum bounds its spectral radius; \(D\) is symmetric. Apply this bound to the contact Gram on \(\mathbf1^\perp\). We need only the elementary additional bound \(q_2\ge\max(q,1-q-6p)\), from the mass of the six largest weights.

For exact arithmetic cover \((q,p)\) by the intervals of mesh \(1/5000\) in the companion check, with endpoints clipped to their feasible extremes; discard a box only using \(p\ge(1-q)/7\) or \(q_2\le\ell\). On a box, form upper bounds for \(A,V\) from the lower \(p,q\) and upper \(\ell\), and use lower \(q_2\) from the lower \(q\) and upper \(q,p\). As in the seven-contact proof, maximize \(\|P(z/S)\|^2\) at the \(u\) endpoints and the finitely many slack vertices (zero, or one nonzero entry per simplex). For every choice, the check shows \(\tau=1-2\|P(z/S)\|^2>0\) and \(\tau^2>(\ell/q-1)(\ell/q_2-1)\) with the right side bounded above as stated, so the Gram estimate yields \(\|w\|<S\). This contradicts full horizontal span. Thus all positive points below the cap are safe, finishing the proof with 44 colors.



# Eight sites at intermediate circumradius

**Theorem.** Every bounded diameter-one subset of \(\mathbb R^7\) can be partitioned into at most \(44\) sets of strictly smaller diameter. This improves the specialized \(45\) in Tolmachev, [Theorem 2](https://arxiv.org/html/2611.16775v1), and is not an exact value of \(b(7)\). Main new step: a thin/thick classification for the eight-contact simplex, even when the circumball radius is not near the Jung endpoint.

**Dependencies.** Use the exact angular theorem \(K(6,.085)\le43\) and its retained \(-e_1\) axis from `the first section of this appendix`. This yields the original low-radius range; the standard lens margin \((1-2r^2)(1-B)/B>.085\), \(B=\sqrt{1-1/(4r^2)}\), holds up to \(r=.65128\) by the new exact check. The seven-contact theorem `the supporting-simplex section of this appendix` covers all \(X\) with a minimal support of at most seven sites. The upper shoulder `the large-circumradius section of this appendix` handles \(r\ge.6576\) even for eight contacts. These are all strict results. The only task below is eight contacts and \(.65128\le r\le.6576\). The companion `verify-seven/eight-middle.cjs` uses exact outward fixed-point BigInt arithmetic (scale \(10^9\)); 267 Gram calls, 1157 terminal boxes and 6241 local arithmetic checks replayed.

## Common lens and safety labels

Use the compact closure and a minimum ball \(B(0,r)\). A pole is one of its supporting contacts, \(p_0=r e_7\); its choice varies by branch. Write a point of height \(\alpha\ge0\) as \(\alpha e_7+x_h\), \(L=\|x\|^2,\ S=\|x_h\|\), \(b_0=(1-2r^2)/(2r)\), \(B=\sqrt{r^2-b_0^2}\), and \(c=(1-r^2-L)/2\). Put \(\mu=.085,\ \epsilon=10^{-5}\). The original 43 angular labels handle points of nonpositive height and any positive point satisfying
\[
 F_\mu:=L+r^2+2\alpha b_0+2\mu BS\le1-\epsilon.
\]
To see this, opposite heights use the lens \(X\subset B(0,r)\cap B(p_0,1)\). For lower height \(-b\), squared norm at most \(\min(r^2,1-r^2-2rb)\); the squared-distance bound increases through \(b\le b_0\) when \(\alpha\ge.02\), since \(\mu r b_0/B<.02\), and decreases at \(b\ge b_0\). For \(\alpha<.02\) use the separate crude strict bound in the arithmetic. Same-sign heights use \(2r^2(1+\mu)<1\). With a smaller allowable mixed defect \(\gamma\le\mu\) the same reasoning applies to \(F_\gamma\).

Each row of the checker supplies \(r_{\rm lo},R,H,T,U,J,C,P_0\), with \(r\in[r_{\rm lo},R]\). All points of height at least \(U\) go in the one added cap; any member of that cap with height at least \(T\) then has strict squared distance to them, by \(2R^2-2TU+2\sqrt{R^2-T^2}\sqrt{R^2-U^2}<1\). All unsafe points below \(U\) (those failing \(F_\mu\le1-\epsilon\)) have height \(>T\). The maximum of \(F_\nu\) at fixed height occurs at \(L=r^2\), and \(F_\nu(r^2,\alpha)\) increases with \(r\) and with \(\alpha\le U\) for the stated rows and \(\nu\le\mu\): use \(4r>2U(1+1/(2r^2))\), \(B\) increasing, and \(b_0>\mu B U/\sqrt{r^2-U^2}\). The checker verifies \(F_\mu(R^2,T)<1-\epsilon\) and the upper cap seam. For unsafe middle points, \(L>.405\) by \(F_\mu\le L+R^2+2\sqrt L\sqrt{b_0^2+\mu^2B^2}\). Thus the checked bounds
\[
 u:=\frac{c-\alpha b_0}{S}\in[0,\bar u],\qquad a:=\frac{\alpha}{2rS}\le\bar a,
 \quad
 \bar u=\mu B(R)+\frac{\epsilon}{2\sqrt{.405-U^2}},\quad
 \bar a=\frac{U}{2r_{\rm lo}\sqrt{.405-U^2}}
\]
are valid. (Nonnegativity of \(u\) follows from \(L\le r^2,\alpha\le r\).)

## A Gram test shared by two branches

In any centered contact simplex of \(m\) points \(p_j\), common radius \(r'\), weights \(\lambda_j>0\), write \(p=\max\lambda_j=\lambda_0\), \(q=\min\lambda_j\), \(q_2=\) second least, \(D_{jj}=0,\ D_{ij}=1-\|p_i-p_j\|^2\ (i\ne j)\), \(\ell=1-2(r')^2\). The weighted row equations are \((I+D)\lambda=\ell\mathbf1\). Thus \(p\le\ell\), \(q\le1/m\), \(p\ge(1-q)/(m-1)\), and comparing total non-\(q\) row mass to that incident to \(q\) gives \(q^2\ge\ell(1-(m-1)\ell)\). We also have
\[
 q_2\ge 1-q-(m-2)p,\quad
 q_2^2+\frac{(1-q-p-q_2)^2}{m-3}
 \le H_0:=\ell(1-2q)+q^2-p^2.
\]
For the latter, \(q(\ell-q)\le\sum_{j\ne q}\lambda_j(\ell-\lambda_j)\); remove the \(p\) and \(q_2\) terms and apply Cauchy to the other \(m-3\) weights. As \(q_2\le A/(m-2)\), \(A=1-q-p\), this gives the checked lower bound
\[
 q_2\ge \frac{A-\sqrt{(m-3)((m-2)H_0-A^2)}}{m-2}.
\]
Negative upper radicand safely prunes infeasible \((q,p)\) boxes. \(\ell\ge1/m\); the bound on \(q^2\) decreases with \(\ell\) in this range, and \(H_0\) increases with \(\ell\) and decreases with \(q,p\) in the applicable ranges.

Let \(w\) be in this contact span, orthogonal to its pole, \(z_j=w\cdot p_j\), \(z_0=0\). If \(\tau=\sqrt{(\ell/q-1)(\ell/q_2-1)}<1\), then \(\|D\|\le\tau\): indeed \((D^2\lambda)_j/\lambda_j\le(\ell/\lambda_j-1)\max_{k\ne j}(\ell/\lambda_k-1)\). The absolute row bound after diagonal conjugation bounds the spectral radius; \(D\) is symmetric. Hence
\[
 \|w\|^2\le\frac{2\|Pz\|^2}{1-\tau},
 \quad Pz=z-\operatorname{mean}(z)\mathbf1.
\]
The contact Gram restricted to \(\mathbf1^\perp\) is \((I+D)/2\) as a quadratic form, giving this estimate via the smallest singular value. A second bound is obtained from
\[
 \|w\|^2=2z^\mathsf T(I+D)^{-1}z\le
 2\left[(1+\tau^2/(1-\tau))\|z\|^2-z^\mathsf TDz\right].
\]
The identity holds because \(z\perp\lambda\) forces \((I+D)^{-1}z\perp\mathbf1\) by the weighted row equations, and the Gram is \((I+D-\ell J_{\mathbf1})/2\). The inequality is \( (I+D)^{-1}=I-D+D^2(I+D)^{-1}\).

Here both estimates apply to normalized polar data of the following type (replace \(z\) by \(z/S\)):
\[
 z_0=0,\quad z_j=-u-d_j+s_j,\quad d_j,s_j\ge0,\quad
 \sum_{j\ne0}\lambda_jd_j=W,\quad
 \sum_{j\ne0}\lambda_js_j=(1-p)u+W,\quad W\le\bar a(\ell-p).
\]
Using convexity of the **actual squared norm** supplied by the fixed linear contact inverse, maximize first at simplex vertices in the \(s,d\) variables for a fixed \(u,W\). These retain \(\lambda\cdot z=0\). If their support indices coincide at \(k\), the net increment is \((1-p)u/\lambda_k\). Otherwise, the only potentially positive coordinate is \(z_k=s_k-u\); the other increment is on some \(j\ne k\). If \(k\) is the smallest weight, use \((\lambda_k,\min_{i\ne k}\lambda_i)\ge(q,q_2)\); otherwise use \((q_2,q)\). Write these lower bounds as \(q_k,q_j\). Then
\[
 -z^\mathsf TDz \le 2(z_k)_+(\ell-q_k)
      (u/q_j+W_{\max}/q_j^2).
\]
This follows from the weighted \(k\)-row and all other coordinates' magnitudes being at most \(u+d_i\). For the checker enlarge to the independent ranges \(0\le s_k\le((1-p)u+W_{\max})/q_k\), \(0\le d_j\le W_{\max}/q_j\), evaluated at their endpoints by convexity of each *scalar bound*. For each endpoint pair, the first bound is convex as a function of \(u\); in the second, the extra term is a nonnegative constant times \((a u+b)_+(c u+d)\) with \(a,b,c,d\ge0\) (or it is zero when \(s_k=0\)), also convex. This justifies endpoints in \(u\). In each mode the code takes the minimum **of the two established maxima**, not the maximum of pointwise minima. For coincident indices use the first bound alone with \(0\le s_k-d_k\le(1-p)u/q\). The centered norm is computed from \((m\sum z_j^2-(\sum z_j)^2)/m\). All outward scalar envelopes are rounded by integer arithmetic. Recursive splitting is only an arithmetic proof over closed boxes, not an assumption of discreteness of weights.

## Thin nearest facet: project the seven supporting sites

Write \(h_i\) for the distance from zero to facet \(i\) of the actual eight-contact simplex, oriented with outward normal \(n_i\) and equation \(p_j\cdot n_i=h_i\) for \(j\ne i\). Select a nearest facet, with \(h=\min h_i\), and use this branch if \(h\le H\). Its projected circumcenter is in its relative interior: the original barycentric coordinate functions are \(\lambda_j(1-n_j\cdot x/h_j)\), so at \(h n_i\) the retained weights are \(\lambda_j(1-(h/h_j)n_i\cdot n_j)>0\) because \(h/h_j\le1\) and distinct facet normals cannot coincide. These seven contacts centered at \(h n_i\) have radius \(r'=\sqrt{r^2-h^2}\). Select their maximal projected-weight contact as the original pole \(p_0\), using notation \(\lambda\) now for the projected weights when applying the Gram test.

Take \(e_1=(n_i-(h/r)e_7)/(r'/r)\), the horizontal component of the outward facet normal, and put \(x=\alpha e_7+\xi e_1+w\) with \(w\perp e_7,e_1\). Write \(t=\xi/S\). Relative to the centered seven-contact geometry, its actual constraints have the data of §2 with
\[
 u'=u+\frac{h}{2rr'}t,\qquad
 a'=a-\frac{h}{2rr'}t,\qquad
 d_j=a'D_{0j}.
\]
For direct inspection, write \(p_0=h n_i+r' a_0\) where \(a_0\) is the projected unit pole, and \(x=Aa_0+Bn_i+w\) with \(A=(r'/r)\alpha-(h/r)\xi,\ B=(h/r)\alpha+(r'/r)\xi\). The six other contacts have projected pole heights \(-\ell'/(2r')+D_{0j}/(2r')\). In the constraint \(x\cdot p_j\ge-c\) the resulting offset is \(c+hB-A\ell'/(2r')=c-\alpha b_0+h\xi/(2rr')\), as claimed. Here \(a'>0\) on the checked intervals. If \(u'<0\), relax the inequalities by replacing it by zero. The weighted slack equality and \(\sum\lambda_jd_j=a'(\ell'-p)\) then hold for the relaxed data.

The checker partitions \(h\in[0,H]\) and \(t\in[-J,C]\), bounds the two coefficients \(u',a'\) outward on each rectangle and \(\ell'\le1-2r_{\rm lo}^2+2h_{\rm hi}^2\), and proves via §2 that \(\|w/S\|^2<1-\max(t_{\rm lo}^2,t_{\rm hi}^2)\). This contradicts \(\|w/S\|^2=1-t^2\). Thus any unsafe middle point has either \(t<-J\) or \(t>C\).

The former go to the retained \(-e_1\) angular label. Its old members have tail-to-axis ratio at most \(\sqrt5/2\), as checked in the seven-contact theorem. The mixed angular defect is at most \(\big((\sqrt5/2)\sqrt{1-J^2}-J\big)/(3/2)\) (or zero if this is negative), and the checker verifies the exact upper \(\gamma\) gives \(F_\gamma(R^2,U)<1\). The latter (\(t>C\)) go to the added cap. Two directions with the same sign and first magnitude \(>C\) have product \(>2C^2-1\); angle and heights bound their squared distance by \(4(R^2-T^2)(1-C^2)<1\). The same applies to the pair of two new negative directions, because \(J>C\). The joins to the high cap are already verified.

## Thick facets: cap diameter without angular surgery, or direct exclusion

Now all eight facet distances are \(\ge H\). Use original pole with maximal original weight \(p\). If \(p\le P_0\) (apart from equality when \(P_0=1/8\), which is already included below), apply the Gram test of §2 directly to the eight actual contacts. The data are \(u,a\) from §1, since \(p_j\cdot e_7=-b_0+D_{0j}/(2r)\). We can additionally use \(q\ge1-7P_0\) and \(q\ge H/(R+H)\): \(y_i=n_i/h_i\) has \(y_i\cdot p_i=1-1/\lambda_i\ge-r/h_i\). The checker forces \(\|x_h/S\|^2<1\), so no unsafe middle point exists.

For \(p\ge P_0\), still use \(y_j=n_j/h_j\), and let \(Y_j\) be their horizontal projections. They satisfy \(\sum\lambda_j y_j=0\), and every vector \(v=-\sum\lambda_j(v\cdot p_j)y_j\) (check by testing each spanning \(p_k\)). It follows from \(2p_0\cdot p_j=D_{0j}-\ell+\mathbf1_{j=0}\) that \(p\|Y_0\|\le(\ell-p)/H\). Any waist point of height \(\alpha\) satisfying the seven other contact inequalities \(x\cdot p_j\ge-c\), \(j\ne0\), has horizontal component in
\[
 -p(c+\alpha r)Y_0-\delta\,\operatorname{conv}\{Y_1,\ldots,Y_7\},
 \qquad \delta=(1-p)c-p\alpha r\ge0.
\]
Indeed the slacks \(x\cdot p_j+c\) have weighted sum \(\delta\) on \(j\ne0\), and the displayed identity for \(v\) gives the formula. Thus it suffices to add all unsafe middle points to the cap if their diameter is strict.

For \(i,j\ne0,\ i\ne j\), the common other six contacts have weighted mean \(m_{ij}=-(\lambda_i p_i+\lambda_j p_j)/(1-\lambda_i-\lambda_j)\), of norm at most \(M=2rp/(1-2p)\). Both \(y_i,y_j\) have dot product 1 with \(m_{ij}\), and norms at most \(1/H\); their difference is at most \(2\sqrt{H^{-2}-M^{-2}}\) in norm, by projecting off that common component. Accordingly \(\operatorname{diam}\operatorname{conv}\{0,Y_1,\ldots,Y_7\}\le\max(H^{-1},2\sqrt{H^{-2}-M^{-2}})\).

As in §1 unsafety gives \(c-\alpha b_0\le\mu BS+\epsilon/2\), so
\[
 \delta=(1-p)(c-\alpha b_0)+\frac{\alpha}{2r}(\ell-p)
 \le(1-p)(\mu B(R)\sqrt{R^2-T^2}+\epsilon/2)+\frac U{2r_{\rm lo}}(\ell-p).
\]
Within the unsafe middle, \(c\) varies by at most
\(\Delta_c=\max(0,F_\mu(R^2,U)-1+\epsilon)/2\): indeed at fixed \(\alpha\), \(F_\mu(x)\le F_\mu(r^2,\alpha)-(r^2-L)\). Therefore any two waist points have squared distance at most
\[
 (U-T)^2+
 \left[(\Delta_c+R(U-T))(\ell-p)/H+
 \delta_{\max}\max(H^{-1},2\sqrt{H^{-2}-M^{-2}})\right]^2.
\]
Envelope \(p\) over closed intervals of mesh \(1/20000\) with the lower endpoint in decreasing factors and upper endpoint in \(M\), and \(\ell\le1-2r_{\rm lo}^2\). All rows check this strictly below 1. The high cap joins are again as in §1. This closes the last support and radius regime, so the 43 angular labels plus one cap give the asserted universal 44-piece cover.


# AI Usage {-}

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

# References {-}

1. K. Borsuk, Drei Sätze über die $n$-dimensionale euklidische Sphäre, *Fundamenta Mathematicae* **20** (1933), 177–190. [doi:10.4064/fm-20-1-177-190](https://doi.org/10.4064/fm-20-1-177-190).
2. A. Tolmachev, Novel upper bounds for Borsuk numbers from contact points and spherical partitions, [arXiv:2611.16775v1](https://arxiv.org/abs/2611.16775v1), 2026.

