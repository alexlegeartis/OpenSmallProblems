# Short exact index-five proof by signed frequency boxes

Alexey Kravatskiy  
7 December 2026

This shorter replay proves the same index-five lemma used in the [rank-four proof](rank-four.md). The original 234-case verifier remains available.

**Normalization.** For \(L=\mathbb Z^4+\frac15(1,1,2,2)\mathbb Z\) and any outside generator vector, reflect coordinate signs and choose the least positive coordinate \(a=A/5\) as anchor. At \(a<1\) the vector itself reduces; otherwise \(A\ge6\) and \(5\nmid A\). Identify nonzero generator classes by multiplying the actual residue code by the inverse of its anchor coordinate modulo 5, so the logical generator has anchor residue 1 (this does not rescale the actual vector). Exactly one other coordinate then has centered residue type 1 and two have centered type 2. With the two different-type labels in increasing order, the six possible normalized tail triples are 122,123,133,422,423,433. In this paragraph labels are relative modulo 5, hence not necessarily their actual residues F used in the finite replay.

For an actual tail vector put \(\beta_j=u_j/a\ge1\), \(1\le j\le3\). Let \(F_j\) be the normalized residue labels. At any accepted box choose a single witness coset \(I\in\{1,2,3,4\}\) with anchor representative \(I/5\) and tail targets \(\eta_j=(I F_j\bmod5)/5\). Choose a normalized time \(s\in[0,1]\), so old time is \(s/a\). Its distribution at an accepted box is either constant \(s=c\) or triangular, \(s=c-R+U+V\) with independent uniforms \(U,V\) on \([0,R]\), with \(c=C/50,\ R=J/50,\ 0\le R\le\min(c,1-c)\). It has mean \(c\). A sufficient condition for an exact witness is that
\[
 \frac{5c}{11}+\mathbb E|s-I/5|+\sum_{j=1}^3\mathbb E\,\operatorname{dist}(\beta_j s-\eta_j,\mathbb Z)\le1.
\tag{1}
\]
Indeed \(5c/A\le5c/11\), and some \(s\) has total cost at most 1. The nearest tail coset representatives at that \(s\) and anchor \(I/5\) give a point of \(\operatorname{conv}(C,u)\) with modulus below one at the anchor. The coset is fixed over the distribution; there is no mixing error.

**Box bounds.** For each of the three coordinates choose either a closed finite interval \([1,B]\) (\(B=16\)), or \([B,\infty)\), yielding eight masks. On a finite subinterval \([l,h]\), compute the cost at \(\beta=(l+h)/2\) exactly and add \(c(h-l)/2\), since the cost is \(c\)-Lipschitz in \(\beta\) for this distribution. For a large-coordinate tail and positive triangle radius \(R\), bound the mean by
\[
 \min\bigl(1/2,\ 1/4+1/(48B^2 R^2)\bigr).
\]
This follows from the absolute harmonic coefficients \(2/(\pi^2 k^2)\) of the periodic distance for odd \(k\), the triangle multiplier \(\le1/(\pi^2\beta^2 R^2k^2)\), and \(\sum_{k>0,\mathrm{odd}}k^{-4}=\pi^4/96\). With \(R=0\) use \(1/2\). These estimates hold for the signed targets, so they do not average away the favorable selected unit coset.

**Exact integration.** Write \(x_+=\max(x,0)\), \(\eta\in\{1/5,2/5,3/5,4/5\}\), \(q=\min(\eta,1-\eta)\), \(\sigma=-1\) if \(\eta<1/2\) and \(+1\) otherwise, and \(k=(\eta+1/2)\bmod 1\). On one period a zero-initial-conditions twice-primitive of the shifted distance is
\[
 g_\eta(z)=qz^2/2+\sigma z^3/6+\big((z-\eta)_+^3-(z-k)_+^3\big)/3 .
\]
In fact its second derivative starts at value \(q\), slope \(\sigma\), with slope jumps \(+2\) at \(\eta\) and \(-2\) at \(k\). Its mean per period is \(1/4\), so the full twice-primitive at \(n+z\) is
\(G_\eta(n+z)=n(n-1)/8+n g_\eta(1)+n z/4+g_\eta(z)\) for integer \(n\ge0,\ 0\le z<1\). An anchor twice-primitive is \(J_\alpha(s)=\alpha s^2/2-s^3/6+(s-\alpha)_+^3/3\). For \(R>0\) triangle integration of either one is \([F(\beta(c+R))-2F(\beta c)+F(\beta(c-R))]/(\beta R)^2\), with frequency 1 for the anchor. This identity follows by integrating successively over the two uniforms. Point masses are evaluated by the distance itself. All values in the certificate are rational.

**Complete tree replay.** For each of 48 roots (six signs times eight masks), start every finite-coordinate interval at \([1,16]\). Store endpoints in units \(1/65536\). A dot in the encoded tree bisects the longest finite interval at its rational-grid midpoint (take the least coordinate on ties, using floor if necessary), and covers it by both closed children. Three base-64 characters at a leaf give the exact integers \((I,C,J)\); they are checked with (1) and the displayed upper bounds. The checker consumes each whole tree with no leftover entries, verifies the interval or support conditions, and treats endpoints inclusively. There are 4,399 exact accepted leaves in 8,750 nodes, maximum depth 26. The exploration used numerical scores to choose candidate labels, but the supplied certificate and standalone replay contain **no** numerical search or floating tolerance, only exact integer splits and exact BigInt rational costs. Failure to certify any box would abort. All boundary points of the rate domain are included.

Run [verify-index-five-cutoff.js](verify-index-five-cutoff.js) with Node 18 or newer. It must output 48 per-tree records, then the complete count line. To independently verify the finite residual using the existing unified checker:
\[
 \texttt{for A in 6 7 8 9; do node verify-rank-four.js --case odd 5 "\$A" all; done}
\]
This finite residual has exactly the separately checked 24 whole-profile rows listed by the unified verifier, not a bounded search in tail coordinates. The original A≥54 analytic and 234-case D5 proof remain intact. The signed box method is a second all-quantifier cutoff proof, not inferential evidence from numerical optimization.

