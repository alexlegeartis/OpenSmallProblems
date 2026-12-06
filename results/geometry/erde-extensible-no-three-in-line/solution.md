# A deterministic polynomial-time construction for the extensible no-three-in-line problem

**Alexey Kravatskiy · December 6, 2026**

## Abstract

Erde asked for an explicit infinite set of positive lattice points with no three collinear and with at least a fixed positive multiple of $n$ points in every sufficiently large $n\times n$ square. Korsky proved existence probabilistically. We derandomize his two-color process with efficiently computable upper bounds on conditional drift and variance. The resulting algorithm produces the restriction of a single set to $[n]^2$ in time polynomial in $n$; it can also preserve any prescribed finite no-three-collinear prefix.

## Problem and result

Write $[n]=\{1,\ldots,n\}$. Erde's 2023 formulation [1, Conjecture 5.1 and its following paragraph] asks whether every set $S\subseteq\mathbb N^2$ with no three collinear satisfies $\liminf_{n\to\infty}|S\cap[n]^2|/n=0$, and invites an explicit construction if not. An earlier public formulation is Nagy, Nagy and Woodroofe [2, Question 1.1], first posted in 2022. Korsky [3, Theorem 1.1] gives a probabilistic counterexample with positive linear density at all sufficiently large scales. The existence result and the underlying two-color process are his. We give a deterministic algorithm for the explicit construction question.

**Theorem.** There is a deterministic algorithm specifying a fixed $S\subseteq\mathbb N^2$ with no three collinear and
$$
 |S\cap[n]^2|\ge 2^{-23}n
$$
for every sufficiently large $n$. It outputs $S\cap[n]^2$ in time polynomial in $n$. Moreover, given a no-three-collinear subset $S_0\subseteq[n_0]^2$, the algorithm can enforce $S\cap[n_0]^2=S_0$, with time polynomial in $n+n_0$.

The same set works at every scale. The problem and theorem do not address exact saturation by $2n$ points on a single finite board.

## The two-color process and its shell potential

We use Korsky's process [3, Sections 2–3] with the rational parameter $\gamma=2^{-20}$. Visit sites $w=(x,y)$ in increasing radius $r_w=\max(x,y)$, breaking ties lexicographically. If an earlier same-color pair is collinear with $w$, leave $w$ blank. Otherwise, let $m$ be the number of lines through $w$ already carrying one red and one blue dot, and put
$$
 \mu_w=\frac{\gamma}{r_w},\qquad K_w=1+\lfloor\gamma\log_2 r_w\rfloor,
 \qquad p_w=\mu_w\,2^{\min(m,K_w)}.
$$
Color $w$ red or blue, each with probability $p_w/2$, and leave it blank otherwise. The red sites will form $S$. Only positive-probability choices will be used, so no red collinear triple can ever be formed. Define $a_w=\mu_w2^{K_w}\le2\gamma r_w^{\gamma-1}<1/2$. Each positive-probability outcome at a site of radius at most $R$ has conditional probability at least $\gamma/(2R)$. The integer $K_w$ can be computed by taking the bit length of $r_w$, since $\lfloor 2^{-20}\log_2 r_w\rfloor=\lfloor2^{-20}\lfloor\log_2 r_w\rfloor\rfloor$.

Fix $N=2^j\ge8$. Let $B_j=[2N-1]^2$, and let its shell be the sites of radius at least $N$. At a partial history, apply the same probability formula to each future site $x$ using the dots already seen. If $x$ is in the shell, give it score $p_x(K_x-d_x)/K_x$ where $d_x=\min(m,K_x)$, or score zero if blocked. When the site is visited, replace the score by 2 if red and by 0 otherwise. This replacement has nonnegative conditional mean change. For a different future shell site $x$, a prospective dot at $z$ can decrease the score in mean by at most $p_zp_x/K_x$ if it is the second dot on $zx$, or $p_zp_x$ if it is the third. In the second case one color blocks the line, while the other can double the probability and use a doubling allowance; in the third case a previously unblocked line becomes blocked. A first dot has no effect.

For each collinear triple $y<z<x$ ending at a shell site, use a product of site factors with multiplier $1/K_x$; likewise use multiplier 1 for each collinear quadruple $y<v<z<x$. All orders refer to visits. On the line $L$ of one product, the factor for a visited site $w$ is its colored-site indicator $I_w$, regardless of color. The factor for a future site is $q_w^L$, twice its current coloring probability with $L$ ignored. Thus $p_w\le q_w^L\le2a_w$, since ignoring one line can remove at most one doubling if the unmodified site is unblocked. A product disappears at the visit to its penultimate site $z$, before that outcome is exposed. The disappearance compensates the corresponding possible conditional mean score loss: the factors of the already colored sites in the relevant triple or quadruple are 1. Write $\Phi_j$ for the sum of shell scores minus the sum of live products. At the end, $\Phi_j$ is twice the number of red shell sites.

Here is an effective initial estimate. Put $R=2N$ and $H_R=\sum_{k=1}^R1/k$. For an earliest site of radius $r$ and a lattice line of primitive $\ell_\infty$ height $h$, the total $\mu$-weight of later points on that line is at most $(2\gamma/h)(1+\log(R/r))$: the $k$th step along either branch is at radius at least $\max(r,kh)$ and one can bound the sum by the integral of this decreasing reciprocal. There are at most $4h$ unoriented directions of height $h$, and each layer has total weight at most $2\gamma$. The decreasing sums of $(1+\log(R/r))^2$ and $(1+\log(R/r))^3$ for $1\le r\le R$ are at most $5R$ and $16R$, respectively, by integration from zero. Allowing partners to repeat bounds the total $\mu$-products of ordered collinear triples by $320\gamma^3 N H_{2N}$ and those of quadruples by $4096\gamma^4 N$ (use $\sum_{h\ge1}h^{-2}\le2$). Since initially $q_w^L=2\mu_w$, $K_x\ge\gamma\log_2 N$ on the shell, and $H_{2N}/\log_2 N\le3$, the total initial subtraction is at most $(7680\gamma^2+65536\gamma^4)N$. The initial shell scores sum to at least $2\gamma N-\gamma$. In particular,
$$
 \Phi_j(0)\ge \frac{3}{2}\gamma N\qquad(N\ge8).
$$

## Polynomial envelopes for drift and variance

The following bounds explicitly describe finite polynomials computable from the grid geometry and the visit order. For a visit to $z$ in $B_j$, write $\Delta\Phi_j$ for the change and $\mathbb E_z$ for expectation over its three outcomes given the exact preceding history. We construct polynomials $R_{j,z}$ and $V_{j,z}$ in the earlier indicators $I_w$. All coefficients are nonnegative rationals, and
$$
 R_{j,z}\ge(-\mathbb E_z\Delta\Phi_j)_+,\qquad
 V_{j,z}\ge\operatorname{Var}_z(\Delta\Phi_j).
$$
Their monomials involve at most 13 distinct sites, counting coefficient weights as well as indicators. Replace powers of any indicator by that indicator.

**Drift.** The positive deterministic changes from disappearing products pay for the possible expected losses of shell scores as above. Only remaining products can cause negative drift. If $z$ is on the product line, the future factors ignore that line; replacing a factor for $z$ by $I_z$ does not increase its conditional mean. If $z$ is off the line, each future factor separately does not increase in mean: its only possible increase is a doubling under one color paired with annihilation under the other. When at most one factor can rise, the product cannot increase in mean. When at least two future factors at $u,v$ can rise, there must be earlier dots $s$ on $zu$ and $t$ on $zv$. The increase is at most $15p_z$ times the original product, since there are at most four factors and each can at most double when a dot is placed. For each possible such tag (a live product, $u,v,s,t$), include the monomial consisting of $16a_z I_s I_t$ times the factor bounds for the product, using $I_w$ for a visited site and $2a_w$ for a future one. Dropping its multiplier $1/K_x$ when applicable only increases the bound. The indicators ensure the requisite earlier dots. Geometrically these are the three triangle corners $z,u,v$, one additional distinct point on each side, and possibly a seventh on the product line $uv$.

**Variance.** Compare a red or blue outcome to blank at $z$. Let $T_{j,z}$ sum the following monomials to bound the absolute difference for either color.

1. Include 2 if the score at $z$ is replaced. For each other future shell score at $x$, and each earlier site $s$ on $zx$, include $2a_x I_s$.
2. For a remaining product containing $z$, use twice the product of the other factor bounds, using $I_w$ or $2a_w$ as above.
3. For a remaining product not containing $z$, consider each future factor site $x$ and each earlier $s$ on $zx$, with $z$ off the product's ignored line. Include twice the product of all factor bounds times $I_s$.

The terms removed at the visit are deterministic. Outside a product's ignored line, a first dot on a line changes no future factor or score, which explains the witness $s$. These bounds allow all candidates whether or not a particular outcome would change the factor. Every summand of $T_{j,z}$ consists of at most three collinear triples attached successively to $z$, or just the root $z$: a four-point product line can be covered by two triples, and an outside change adds $z,x,s$. Take $V_{j,z}=a_zT_{j,z}^2$. This bounds variance by the conditional mean square distance from the blank value, since a dot has probability at most $a_z$. The resulting terms consist of at most six attached triples, hence at most 13 sites.

**Initial sums.** Let $D_j(0)$ and $F_j(0)$ be the sums of the drift and variance envelopes over $z\in B_j$, with each indicator $I_w$ replaced by $a_w$ after multilinearization. We show
$$
 D_j(0)=O(N^{3/4}),\qquad F_j(0)=O(N^{3/2})
$$
with effective absolute constants. This uses the weighted configuration estimates of Korsky [3, Lemmas 4.1, 4.2 and 5.1]; the details are included to make the algorithm's cutoffs effective.

Let $M=\sum_{w\in B_j}\mu_w\le4N$. For lines through $x$, let $m_x(L)$ sum the $\mu$-weights on $L$ other than $x$, and put $D=1+\max_x\sum_{L\ni x}m_x(L)^2$. Then $D\le13(1+\log(2N))^3$: set aside the earliest site on each line other than $x$; their squared weights sum to at most $2H_{2N}$. The remaining $\mu$-weights per line are at most $H_{2N}/h$, since the first $k$ points on the line span at least $(k-1)h$ in one coordinate. Use $(a+b)^2\le2a^2+2b^2$ and at most $4h$ directions of height $h$. A rooted configuration of at most six attached triples has total $\mu$-weight bounded by a constant times $MD^6$, counting each site once. Indeed a new triple contributing two new sites at a known $x$ costs at most $\sum_Lm_x(L)^2$; when contributing one it costs at most $\sqrt D$ on the line through the two known sites; otherwise there is no cost. Sum over the finitely many role and coincidence patterns, which are enumerable.

For a drift tag let $e_{xy}$ be the $\mu$-weight on the line $xy$ off its distinct endpoints and $e_{xx}=0$. Then $e_{xy}\le\sqrt D$, $\sum_y\mu_y e_{xy}\le D$, and $\sum_x\mu_x^2\le D$, by grouping through a fixed site. Write $a=e_{xy}$, $b=e_{xz}$, $c=e_{yz}$ for its three noncollinear corners. By symmetry it suffices to bound the contribution with $\mu_z\le\min(\mu_x,\mu_y)$ and multiply by 3. With corner weight $\mu_x\mu_y\mu_z$, the sums of $ab$ and $ac$ are at most $MD^2$ each. The weighted sum of $ab^2c^2$ is at most $D^4$: for fixed $x,y$, the two distinct lines from $x,y$ determine the off-base $z$, giving $\sum_z b^2c^2\le D^2$; use $\mu_z\le\mu_x$ and then the bound on $\sum_y\mu_y e_{xy}$. The arithmetic–geometric mean inequality
$$
 3abc\le uab+uac+u^{-2}ab^2c^2
$$
with $u=N^{-1/3}$ therefore bounds the six-site tags by $O(N^{2/3}D^4)$. A seventh site on one side costs at most $\sqrt D$.

In each sum, discarding repeated weight factors only increases the bound, since $a_w\le1$. Replacing each $\mu_w$ by $a_w$ costs at most $2(2N)^\gamma$ per distinct site. Thus the two bounds before absorbing logarithms are $O(N^{2/3+7\gamma}(1+\log N)^{15})$ and $O(N^{1+13\gamma}(1+\log N)^{18})$. They imply the asserted exponents. All constants arise from the explicit estimates, finitely many role patterns and bounded integer coefficients in the envelopes. To absorb a fixed power of a logarithm with rational effective constants, use $t^k e^{-\eta t}\le(k/\eta)^k$ for $t\ge0$.

## A computable all-shell potential

Let $t$ count visits globally. Define $D_j(t)$ and $F_j(t)$ by summing only future-visit terms of the respective envelopes and substituting actual indicators at seen sites and $a_w$ at unseen sites. The current visit's term is removed. All other terms cannot increase in conditional expectation, since they are nonnegative multilinear polynomials and the next indicator has conditional mean $p_z\le a_z$. In particular their conditional decreases pay $R_{j,z}$ and $V_{j,z}$, respectively.

Let $L_j(t)$ sum the negative parts of the conditional mean changes of $\Phi_j$ over visits made so far, and let $M_j(t)$ be the sum of the centered changes. Freeze these quantities once $B_j$ is complete. Thus $L_j+D_j$ and $M_j^2+F_j$ are nonnegative supermartingales under the original conditional law, since the conditional increase of $M_j^2$ is exactly the conditional variance. Put $b_j=\gamma 2^j/4$ and
$$
 E_j(t)=\frac{L_j(t)+D_j(t)}{b_j}+
        \frac{M_j(t)^2+F_j(t)}{b_j^2}.
$$
There is an effective absolute constant $C$ with $E_j(0)\le C2^{-j/4}$. If the shell ends with fewer than $\gamma 2^j/2$ red sites, its score dropped by more than $2b_j$. As $\Phi_j(\mathrm{end})\ge\Phi_j(0)-L_j(\mathrm{end})+M_j(\mathrm{end})$, this entails $L_j(\mathrm{end})>b_j$ or $|M_j(\mathrm{end})|>b_j$, and hence $E_j(\mathrm{end})>1$.

For truncation, a deterministic bound for **any** positive-probability history with visited sites of radii at most $R$ is
$$
 E_j(t)\le C_\gamma R^{16}E_j(0).
$$
Indeed a monomial has at most 13 indicator factors. Replacing their initial bounds by observed indicators multiplies it by at most $(R/\gamma)^{13}$, since $a_w\ge\gamma/R$ at any seen site. This bounds $L_j+D_j$ by $(R/\gamma)^{13}D_j(0)$; it likewise bounds the sum of accrued conditional variances plus $F_j(t)$ by $(R/\gamma)^{13}F_j(0)$. A realized centered increment has square at most $2R/\gamma$ times its conditional variance, by the lower bound on the probability of its realized atom. There are at most $R^2$ such increments; Cauchy–Schwarz yields $M_j(t)^2\le(2R^3/\gamma)(R/\gamma)^{13}F_j(0)$. This proves the uniform bound. It also holds after a finite shell freezes.

## Deterministic algorithm and running time

1. If given a prescribed prefix in $[n_0]^2$, first mark its selected sites red and all other sites in that square blank. This is a positive-probability history: an intended red is never blocked by an earlier red pair because the seed has no collinear triple, and blanks always have positive probability. Write $t_0$ for the initial number of visits (zero without a prefix).
2. Choose $J\ge3$ so that $\sum_{j\ge J} E_j(t_0)<1/4$ using the uniform tail bound just proved, taking $R=\max(1,n_0)$.
3. At the next site, of radius $R$, choose a finite cutoff $K(t)\ge J$ so that $\sum_{j>K(t)}E_j(t+1)<1/(32(t+1)^2)$ for **every** legal next outcome. The uniform bound gives such a cutoff $K(t)=O(\log(R+2))$. One can choose the cutoffs by rational comparisons, using $2^{-j/4}\le(7/8)^j$ and summing the resulting geometric tail.
4. For each next outcome of positive probability compute $\sum_{J\le j\le K(t)}E_j(t+1)$ exactly, choose a minimizing outcome with a fixed tie rule, and continue.

The truncated sum is a supermartingale in the conditional law of the next visit, so its least possible next value is at most its current value. Comparing to the full nonnegative sum increases the bound by at most the stated tail allowance. Over all visits the allowances sum to less than $1/16$, so $\sum_{j\ge J} E_j(t)<1$ throughout. Every shell $j\ge J$ succeeds. Given a sufficiently large $n$, choose the power of two $N$ with $2N\le n<4N$; its successful shell lies in $[n]^2$ and contributes at least $\gamma N/2\ge\gamma n/8$ red sites.

To generate $[n]^2$, at most $n^2$ visits past the seed need be processed, at most $O(\log(n+n_0+2))$ shells at a visit, with each inspected $N\le(n+n_0+2)^{O(1)}$. All collinear tuple sums and envelope polynomials can be enumerated directly over those grids: each term has at most 13 site roles after fixing a finite pattern. Individual $\Phi_j$ values and their exact conditional changes can be computed by enumerating the same finite grids and three next outcomes. The retrospective sums can be recomputed over the recorded history if needed. Input rational numbers, probabilities and factors have polynomial bit length; a polynomial number of sums and products here has polynomial bit complexity, even using a product of the individual denominators as a common denominator. No eventual target radius is used in choosing an outcome. This proves the theorem.


## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. J. Erde, “No three points on a line,” Section 5 in D. Ellis and R. Johnson (eds.), [*A collection of open problems in celebration of Imre Leader's 60th birthday*](https://arxiv.org/html/2310.18163v1#S5), arXiv:2310.18163 (2023), Conjecture 5.1 and the following paragraph.
2. D. T. Nagy, Z. L. Nagy and R. Woodroofe, [*The extensible No-Three-In-Line problem*](https://arxiv.org/abs/2209.01447), European Journal of Combinatorics 114 (2023), 103796, Question 1.1. Preprint posted in 2022.
3. S. Korsky, [*A Linear Lower Bound for the Extensible No-Three-in-Line Problem*](https://hexagonmath.org/2611.00977v1), Hexagon preprint 2611.00977v1 (2026), Theorem 1.1 and Sections 2–5.
