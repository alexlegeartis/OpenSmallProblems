# A weighted counting transition for $K_{3,3}$-free graphs

Alexey Kravatskiy  
6 December 2026

**Abstract.** We determine the leading weighted count of labelled ordinary $K_{3,3}$-free graphs at every fixed activity $\lambda\ge2/5$, finding an exact first-order transition. When $n$ tends to infinity first and the activity or edge density then tends to zero, we obtain the sharp dilute pressure and a two-term fixed-size count.

## Statements

All graphs are simple and labelled on $[n]$. We forbid ordinary copies, not just induced copies. All logarithms are natural. Write $Z_{n;s,t}(\lambda)=\sum_G\lambda^{e(G)}$ and $C_{n;s,t}(m)$ for the count at exactly $m$ edges, both over $K_{s,t}$-free graphs. When $s=t=3$ we omit the subscripts $s,t$. Yang [1, Theorem 1.1 and Corollary 1.2](https://arxiv.org/html/2611.39808v1) determines the unweighted asymptotic. Balogh and Samotij [2, Theorem 4](https://www.math.tau.ac.il/~samotij/papers/Kmm-free-full.pdf#page=3) give an earlier fixed-size upper bound. Our results concern weighted and fixed-size enumeration, not extremal subgraphs of a random host.

**Theorem 1** (Exact positive-activity transition). For every fixed $\lambda\ge2/5$,

$$
\lim_{n\to\infty}\frac{\log Z_n(\lambda)}{n^{5/3}}
 =\frac12\max\{f_1(\lambda),f_2(\lambda)\},\qquad
 f_1(\lambda)=\log(1+\lambda),\quad
 f_2(\lambda)=2^{-5/3}\log(1+4\lambda+2\lambda^2).
$$

There is a unique positive crossing $\lambda_c>2/5$, with $\lambda_c=0.40948939\ldots$. The extremal-host exponent $\tfrac12\log(1+\lambda)$ is correct for $\lambda\ge\lambda_c$ and is strictly exceeded by the lower limit for every $0<\lambda<\lambda_c$. There is a strict upward derivative jump with respect to $\log\lambda$ at $\lambda_c$. Under the law proportional to $\lambda_c^{e(G)}$, every fixed positive neighborhood of either one-sided slope contains $e(G)/n^{5/3}$ with probability $\exp(-o(n^{5/3}))$. The complement of any fixed positive enlargement of the interval between the slopes has probability $\exp(-\Omega(n^{5/3}))$.

The coexistence assertion is only on the exponential scale. It does not determine limiting probabilities or the counts at intermediate cardinalities. The exact fixed-$\lambda$ formula throughout $0<\lambda<2/5$ is not determined here.

**Theorem 2** (Dilute pressure and entropy). Fix integers $2\le s\le t$, and set

$$
r=1-\frac1s,\quad B=(t-s+1)^{1/s},\quad N=n^{1+r}.
$$

Suppose $\operatorname{ex}(n,K_{s,t})=(B/2+o(1))N$. This holds for every fixed $K_{2,t}$ [3](https://doi.org/10.1006/jcta.1996.0067) and for $K_{3,3}$ ([4](https://doi.org/10.4153/CMB-1966-036-2), [5](https://doi.org/10.1017/S0963548300001814)). Define

$$
\psi(z)=\max_{p\in[0,1]}\left(H(p)+\frac p2(\log(zp)-1)\right),
 \quad L_r=\max_{z>0}\frac{\psi(z)}{z^r},\quad K=B L_r,
$$

where $H(p)=-p\log p-(1-p)\log(1-p)$ with the usual continuity convention at the endpoints. Then

$$
\lim_{\lambda\downarrow0}\liminf_{n\to\infty}
     \frac{\log Z_{n;s,t}(\lambda)}{\lambda^r N}
 =
 \lim_{\lambda\downarrow0}\limsup_{n\to\infty}
     \frac{\log Z_{n;s,t}(\lambda)}{\lambda^r N}=K.
$$

If $m_n/N\to x>0$ at each fixed $x$, then both the lower and upper $n$-limits of $N^{-1}\log C_{n;s,t}(m_n)$ have the expansion

$$
\frac{x}{r}\left(\log(1/x)+1+\log(rK)\right)+o(x)
  \qquad (x\downarrow0).
$$

In each statement, the $n$-limits are taken first.

For $K_{3,3}$, $K=0.2903065926\ldots$, and the entropy expansion is $1.5x\log(1/x)-0.96342421\ldots\,x+o(x)$. The coefficient $1.5$ in the upper bound already follows from [2, Theorem 4](https://www.math.tau.ac.il/~samotij/papers/Kmm-free-full.pdf#page=3); the matching lower bound and linear term are the additional conclusions. Theorems 1 and 2 address different regimes.

## Two-ended matching encodings and lifts

We use the following consequence of Yang’s construction. In addition to bounding the overhead, we need to preserve the two physical endpoints of each retained edge.

**Lemma 1** (Matching encoding). For fixed $s,t$ and any $\delta>0$ and sufficiently large $n$, the $K_{s,t}$-free graphs on $[n]$ can be encoded by a record with at most $\exp(\delta N)$ possible values and a matching of a simple graph $F$ determined by the record. The record identifies all deleted edges; one may arrange at most $\delta N$ deletions per input graph. Matching edges are the retained physical edges under a label-preserving injection. For every $\varepsilon>0$, for large enough $n$ the choices can satisfy

$$
\sum_{v\in V(F)}d_F(v)^r\le (B+\varepsilon)N.
$$

*Proof.* In the proof of [1, Lemma 3.3](https://arxiv.org/html/2611.39808v1), the initial coarse host index and labels of selected edges deleted to cap the host degree at $\Lambda n^r$ cost an arbitrarily small log-rate in $N$. The selected deletions themselves are arbitrarily few relative to $N$. The resulting host has original vertex labels.

For $s\ge3$, peel vertices whose degree in the selected graph is less than $\lceil\eta n^r\rceil$, as in [1, §3.5](https://arxiv.org/html/2611.39808v1). The surviving vertex set $W$ has at most $2^n$ choices. The peeled edges are at most $\eta n^r(n-|W|)+O(n)$ among at most $\Lambda n^r(n-|W|)$ host edges, and their record has log-rate $O_\Lambda(\eta\log(1/\eta))$ in $N$. Choose $\eta$ small. For any fixed small $\alpha>0$, Yang’s Claims 3.15–3.17 give a projection record with $q=O(n^{1-2/s})$ bipartite hosts and pairwise disjoint row sets $Y_j\subseteq W$, each of size $O(n^{2/s})$. Its log-rate is $o(N)$. All but at most $\alpha\Lambda N$ selected edges belong to the set $E^*$ of physical edges covered exactly twice. Each edge of $E^*$ has one distinct original endpoint in each of the two relevant row sets. The projection injections retain both original labels. The selected edges outside $E^*$ cost $O_\Lambda(\alpha\log(1/\alpha))N$ in the record. Choose $\alpha$ small after $\eta$.

For each host, apply the inner encoding of [1, Theorem 2.3 and Lemmas 3.7, 3.9–3.10](https://arxiv.org/html/2611.39808v1). It records the inner container and the labels of selected edges to discard, at a joint log cost of $o(n^{1+1/s})$ per host, uniformly. The number of selected deletions is also $o(n^{1+1/s})$: Lemma 3.7 bounds the selected edges in both initial removals, while the subsequent encoding deletes one endpoint of each short pair as needed and at most one surviving edge per large part. The remaining selected edges meet each small part of their row at most once. Discard a physical edge if either of its two local records discards it. Their combined cost is $o(q n^{1+1/s})=o(N)$; the records identify all these physical edges.

Create one vertex of $F$ for each small part in each row. For each eligible physical edge of $E^*$, join its two small parts if the edge belongs to a small part at each end. These vertices, sometimes called ports, carry their original row labels. No loop or parallel edge is introduced, because each physical edge is an unordered pair of distinct original vertices and each endpoint determines a unique port for that edge. The retained physical edges form a matching of $F$. In a projection with $m$ rows, Lemma 3.11 of [1](https://arxiv.org/html/2611.39808v1) gives

$$
\sum_{\text{all small parts }P}|P|^r
               \le B m n^r+o(n^{1+1/s}).
$$

Each degree in $F$ is at most the corresponding $|P|$; $\sum_j |Y_j|\le n$. Summing the display proves the degree budget.

For $s=2$, Yang directly splits the original rows in the sole bounded-degree host into small parts, as in his proof of Proposition 3.6 in [1, §3.4](https://arxiv.org/html/2611.39808v1). Each retained physical edge already has one small part at each end, and Lemma 3.11 gives the same degree budget. Thus no peeling or projection is necessary in this case. The combined log rates and deletion counts can be made less than $\delta N$ by choosing the fixed small parameters in order and taking $n$ sufficiently large. ◻

For a fixed $\lambda>0$, a record deleting at most $\delta N$ selected edges contributes a factor at most $\max(1,\lambda)^{\delta N}$, since a matching edge carries its physical activity once. Letting $\delta$ approach zero after the $n$-limit therefore transfers any uniform degree-budget bound on matching pressure to the graph problem.

The reverse construction uses an arbitrary width $a\ge1$. Replace every vertex of a fixed $K_{s,t}$-free base graph on $\lfloor n/a\rfloor$ vertices by an independent labelled fiber of size $a$. Replace each base edge independently by a partial matching between its two fibers. Put any remaining vertices aside as isolates. Two vertices in the same fiber cannot have a common neighbor in the lift. Thus a copy of $K_{s,t}$ would project injectively on each side; coincident fibers across the two sides are impossible since they would require an internal fiber edge. Hence the projection would be a copy in the base graph. The patch choices are recoverable from the graph. If $M_{a}(\lambda)$ is the matching partition function of $K_{a,a}$, and the base is extremal, this proves

$$
\liminf_n N^{-1}\log Z_{n;s,t}(\lambda)
   \ge \frac B2 a^{-1-r}\log M_a(\lambda)
 \tag{1}
$$

under the sharp extremal assumption, for every fixed $a$.

## The positive-activity matching bound

**Lemma 2**. For every finite simple graph $F$ and every $\lambda\ge2/5$, letting $L=\max\{f_1(\lambda),f_2(\lambda)\}$, its matching partition function satisfies

$$
\log M_F(\lambda)\le\frac L2\sum_v d_F(v)^{2/3}.
$$

*Proof.* Let $r=2/3$, $h_k=k^r-(k-1)^r$ and $\Phi(F)=\tfrac12\sum_v d_F(v)^r$. We adapt the matching recursion of [6, §5](https://arxiv.org/html/2610.39595v1#S5). Induct on the number of edges. Components count multiplicatively, $\Phi$ is additive, and $K_2$ obeys the bound by $L\ge\log(1+\lambda)$.

If a connected component has maximum degree $d\ge3$, choose a vertex of degree $d$ and a neighbor of largest degree $j$ among its neighbors. Split on their edge. Omitting it decreases $\Phi$ by $a=(h_d+h_j)/2$; including it and deleting both endpoints decreases it by at least

$$
b=\tfrac12(d^r+j^r+(d-1)h_j+(j-1)h_d).
$$

In the latter accounting, the other neighbors of the first vertex initially have degree at most $j$, and all vertices have degree at most $d$. Charge these first incidences before those of the other endpoint, so concavity of $k^r$ handles any overlap. It suffices to show

$$
e^{-La}+\lambda e^{-Lb}<1.
 \tag{2}
$$

At $L=\log q$ with $q=1+\lambda$, the logarithmic derivative of $(q-1)q^{-b}/(1-q^{-a})$ with respect to $\log q$ is

$$
\frac q{q-1}-b-\frac a{q^a-1}\le 1-b<0.
$$

Indeed $0<a\le1$ and $q^a-1\le a(q-1)$ by concavity, while $b>1$ for $d\ge3$. Consequently it suffices to check (2) at $\lambda=2/5, L=t_0=\log(7/5)$; increasing $L$ then only improves the bound.

For $d\ge8$, set $u=d^{1/3}\ge2$. The mean-value bound $h_k\ge(2/3)k^{-1/3}$ gives $a\ge2/(3u)$ and

$$
b\ge \tfrac12\bigl(d^{2/3}+j^{2/3}
                +(2/3)(d-1)j^{-1/3}\bigr)
   \ge \tfrac12\bigl(d^{2/3}+3^{1/3}(d-1)^{2/3}\bigr)
   \ge (23/20)u^2 .
$$

For the middle inequality minimize $y^2+2(d-1)/(3y)$ over $y=j^{1/3}>0$; the last follows from $(147/64)^{1/3}>13/10$. As $1/3<t_0<2/5$,

$$
1-e^{-t_0a}\ge t_0a(1-t_0a/2)\ge8/(45u),
  \qquad (2/5)e^{-t_0b}\le(2/5)e^{-23u^2/60}<8/(45u).
$$

For the last inequality, $e^{23u^2/60}/u$ is increasing for $u\ge2$, and $e^{23/15}>9/2$ by the Taylor sum through order 5. For $3\le d\le7$, the 25 pairs $1\le j\le d$ are covered by the exact certificate in Appendix A.

For maximum degree 2 consider each entire connected path or cycle. Put $x=e^{2^rL/2}$ and $y,z=(1\pm\sqrt{1+4\lambda})/2$. The cycle of length $m\ge3$ has matching partition function $y^m+z^m$: the cyclic edge-occupancy bits have transfer matrix $\bigl(\begin{smallmatrix}1&\lambda\\1&0\end{smallmatrix}\bigr)$. By the definition of $f_2$, $x\ge(y^4+z^4)^{1/4}>y$. For even $m\ge4$, the $\ell^m$ norm of $(y,|z|)$ is at most its $\ell^4$ norm; for odd $m$ the sum is less than $y^m$. Thus every cycle meets the bound. For a path of at least two edges split on an end edge. Omitting it costs $2^r/2$ in $\Phi$; including it and deleting the endpoints costs at least $2^r$, since the next incidence costs at least $h_2$. The induction holds because $x^{-1}+\lambda x^{-2}<1$ from $x>y$. This exhausts the cases. ◻

Combine Lemmas 1 and 2 for $s=t=3$. Brown and Füredi give $B=1$ and the sharp all-$n$ extremal asymptotic ([4](https://doi.org/10.4153/CMB-1966-036-2), [5](https://doi.org/10.1017/S0963548300001814)). Widths $a=1,2$ in (1) match the two branches of the upper bound. In fact the same positive-activity formula with prefactor $(t-2)^{1/3}/2$ holds whenever $K_{3,t}$ attains Füredi’s sharp constant.

Write $\gamma=2^{5/3}$ and $D(\lambda)=\log(1+4\lambda+2\lambda^2)-\gamma\log(1+\lambda)$. The derivative has the sign of $(4-\gamma)+(8-4\gamma)\lambda+(4-2\gamma)\lambda^2$. It is positive and then negative, with one sign change. Since $D(0)=0$ and $D(\lambda)\to-\infty$, the positive crossing is unique and $D'(\lambda_c)<0$. The exact inequalities $\gamma<127/40$ and $73^{40}5^{47}>7^{127}$ give $D(2/5)>0$. Below the root the width-two lift therefore beats the width-one exponent, even below the proved positive-activity formula range.

At the root both lift constructions have the full exponential rate. Within a fixed-width construction the patch sizes are independent bounded random variables under its own activity law. The limiting scaled mean for branch $i$ is $\tfrac12\lambda_c f_i'(\lambda_c)$, and cardinality concentrates there. Comparing each construction’s total weight with $Z_n(\lambda_c)$ proves the stated neighborhood lower probabilities. The inequality $D'(\lambda_c)<0$ gives the strict derivative jump. Applying exponential Markov with small positive and negative $h$ to $Z_n(\lambda_c e^h)/Z_n(\lambda_c)=\mathbb E_{\lambda_c}e^{h e(G)}$ uses the exact pressure on both sides and yields the claimed upper tails. This completes Theorem 1.

## A uniform dilute matching bound

**Lemma 3**. Fix $0<r<1$. Uniformly over all finite simple graphs $F$, as $\lambda\downarrow0$,

$$
\log M_F(\lambda)\le (L_r+o(1))\sum_v(\lambda d_F(v))^r .
$$

*Proof.* Write $d_v=d_F(v)$, $X_v=\lambda d_v$, and $b=\lambda^{-3/4}$. Delete edges at vertices with $d_v<b$. Ignoring matching constraints on these edges costs at most

$$
\lambda\sum_{d_v<b}d_v
      \le(\lambda b)^{1-r}\sum_{d_v<b}X_v^r
      =o\Bigl(\sum_{d_v<b}X_v^r\Bigr)
$$

in log pressure. Let $R$ consist of the remaining vertices. Use $d_v,X_v$ from the original $F$ as upper budgets, even if some incident edges were removed.

Take a random matching of $F[R]$ under its activity law and write $S$ for the vertices it covers, $p_v=\mathbb P(v\in S)$. Let $\operatorname{PM}_\lambda(F[S])$ be the weighted perfect-matching partition function on $S$. Summing by $S$, its marginal probability is $\operatorname{PM}_\lambda(F[S])/M_{F[R]}(\lambda)$; hence, by entropy subadditivity,

$$
\log M_{F[R]}(\lambda)
     =\operatorname{Ent}(S)+\mathbb E\log\operatorname{PM}_\lambda(F[S])
     \le\sum_{v\in R}H(p_v)+\mathbb E\log\operatorname{PM}_\lambda(F[S]).
 \tag{3}
$$

We interpret the empty-set perfect-matching weight as 1.

Set $c_u=1/\max(p_u,\sqrt\lambda)$ and $c_+=\lambda^{-1/2}$. For $p_v>0$, the conditional weighted-neighbor sum obeys

$$
\mathbb E[C_v(S)\mid v\in S]\le X_v+\lambda c_+,\qquad
 C_v(S)=\lambda\sum_{u\in N_{F[R]}(v)\cap S}c_u .
 \tag{4}
$$

Draw independent Gibbs matchings conditioned respectively on $v$ covered and uncovered. Their symmetric difference has an alternating path starting at $v$. Exchange the colors on that path, then swap global colors. This is a probability-preserving involution of the conditioned product: combined weight, path and conditions are preserved. In particular switching the first matching on that path couples its conditional law to the uncovered law. Only the two endpoints can change covered status, so the sum not counting $v$ changes by at most $\lambda c_+$. Its unconditional expectation is at most $X_v$, since $p_uc_u\le1$. This proves (4). Vertices with $p_v=0$ need no conditional estimates; every $p_v<1$ because the empty matching has positive weight.

For fixed $S$ supporting a perfect matching let $A$ be the symmetric matrix of $F[S]$ with entries $\lambda$ for edges. The inequality $\operatorname{PM}_\lambda(F[S])^2\le\operatorname{per}(A)$ holds by encoding an ordered pair of perfect matchings as directed cycles: doubled edges become 2-cycles; for a nontrivial alternating cycle choose the orientation whose outgoing edge at the smallest vertex comes from the first matching. The pair is recoverable and the weight is preserved.

Use the random-order entropy argument of Radhakrishnan [7](https://doi.org/10.1006/jcta.1996.2727) with comparison weights $c_u A_{vu}$. Draw a permutation with probability proportional to its product of matrix entries; reveal rows in independent continuous random priority order. Conditional on the prior assignments, the row entropy plus expected log entry is at most the expected logarithm of the sum of available comparison weights minus the expected $\log c_{\sigma(v)}$. Indeed this is the entropy variational inequality for the available choices. Conditional on the entire permutation and on the priority of row $v$, its assigned column is free; each other neighboring column is free with probability $x$, the fraction of priorities above that of $v$. Concavity of $\log$ and averaging over $x\in[0,1]$ give

$$
\log\operatorname{per}(A)\le
      \sum_{v\in S}\int_0^1\log(\lambda c_+ +x C_v(S))\,dx
               -\sum_{u\in S}\log c_u .
$$

Here the expectation of the entropy plus log entry over the revelation order sums to the log permanent, and each column weight subtraction occurs once.

Apply Jensen’s inequality to the integral conditional on $v\in S$ and use (4). Put $q=\lambda c_+/X_v$, so $q\le\lambda^{1/4}$. Its conditional expectation is at most

$$
\log X_v+\int_0^1\log(q+x(1+q))\,dx
       \le \log X_v-1+O(q\log(1/q)).
$$

To see this, compare $q+x(1+q)$ with $(1+q)(x+q)$ and integrate $\log(x+q)$. Thus (3) and the permanent comparison give a total upper bound

$$
\sum_{v\in R}\left[H(p_v)+
        \frac{p_v}{2}\bigl(\log(X_v\max(p_v,\sqrt\lambda))-1\bigr)\right]
       +O\bigl(|R|\lambda^{1/4}\log(1/\lambda)\bigr).
$$

Replacing $\max(p_v,\sqrt\lambda)$ by $p_v$ increases the needed error bound by at most $\sqrt\lambda/(2e)$ per vertex, using $a\log(1/a)\le1/e$. Since $X_v\ge\lambda^{1/4}$ on $R$ and $r<1$, both errors are $o(\sum_{v\in R}X_v^r)$. The remaining summand is at most $\psi(X_v)\le L_r X_v^r$, which proves the result with a uniform error. ◻

## Sharp dilute constants and the fixed-size count

The unique maximizing $p=p(z)$ in $\psi(z)$ satisfies $p=z(1-p)^2$, by strict concavity and differentiation in $p$. Consequently $\psi(z)=-\log(1-p)-p/2$ and $z\psi'(z)=p/2$. The ratio $\psi(z)/z^r$ tends to zero at zero and infinity: $\psi(z)=O(z)$ at zero and grows at most logarithmically at infinity. Its unique critical point $z_*$ is given by the unique $p_*\in(0,1)$ with

$$
-\log(1-p_*)=\frac{1+r}{2r}p_*,
    \qquad z_*=\frac{p_*}{(1-p_*)^2},\qquad
     L_r=\frac{p_*}{2r z_*^r}.
$$

Uniqueness follows because $-\log(1-p)/p$ increases strictly from 1 to infinity.

For the pressure upper bound, apply Lemma 3 to the port graph in Lemma 1. At each fixed small $\lambda$ the record overhead approaches zero in the normalized $n$-limit. Thus the upper dilute constant is $B L_r$ even without the sharp extremal assumption. For the lower bound choose $a$ to be the nearest integer to $z_*/\lambda$, fixed before $n$ grows, and $j$ nearest to $p_*a$. The $j$-edge matchings in $K_{a,a}$ give

$$
M_a(\lambda)\ge \binom aj^2 j!\lambda^j.
$$

By Stirling’s formula, the logarithm on the right is $2a(\psi(z_*)+o(1))$ as $\lambda\downarrow0$. Equation (1) yields the matching lower constant $B L_r$.

For the coefficient upper bound at fixed $x$, use $C_{n;s,t}(m_n)\lambda^{m_n}\le Z_{n;s,t}(\lambda)$ with $\lambda=(x/(rK))^{1/r}$. This gives $(x/r)(\log(1/x)+1+\log(rK))+o(x)$ in the indicated limits. For the lower bound choose $a$ nearest to $((B/2)p_*/x)^{1/r}$. Let $e_0$ count base edges. Allocate the exact total $m_n$ by choosing a size $j_e$ at each base edge, either $\lfloor m_n/e_0\rfloor$ or $\lceil m_n/e_0\rceil$, in predetermined positions. For sufficiently small $x$, after $n\to\infty$ the values $j_e/a=p_*+O(1/a)$ lie strictly between zero and one. The number of different lifts is at least $\prod_e\binom a{j_e}^2 j_e!$. By Stirling, dividing its logarithm by $m_n$ gives

$$
\log a+\frac{2H(p_*)}{p_*}+\log p_*-1+o(1)
      =\log a-\log z_*+\frac1r+o(1).
$$

The errors are in the successive limits; the $\log a$ term is exact per chosen edge, so no rounding error multiplies it. Since $rK=(B/2)p_*/z_*^r$, this is exactly the required coefficient lower bound after multiplying by $m_n/N$. This completes Theorem 2.

## Appendix. Finite matching certificate

The normalized two-branch recurrences in (2) at $\lambda=2/5$, $L=t_0=\log(7/5)$, have the following strict row bounds:

$$
\begin{array}{c|ccccc}
 d&3&4&5&6&7\\ \hline
 \max_{1\le j\le d}
   \bigl(e^{-t_0a(d,j)}+(2/5)e^{-t_0b(d,j)}\bigr)
   &<0.997&<0.980&<0.969&<0.959&<0.952
 \end{array}
$$

To reproduce them with integers, set $B_0=10^6$ and compute $v_k=\lfloor B_0 k^{2/3}\rfloor$ by integer cube roots. Use $v_k/B_0$ for a lower bound on $k^{2/3}$ and $(v_k-v_{k-1}-1)/B_0$ for a lower bound on $h_k$. The first two odd terms in the $\operatorname{atanh}(1/6)$ series give $t_0>109/324$. For each resulting rational lower bound $A/D_0$ on the exponent, use the reciprocal of $\sum_{\ell=0}^{12}(A/D_0)^\ell/\ell!$ as the upper bound on its negative exponential, clearing positive denominators. The accompanying [verify.py](verify.py) checks all 25 inequalities and the indicated integer comparisons for the large-degree Taylor estimate and the crossing.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. T. Yang. Hypergraph containers with deferred constraints. [arXiv:2611.39808v1](https://arxiv.org/abs/2611.39808v1), 29 November 2026.
2. J. Balogh and W. Samotij. The number of $K_{m,m}$-free graphs. *Combinatorica* **31**(2) (2011), 131–150. [doi:10.1007/s00493-011-2610-y](https://doi.org/10.1007/s00493-011-2610-y).
3. Z. Füredi. New asymptotics for bipartite Turán numbers. *Journal of Combinatorial Theory, Series A* **75**(1) (1996), 141–144. [doi:10.1006/jcta.1996.0067](https://doi.org/10.1006/jcta.1996.0067).
4. W. G. Brown. On graphs that do not contain a Thomsen graph. *Canadian Mathematical Bulletin* **9**(3) (1966), 281–285. [doi:10.4153/CMB-1966-036-2](https://doi.org/10.4153/CMB-1966-036-2).
5. Z. Füredi. An upper bound on Zarankiewicz' problem. *Combinatorics, Probability and Computing* **5**(1) (1996), 29–33. [doi:10.1017/S0963548300001814](https://doi.org/10.1017/S0963548300001814).
6. T. Yang. The number of $C_4$-free graphs. [arXiv:2610.39595v1](https://arxiv.org/abs/2610.39595v1), 29 October 2026.
7. J. Radhakrishnan. An entropy proof of Bregman's theorem. *Journal of Combinatorial Theory, Series A* **77**(1) (1997), 161–164. [doi:10.1006/jcta.1996.2727](https://doi.org/10.1006/jcta.1996.2727).
