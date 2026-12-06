# The edge distribution of typical \(K_{2,t}\)-free graphs

Alexey Kravatskiy  
6 December 2026

## Statements

Fix an integer $t\ge2$ and let $\mu=t-1$. All graphs below are simple and labelled on $[n]$. The forbidden $K_{2,t}$ is an ordinary subgraph, not necessarily induced. Write $E_n=\operatorname{ex}(n,K_{2,t})=(\sqrt\mu/2+o(1))n^{3/2}$ by [Füredi (1996)](https://doi.org/10.1006/jcta.1996.0067). Put $p_n=\sqrt\mu/(2\sqrt n)$.

**Theorem 1 (typical cuts).** For each fixed $\varepsilon>0$, there is $c>0$ such that a uniformly sampled $K_{2,t}$-free graph $G$ satisfies
$$
\max_{A\cap B=\varnothing}|e_G(A,B)-p_n|A||B||\le\varepsilon n^{3/2},
\qquad
\max_A|e_G(A)-p_n|A|^2/2|\le\varepsilon n^{3/2}
$$
simultaneously with probability at least $1-\exp(-c n^{3/2})$ for all large $n$. Here $e_G(A)$ counts internal edges and $e_G(A,B)$ counts cross edges of disjoint sets. In particular $e(G)/E_n\to1/2$ in probability and $\alpha(G)=o(n)$ with high probability.

**Theorem 2 (edge weights and fixed-size counts).** Let $Z_n(\lambda)=\sum_I\lambda^{e(I)}$, summed over the $K_{2,t}$-free graphs on $[n]$. For some $\eta>0$ and all fixed $\lambda\in[1-\eta,\infty)$,
$$
\log Z_n(\lambda)=E_n\log(1+\lambda)+o(n^{3/2}),
$$
uniformly on compact subintervals of this range. If integers $0\le m\le E_n$ satisfy $m/E_n\to\rho\in[(1-\eta)/(2-\eta),1]$, the log number with exactly $m$ edges is $(h(\rho)+o(1))E_n$, where $h(x)=-x\log x-(1-x)\log(1-x)$, with the usual continuous endpoint values.

The stronger half-extremal concentration was discussed for bipartite forbidden graphs by [Balogh and Samotij (2010), §1](https://www.math.tau.ac.il/~samotij/papers/C4-free-dist-corrected.pdf#page=2). It is not the separately numbered weaker conjecture, which only asks for fixed-positive separation from zero and extremality. Their [2011 paper](https://doi.org/10.1112/jlms/jdq086) gives fixed-constant bounds for $K_{2,t}$. [Yang (October 2026)](https://arxiv.org/abs/2610.39595v1) and [Yang (November 2026)](https://arxiv.org/abs/2611.39808v1) determine the leading unweighted log counts. We build on those results with activities on the original edges.

## 1. Weighted matching bound

For a finite simple graph $F$ with edge activities $w_e>0$, put
$$
M_w(F)=\sum_{M\text{ matching}}\prod_{e\in M}w_e,\qquad
\Psi_w(F)=\frac12\sum_{v:d(v)>0} \frac{\sum_{e\ni v}\log(1+w_e)}{\sqrt{d(v)}}.
$$
We prove that $\log M_w(F)\le\Psi_w(F)$ when all $w_e\in[1-\eta,1+\eta]$ for a fixed sufficiently small $\eta>0$, and also when all activities equal any single $\lambda\ge1$.

Write $L_-\le\log(1+w_e)\le L_+$ and $L=2L_--L_+$. For a vertex of current degree $d\ge2$, deleting one edge causes a local potential drop at least
$$
\frac12(\sqrt d-\sqrt{d-1})\big((1+k)L_--kL_+\big)
\ge \frac L2(\sqrt d-\sqrt{d-1}),\qquad k=\sqrt{(d-1)/d}.
$$
This follows by substituting $L_-$ on the removed incidence and $L_+$ on the remaining $d-1$ incidences in the difference of denominator expressions. At degree one the drop is at least $L/2$, and the whole initial contribution of a degree-$d$ vertex is at least $L\sqrt d/2$. In particular the local potential is nondecreasing when adding incidences at activities close enough to one, or at a single homogeneous activity.

The potential adds over components and the matching partition function multiplies. Isolated vertices have no effect and a single-edge component attains equality. Otherwise use induction on the number of edges and consider a connected $F$. Choose $u$ of largest degree $d$ and a neighbor $v$ of maximum degree $s$ among its neighbors. Let $\Delta_j=\sqrt j-\sqrt{j-1}$, and write
$$
a=\tfrac12(\Delta_d+\Delta_s),\qquad
b=\tfrac12\big(\sqrt d+\sqrt s+(d-1)\Delta_s+(s-1)\Delta_d\big).
$$
Omitting $uv$ loses at least $La$ from $\Psi_w$, and including it and deleting $u,v$ loses at least $Lb$. For the latter, delete the original whole contributions of the two vertices, and then account at surviving neighbors first for edges from $u$ (degree bound $s$ there) and then those from $v$ (bound $d$). A surviving neighbor hit twice only decreases in degree, and $\Delta_j$ increases as $j$ decreases. The inclusion branch acquires the factor $w_{uv}$.

For $(d,s)\notin\{(2,2),(3,2)\}$, [Yang's Lemma 5.1 and §5.2](https://arxiv.org/html/2610.39595v1#S5) give $2^{-a}+2^{-b}<1$ for every $d\ge2$. To preserve it under perturbation, choose a fixed closed neighborhood of unit activities where $L$ is bounded below positively. Uniformly for large $d$, $1-e^{-La}\gg d^{-1/2}$ since $1/(2\sqrt d)\le a\le1$, whereas $\max_e w_e\,e^{-Lb}\ll \exp(-c\sqrt d)$ since $b\ge\sqrt d/2$. For the remaining finitely many $d,s$, strictness at $1$ gives the inequalities on a small common interval by continuity.

For $(d,s)=(3,2)$, let $x$ be the other neighbor of $v$. If $d(x)\le2$, all three outer incidences of $\{u,v\}$ land on vertices of degree at most two, giving the sharper loss coefficient
$$b'=(\sqrt3+\sqrt2+3\Delta_2)/2.$$
Yang's strict inequality also holds with $b'$ in this case. If $d(x)=3$, then $u,x$ are not adjacent, since all neighbors of $u$ have degree at most two. Split at $v$ into unmatched, matched to $u$, or matched to $x$. Removing $v$ costs at least $La_0$ with $a_0=\sqrt3-\sqrt2/2>1$. After removing $v$, either choice $u$ or $x$ has degree two and both its neighbors have degree at most three, so removing that vertex costs at least another $La_0$. The normalized bound $e^{-La_0}+2\max_e w_e\,e^{-2La_0}<1$ holds near unit activities.

For $(d,s)=(2,2)$, the connected graph is a path or a cycle. At an end edge of a path, the losses are at least $L/\sqrt2$ and $L\sqrt2$; the strict comparison at unit activities persists. For a cycle $C_m$, the unweighted matching counts $c_3=4,c_4=7$ and $c_m=c_{m-1}+c_{m-2}$ for $m\ge5$ give
$$
c_m\le r^m,\quad r=\max\{4^{1/3},7^{1/4},(1+\sqrt5)/2\}<2^{1/\sqrt2}.
$$
Thus $M_w(C_m)\le r^m\max(1,\max_e w_e)^{m/2}$ and $\Psi_w(C_m)\ge mL_-/\sqrt2$. The strict gap per vertex persists uniformly in $m$. This completes the perturbation proof.

For homogeneous $\lambda\ge1$, put $q=1+\lambda$ and $L=\log q$. Every two-branch verification above uses $0<a\le1$ and $b\ge1$. The ratio $(q-1)q^{-b}/(1-q^{-a})$ is nonincreasing: its logarithmic derivative with respect to $\log q$ is
$$
q/(q-1)-b-a/(q^a-1)\le1-b
$$
by $q^a-1\le a(q-1)$. In the second $(3,2)$ case use $2(q-1)q^{-2a_0}/(1-q^{-a_0})$ instead; its logarithmic derivative is less than $2-2a_0<0$ for $q\ge2$. For cycles, the weighted polynomials obey $c_m(\lambda)=c_{m-1}(\lambda)+\lambda c_{m-2}(\lambda)$ for $m\ge5$, by the path recursion and the split at a cycle edge. This applies the two-branch comparison with $a=1/\sqrt2,b=\sqrt2$. The base polynomials $c_3=3q-2,c_4=2q^2-1$ have log derivatives at most $3/2,16/7$, below $3/\sqrt2,4/\sqrt2$, respectively. Both strict base comparisons at $q=2$ persist. The desired weighted matching inequality follows.

## 2. Carry the activities through the encoding

Fix a partition $A_1,\dots,A_k$ of $[n]$ into a constant number of classes. Allow empty classes. An original edge between classes $i,j$ has activity $w_{ij}=w_{ji}\in[1-\eta,1+\eta]$. Write $Z_n(w)$ for the weighted count. We claim, uniformly over partitions and weights,
$$
\log Z_n(w)\le
\frac{\sqrt\mu}{2}\sum_i |A_i|
     \left(\sum_j |A_j|\log^2(1+w_{ij})\right)^{1/2}+o(n^{3/2}). \tag{1}
$$
For one class the same inequality holds under any homogeneous activity in our matching bound, uniformly on compact intervals.

Apply [Yang's November container proof, §§2–3](https://arxiv.org/html/2611.39808v1#S3) with $s=2$; admissibility is then exactly $K_{2,t}$-freeness. The maps preserve the label of each original vertex pair.

- In Lemma 3.3, the initial container index and high-degree host removal have arbitrarily small entropy on the $n^{3/2}$ scale. First choose the coarse parameter $K$ so the index cost is small, then choose its discarded fraction $\delta$ so both $\delta K\log(e/\delta)$ and $\delta K\log\max(1,\max w_{ij})$ are small. Afterwards choose the host degree cap as in that proof. At most $\delta K n^{3/2}$ selected edges are removed, so their weight is covered by the same arbitrarily small budget.
- In the bounded-degree host, Lemma 3.7 explicitly removes $o(n^{3/2})$ selected edges with $\exp(o(n^{3/2}))$ possible records. Theorem 2.3 and Lemmas 3.9–3.10 then place the surviving graph in a container $C$ and remove at most $n^{1+o(1)}$ short-pair endpoints and at most one surviving selected edge per large part. The latter is $O(e(C)/L)=o(n^{3/2})$, with Yang's part-size parameter $L\to\infty$. The edge sets deleted, together with the retained subgraph and container indices, reconstruct each original graph. Their original weights cost at most $\max(1,\max w_{ij})$ per selected removed edge, including when some activities are below one. Index, record and weight overhead in this step is uniformly $\exp(o(n^{3/2}))$.
- The retained subgraph uses no large part and at most one edge in each small part at each endpoint. Each small part $P$ of a row $a$ becomes a split vertex $(a,P)$. Every edge in small parts at both endpoints joins the corresponding split vertices, inheriting its original activity. Retained subgraphs are thus matchings in the auxiliary graph. The matching estimate bounds its log partition function by at most
  $$
  \frac12\sum_{a,b} f_a(b)\log(1+w_{i(a),i(b)}),
  $$
  where $f_a(b)=|P|^{-1/2}$ if $b$ belongs to a small part $P$ at row $a$, and zero otherwise. To obtain this expression, extend each split vertex from its actual activity list to the full $|P|$ incidences: the local matching potential is nondecreasing under that extension, as proved above.

For any set $A$ of rows, the squared norm of $\sum_{a\in A}f_a$ is at most
$$
\mu|A|^2+2e(C)+2(\mu+1)B(C)=\mu|A|^2+o(n^2). \tag{2}
$$
The diagonal sum is at most $2e(C)$ by disjointness of the small parts within each row. For distinct rows $a,b$, Yang Claim 3.12 bounds their inner product by $\mu+(\mu+1)|\mathcal B_{\{a,b\}}(C)|$: group common columns by the pair of small parts that contain them. Each group contributes at most one, and removal of the maximum packing $\mathcal B_{\{a,b\}}(C)$ leaves at most $\mu$ nonempty groups, since columns in distinct groups are not partners. The sum of packing sizes is $B(C)=o(n^2)$ uniformly by Lemma 3.8, and $e(C)=O(n^{3/2})$. This gives (2) for arbitrary row supports. Apply Cauchy–Schwarz separately to each row class $A_i$, against the coordinate vector with values $\log(1+w_{ij})$ on $A_j$. The norm errors cost $o(n^{3/2})$ uniformly, even if a class is empty or small. Adding the recording costs and taking the first coarse error to zero proves (1).

## 3. Edge counts and simultaneous cuts

All subgraphs of one extremal graph give the lower bound $(1+\lambda)^{E_n}$. A single class in (1) gives the upper bound with the same leading logarithm. For fixed $0<\rho<1$ in the asserted interval, the number with $m$ edges is at most $Z_n(\lambda)\lambda^{-m}$ with $\lambda=\rho/(1-\rho)$, and at least $\binom{E_n}{m}$. Stirling's formula yields Theorem 2. At $\rho=1$ the lower bound is one and the upper bound has rate tending to zero as fixed $\lambda$ increases after $n\to\infty$.

For Theorem 1, use a symmetric zero-one matrix $(\tau_{ij})$ of marked class pairs and set $w_{ij}=\exp(h\tau_{ij})$ for small $h$. With $a_i=|A_i|/n$, the leading upper envelope in (1) divided by $n^{3/2}$ is
$$
B(h)=\frac{\sqrt\mu}{2}\sum_i a_i
 \left(\sum_j a_j\log^2(1+e^{h\tau_{ij}})\right)^{1/2}.
$$
It satisfies $B(0)=\sqrt\mu\log(2)/2$ and $B'(0)=(\sqrt\mu/4)\sum_{ij}a_i a_j\tau_{ij}$, with a uniform $O(h^2)$ remainder near zero. Indeed each square-root argument remains uniformly positive. The logarithm of the unweighted normalizing count has the same leading value at zero. Exponential Markov with a fixed sufficiently small $h$ of either sign bounds each fixed fractional deviation of the marked edge count from $B'(0)n^{3/2}$ by $\exp(-c n^{3/2})$.

Mark both symmetric classes of the cut between disjoint $A,B$, or mark internal edges of $A$ alone, to obtain the centers in Theorem 1. Union bound over at most $3^n$ disjoint ordered pairs and $2^n$ internal sets. The conclusions for the total edge count and independence number now follow by taking $A=[n]$ and by ruling out independent $A$ of any fixed positive fractional size, respectively.

Neither theorem concerns induced forbidden copies or the largest allowed subgraph of a separate random host.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

1. J. Balogh and W. Samotij, *Almost All \(C_4\)-Free Graphs Have Fewer than \((1-\varepsilon)\operatorname{ex}(n,C_4)\) Edges*, SIAM Journal on Discrete Mathematics 24 (2010), 1011–1018. [doi:10.1137/09074989X](https://doi.org/10.1137/09074989X). [§1, p. 2](https://www.math.tau.ac.il/~samotij/papers/C4-free-dist-corrected.pdf#page=2).
2. J. Balogh and W. Samotij, *The Number of \(K_{s,t}\)-Free Graphs*, Journal of the London Mathematical Society 83 (2011), 368–388. [doi:10.1112/jlms/jdq086](https://doi.org/10.1112/jlms/jdq086).
3. Z. Füredi, *New Asymptotics for Bipartite Turán Numbers*, Journal of Combinatorial Theory, Series A 75 (1996), 141–144. [doi:10.1006/jcta.1996.0067](https://doi.org/10.1006/jcta.1996.0067).
4. T. Yang, *The Number of \(C_4\)-Free Graphs*, 29 October 2026. [arXiv:2610.39595v1](https://arxiv.org/abs/2610.39595v1). [§5](https://arxiv.org/html/2610.39595v1#S5).
5. T. Yang, *Hypergraph Containers with Deferred Constraints*, 29 November 2026. [arXiv:2611.39808v1](https://arxiv.org/abs/2611.39808v1). [§3](https://arxiv.org/html/2611.39808v1#S3).
