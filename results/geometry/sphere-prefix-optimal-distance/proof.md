# Optimal Distance Sums at Every Prefix on the Sphere

Alexey Kravatskiy · December 6, 2026

## Abstract

We construct an explicit deterministic sequence on the two-dimensional sphere whose first $N$ points have distance-sum deficit $O(N^{1/2})$ for every $N$. This is the optimal order and answers the sequence question in Section 15 of Steinerberger's open-problem list. The construction uses digitally ordered, reflected pairs on six equal-area coordinate patches. It does not use greedy insertion.

## Theorem

There is an explicit deterministic sequence of pairwise distinct points $x_1,x_2,\ldots\in S^2$ and an absolute constant $C$ such that for **every** integer $N\ge1$,
$$
0\le \frac43 N^2-\sum_{i,j=1}^N |x_i-x_j|\le C\sqrt N .
$$
Equivalently, its normalized $L^2$ spherical cap discrepancy is $O(N^{-3/4})$ for every prefix; Beck's general lower bound shows this order cannot be improved. We do not prove that a greedy sequence has this property.

## The construction

Split the sphere into its six cubed-sphere patches defined by which signed coordinate is largest in magnitude. For the +first patch, the map
$$
G(a,b)=\frac{(1,a,b)}{\sqrt{1+a^2+b^2}}\quad (-1\le a,b\le1)
$$
has area Jacobian $w(a,b)=(1+a^2+b^2)^{-3/2}$. Map $(u,v)\in[0,1]^2$ to $(a,b)\in[-1,1]^2$ by
$$
u=\frac{\int_{-1}^a\int_{-1}^1 w(s,t)\,dt\,ds}{\int_{-1}^1\int_{-1}^1 w(s,t)\,dt\,ds},\qquad
v=\frac{\int_{-1}^b w(a,t)\,dt}{\int_{-1}^1 w(a,t)\,dt}.
$$
The first equation determines $a$, then the second $b$; they are strictly increasing in those variables. The map and its inverse are smooth with bounded derivatives of all fixed orders on the closed squares (positive smooth density, positive diagonal derivatives); compose with $G$ and the six coordinate isometries to get charts $\Phi_1,\ldots,\Phi_6$. The pushforward of Lebesgue probability by each map is normalized uniform area restricted to that patch, which has mass $1/6$ under the sphere's probability area $\sigma$. Patch interiors are disjoint; chart edges have zero area.

Write $j=\sum_{\nu\ge0}b_\nu 2^\nu$ with binary digits $b_\nu$ eventually zero. Fix the binary expansion $\theta=0.\theta_1\theta_2\cdots$ of $\sqrt2-1$ (so the bits are not eventually constant). Define
$$
y_j=\left(\sum_{k\ge1}(b_{2k-2}\mathbin\oplus\theta_k)2^{-k},
           \ \sum_{k\ge1}(b_{2k-1}\mathbin\oplus\theta_k)2^{-k}\right),\qquad j=0,1,\dots .
$$
For each $j$, in any fixed order append the 12 points $\Phi_\ell(y_j),\Phi_\ell(\mathbf1-y_j)$, for $1\le\ell\le6$. Every coordinate is nondyadic, with the same eventual bit tail as $\theta$ for $y_j$, and its complementary tail for $\mathbf1-y_j$; no reflected coordinate can equal an unreflected one. Digit interlacing is injective, so in any given chart all nodes are distinct. Different chart interiors cannot share points.

For an aligned block $A4^k\le j<(A+1)4^k$, the first $k$ bits of the two coordinates run through every pair; all higher bits of those coordinates are constant in the block, because they come from the unchanged high digits of $A$. Thus the unreflected $y_j$'s give exactly one point per dyadic square of side $h=2^{-k}$, always at the same relative offset. Reflection permutes the squares and puts the reflected point in each at the opposite relative offset. The two nodes in each square have mean exactly its center and integrate affine functions exactly.

## Uniform bound on one aligned block

A block of $4^k$ index groups has $m=12\cdot4^k$ points. Denote its empirical probability measure by $\nu$, and signed error by $\mu=\nu-\sigma$. It suffices to show
$$
\left| \iint |x-y|\,d\mu(x)\,d\mu(y)\right|=O(h^3).
$$
The error is the sum over all parameter squares $Q$ in all charts of their pushed-forward signed measures $\mu_Q$, each equal to the two empirical atoms of total mass $h^2/6$ minus the area measure on that chart square. Each parameter measure $\eta_Q$ before pushforward has total variation $\le h^2/3$, and integrates every affine function to zero by the pair symmetry. Let $z_Q$ be the image of the square center. Since the charts have bounded first derivatives, all supports lie within $D h$ of their $z_Q$, for some fixed $D$, including images of all line segments used below. The number of squares $R$ with $|z_Q-z_R|\le r$ for $r\ge h$ is $O((r/h)^2)$: their disjoint area pieces each have area mass $h^2/6$, and lie in a cap of chord radius $r+D h$ around $z_Q$, of area mass $O(r^2)$.

For pairs with $r=|z_Q-z_R|\le 4D h+h$, the norm kernel is $O(h)$, so TV bounds give $O(h^5)$ per pair and there are $O(1)$ such $R$ per $Q$. For the far pairs, apply Taylor to the smooth function
$$
K(a,b)=|\Phi_{\ell(Q)}(a)-\Phi_{\ell(R)}(b)|
$$
at the center of $Q$ in $a$ and the center of $R$ in $b$, keeping second-order remainders. Their affine and constant terms integrate to zero against $\eta_Q,\eta_R$. Equivalently subtract the affine Taylor operator in each variable successively; their mixed remainder is bounded by $C h^4$ times the supremum of the derivatives with two $a$-indices and two $b$-indices. On $Q\times R$ the two image points have distance $\ge r/2$. The chain rule, bounded chart derivatives, and $|D^j |\cdot||\le C_j|\cdot|^{1-j}$ for $1\le j\le4$ give a bound of $C r^{-3}$ for these mixed derivatives (all distances are at most 2). Multiplying by the two total variations gives $O(h^8 r^{-3})$ per far pair. Dyadic shells at radius $\asymp2^j h$ give at most $O(2^{2j})$ pairs per fixed $Q$; the bound is $O(h^5 2^{-j})$ per shell. Thus the sum over $R$ for each $Q$ is $O(h^5)$, and the number of $Q$'s is $6h^{-2}$. This proves $O(h^3)$.

## Every prefix, not just selected sizes

For any finite signed measure $\mu$ of zero mass on the sphere, write $C(u,t)=\{x:u\cdot x>t\}$ and
$$
\|\mu\|_*=\left(-\iint |x-y|\,d\mu(x)\,d\mu(y)\right)^{1/2}.
$$
Here this is a seminorm: $|v|/2=\int|u\cdot v|\,d\sigma(u)$, and for $a,b\in[-1,1]$ the integral of $(\mathbf1_{a>t}-\mathbf1_{b>t})^2$ over $t\in[-1,1]$ equals $|a-b|$. Integrating these two identities and using $\mu(S^2)=0$ gives
$$
\|\mu\|_*^2=4\int_{S^2}\int_{-1}^1 |\mu(C(u,t))|^2\,dt\,d\sigma(u),
$$
so the triangle inequality follows directly. This is the Stolarsky identity in signed-measure form. For empirical $\nu_N$ of a prefix, $\|\nu_N-\sigma\|_*^2=4/3-N^{-2}\sum_{i,j}|x_i-x_j|$, since $x\mapsto\int|x-y|\,d\sigma(y)=4/3$ by rotation and integrating polar coordinate $x\cdot y$ uniform on $[-1,1]$.

For a full aligned block of $m$ points, the previous bound shows $\|\nu-\sigma\|_*\le C h^{3/2}\le C' m^{-3/4}$. Thus its *unnormalized* signed counting error has seminorm at most $C' m^{1/4}$. For every prefix, the complete index groups form an interval $[0,J)$; decompose it in base 4 into aligned blocks, at most three of each scale, with increasing $j$ inside each block. There are at most 11 leftover entries from one partially included group, whose total unnormalized error has seminorm bounded independently of $N$ (each $\delta_x-\sigma$ has seminorm $\sqrt{4/3}$). By the triangle inequality and the geometric series of $4^{k/4}$,
$$
\|N(\nu_N-\sigma)\|_*\le C''(1+J^{1/4})=O(N^{1/4}).
$$
Squaring proves the theorem. The known matching lower order is the $S^2$ case of [Beck, Sums of distances between points on a sphere, Mathematika 31 (1984)](https://doi.org/10.1112/S0025579300010639).


## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References and scope

1. Stefan Steinerberger, *Some Open Problems*, June 10, 2024 revision, §15(2), p. 19, [archived copy](https://pdfcoffee.com/open-problems-pdf-free.html).
2. Stefan Steinerberger, *Some Open Problems*, §15(2), p. 18, [revision of March 31, 2026](https://faculty.washington.edu/steinerb/openproblems.pdf#page=18).
3. József Beck, *Sums of distances between points on a sphere: an application of the theory of irregularities of distribution to discrete geometry*, Mathematika 31 (1984), 33–41. [Journal article](https://doi.org/10.1112/S0025579300010639).
4. Carlos Beltrán, Jordi Marzo and Joaquim Ortega-Cerdà, *A set of points with optimal $L^2$ spherical cap discrepancy* (2026), [arXiv:2609.27708](https://arxiv.org/abs/2609.27708). Explicit sets at a fixed size.
5. Hao-Ning Wu and Xiaosheng Zhuang, *Nested QMC designs on spheres* (2026), [arXiv:2609.15767](https://arxiv.org/abs/2609.15767). Nested designs at selected sizes.

The order statement concerns a deterministic explicit sequence, not estimates of the leading coefficient or the greedy sequence.
