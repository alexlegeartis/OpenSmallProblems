# Balanced Pairs in Chain Expansions of Posets

## Result and scope

For a finite poset $P$, write $P[m]$ for the poset obtained by replacing each point by an $m$-element chain. Every point of one chain precedes every point of another exactly when their blocks do so in $P$. Let
$$
\delta(Q)=\max_{x\ne y}\min\{\Pr(x<y),\Pr(y<x)\},
$$
where the probabilities are in a uniform random linear extension. Kislitsyn's conjecture [1] asks whether $\delta(Q)\ge 1/3$ for every nonchain $Q$.

**Theorem.** If $P$ is a nonchain on $d$ points and $m-2\ge 16384d^6$, then $\delta(P[m])\ge 1/3$. More generally, for fixed $P$, if the chain lengths satisfy $m_i(t)/t\to a_i>0$, then the balance of the resulting poset is at least $1/2-O(t^{-1/2})$. The general conjecture remains open.

## Endpoint distribution and its mode

As in Stanley's order polytope [2], choose coordinates uniformly from the unit cube conditioned on the poset order. Every valid extension determines a simplex of the same volume. Let $[l_i,u_i]$ be the interval between the lowest and highest coordinates in block $i$, and write $w_i=u_i-l_i$. The feasible endpoint polytope $K$ consists of $0\le l_i\le u_i\le1$ and $u_i\le l_j$ for $i<_{P}j$. The endpoint density is proportional to $\prod_i w_i^{b_i}$, where $b_i=m_i-2$. Given the endpoints, the internal points of distinct blocks are independent and are uniform order statistics in their intervals.

Feasible widths are exactly the chain polytope: $w_i\ge0$ and $\sum_{i\in C}w_i\le1$ for every chain $C$ of $P$. For sufficiency, set $l_i$ to the greatest total width of a chain of strict predecessors of $i$, with the empty chain allowed. Maximizing $\sum_i b_i\log w_i$ gives a unique positive width vector $w^*$. This is the chain-polytope form of the graph-entropy optimization used in sorting under partial information [3]. The feasible unit vector at $i$ gives, by the one-sided derivative,
$$
w_i^*\ge b_i/\textstyle\sum_j b_j.
$$
Every point belongs to a chain saturated at $w^*$; otherwise its width could be increased. A saturated chain tiles $[0,1]$ in any feasible placement of the optimal widths. Thus the placement $x^*\in K$ is unique. Fix one saturated chain. A block outside it overlaps one of its blocks in a length $\ell\ge\min_i b_i/(d\sum_i b_i)$. The overlapping blocks, say $p,q$, are incomparable. For equal lengths $\ell\ge d^{-2}$.

## Finite endpoint concentration

Write $F=-\sum_i b_i\log w_i$, $F_0=F-F(x^*)$, and $b=\min_i b_i$. Every endpoint differs from its optimal position by at most $\sqrt d\,\|w-w^*\|_2$: bracket it by the sums of widths on either side of its position in a saturated chain, including its own width on the appropriate side. Those two brackets agree at $w^*$. Also $F_0\ge (b/2)\|w-w^*\|_2^2$ by the diagonal Hessian bound and constrained first-order optimality. For $Z(s)=\int_K e^{-sF_0(x)}dx$, the midpoint map from $K$ towards $x^*$ gives $Z(1)\ge 2^{-2d}Z(1/2)$, by convexity and the volume factor. Markov's inequality, applied to $e^{F_0/2}$ under the endpoint distribution, now gives
$$
\Pr\!\left(\max_{\text{endpoints}}|x-x^*|>\eta\right)
\le 2^{2d}\exp\!\left(-\frac{b\eta^2}{4d}\right).
\tag{1}
$$

## Finding a balanced pair

In the overlap with midpoint $z$, use the locations $z-\ell/4,z+\ell/4$ for two ranks in $p$ and $z$ for one rank in $q$. Convert locations to fractions of the mode intervals and round each $b_i$ times that fraction to the nearest internal rank. Those fractions are in $[\ell/4,1-\ell/4]$, since widths are at most one. For equal lengths put $n=m-2$ and $\eta=\ell/32$. On the endpoint event in (1), the location of each intended quantile moves by at most $\eta$. Conditional on the endpoints, Hoeffding's binomial tail bound [4] shows that each selected point differs from its intended conditional location by at most $\ell/16$, except with probability $2e^{-2n(\ell/32)^2}$. Indeed, in interval fractions the displacement $\ell/16$ is at least $\ell/16$, so rounding costs at most $1/n\le\ell/32$. If a tested threshold is outside the interval, its corresponding tail is zero.

The two ranks of $p$ therefore bracket the chosen $q$-rank except with probability at most
$$
2^{2d}e^{-n\ell^2/(4096d)}+6e^{-n\ell^2/512}.
$$
For $n\ge16384d^6$ and $\ell\ge d^{-2}$ this is below $1/6$, since the respective terms are bounded by $e^{-(4-2\log 2)d}$ and $6e^{-32d^2}$.

Now keep the $q$-rank fixed and move through the intermediate $p$-ranks. The difference between consecutive comparison probabilities is the probability that the number of internal $p$-points below the selected $q$-point equals the smaller rank $j$. Conditional on all endpoints and that $q$-point, this is the binomial atom at $j$, with $n$ trials and the corresponding interval fraction as its parameter (or the increment is zero outside the $p$-interval). The maximum atom at $j$ is attained at parameter $j/n$. Stirling's bounds give at most $1/\sqrt{n(j/n)(1-j/n)}$. The selected rank range has $j/n\in[\ell/8,1-\ell/8]$, so each increment is at most $4/\sqrt{n\ell}<1/3$. Because the endpoints of the comparison sequence have probabilities below $1/6$ and above $5/6$, a rank has probability in $[1/3,2/3]$.

For fixed positive asymptotic proportions, the same overlap bound is uniformly positive, (1) and the three binomial tails tend exponentially to zero, and each interior increment is $O(t^{-1/2})$. Crossing $1/2$ proves the second assertion.

## AI Usage

OpenAI Dot developed the argument, checked it, and drafted this note within OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. S. S. Kislitsyn, [A finite partially ordered set and its corresponding set of permutations](https://doi.org/10.1007/BF01111312), *Mathematical Notes* 4 (1968), 798–801.
2. R. P. Stanley, [Two poset polytopes](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf), *Discrete & Computational Geometry* 1 (1986), 9–23.
3. J. Cardinal, S. Fiorini, G. Joret, R. Jungers and J. I. Munro, [Sorting under partial information (without the ellipsoid algorithm)](https://arxiv.org/abs/0911.0086), *Combinatorica* 33 (2013), 655–697.
4. W. Hoeffding, [Probability inequalities for sums of bounded random variables](https://doi.org/10.1080/01621459.1963.10500830), *Journal of the American Statistical Association* 58 (1963), 13–30.

