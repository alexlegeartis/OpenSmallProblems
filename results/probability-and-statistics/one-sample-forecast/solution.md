# One prediction does not determine the value of another sample

**Author:** Alexey Kravatskiy.

**Status:** unconditional counterexample in a finite statistical model. **Date:** 2026-12-04.

Under log loss, identical Bayesian forecasts after one observation can lead to different gains from taking a second one. The counterexample below has a binary observation, a binary target, and four latent states. It also identifies the information discarded by the first forecast.

## Motivation: the value of a second measurement

Suppose you have a calibrated forecast and must decide whether a second observation is worth paying for. The classical Bayesian framework is to value an observation by its expected reduction in posterior uncertainty (DeGroot, 1962). The logarithmic score is strictly proper (Gneiting and Raftery, 2007), so its expected Bayes improvement equals
$
H(Y\mid X_1)-H(Y\mid X_1,X_2)=I(Y;X_2\mid X_1)
=\mathbb E D_{\mathrm{KL}}\!\bigl(\Pr(Y\in\cdot\mid X_1,X_2)\,\Vert\,\Pr(Y\in\cdot\mid X_1)\bigr).
$
The question is whether even the entire law of the first observation and target determines this gain. In the comparison-of-experiments framework (Blackwell, 1953), the two one-draw experiments for the target below are the same, while the joint two-draw experiments differ because draws share more latent information than the target itself. This note gives a small explicit obstruction, not a solution to a previously named open conjecture.

## Two indistinguishable first forecasts

Draw $\theta$ uniformly from $\{1,2,3,4\}$ and let $Y=\mathbf 1_{\{\theta\in\{1,2\}\}}$. Given $\theta$, draw observations $X_1,X_2,\ldots$ independently from a Bernoulli distribution. Compare two experiments:

- In experiment A the success probabilities in states 1 through 4 are $0,1,1/2,1/2$.
- In experiment B the success probability is $1/2$ in every state.

In A, conditional on either value of $Y$, the first observation is a fair bit. The same holds in B. Thus the joint law of $(X_1,Y)$ is identical in both experiments, and the Bayes probability forecast $\Pr(Y=1\mid X_1)$ is identically $1/2$.

In A, conditional on $Y=1$ the two observations agree with probability 1, whereas conditional on $Y=0$ they agree with probability $1/2$. Therefore
$$
\Pr(X_1=X_2)=\tfrac34,\qquad
\Pr(Y=1\mid X_1,X_2)=
\begin{cases}
2/3,&X_1=X_2,\\
0,&X_1\ne X_2.
\end{cases}
$$
The equality or inequality is sufficient here: the pairs 00 and 11 have the same likelihood ratio, and both unequal pairs rule out $Y=1$. In B the forecast is still $1/2$ after any pair.

Let $h(p)=-p\log p-(1-p)\log(1-p)$, with the logarithm natural and the endpoints defined by continuity. The mean Bayes log loss is the expected entropy of the forecast. The second observation thus improves it in A by
$$
\log 2-\tfrac34 h(2/3)=\tfrac34\log(4/3)\approx 0.216
\quad\text{nats},
$$
and in B by zero. A rule depending only on the law of the first data and target forecast cannot distinguish these gains.

## What information suffices in a finite model

Keep the full posterior $r$ on the source states, not only its probability assigned to $Y=1$. If $r,s$ come from two blocks that are conditionally independent given the same state under a positive prior $\pi$, the combined posterior is proportional to $r_\theta s_\theta/\pi_\theta$.

There is also an exact way to combine the **laws** of the two posteriors. If one independently samples $r,s$ from their marginal laws, the resulting pair must be reweighted by $w(r,s)=\sum_\theta r_\theta s_\theta/\pi_\theta$ before applying the normalized posterior formula. To see this, the conditional law of $r$ under state $\theta$ has density $r_\theta/\pi_\theta$ relative to its marginal law, by Bayes' rule. Multiplying the densities for the two conditionally independent blocks and averaging over $\theta$ gives precisely $w$. Pairs with $w=0$ contribute no mass.

The identity is a finite-model result about Bayes forecasts. It does not give a scaling law for a particular learning system without a model connecting its data and predictions to the latent states.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

- [David Blackwell (1953), *Equivalent Comparisons of Experiments*](https://doi.org/10.1214/aoms/1177729032)
- [Morris H. DeGroot (1962), *Uncertainty, Information, and Sequential Experiments*](https://doi.org/10.1214/aoms/1177704567)
- [Tilmann Gneiting and Adrian E. Raftery (2007), *Strictly Proper Scoring Rules, Prediction, and Estimation*](https://doi.org/10.1198/016214506000001437)
