# Lonely Runner: an exact five-replacement bound for sixteen runners

**Author:** Alexey Kravatskiy.

**Status:** exact computer-assisted result for a specified finite family. **Date:** 2026-11-20.

In the ordinary Lonely Runner Conjecture, all runners start together. After subtracting the speed of the designated runner, it suffices to find a time $t$ such that $\|v t\|\ge 1/(k+1)$ for each of the $k$ nonzero relative speeds $v$. Here $\|x\|$ is the distance to the nearest integer. We consider $k=15$ (sixteen total runners) and a finite family close to the speed set $\{1,\ldots,15\}$.

## Result

**Theorem.** If $V\subseteq\{1,\ldots,256\}$, $|V|=15$ and $|V\cap\{1,\ldots,15\}|\ge10$, then there is a time $t$ such that $\|v t\|\ge1/16$ for every $v\in V$.

The family has
$$
\sum_{j=0}^5 \binom{15}{j}\binom{241}{j}
=19{,}701{,}241{,}952{,}480
$$
speed sets. This is the cardinality of the excluded family, not the number of sets individually tested.

## Proof and certificate

The verification package gives a fixed set $T$ of 379 rational times. For a speed $v$, call $t\in T$ bad when $\|v t\|<1/16$. For $t=a/q$ this is checked by the integer inequality
$$
16\min(r,q-r)<q,\qquad r=va\bmod q.
$$
The strict inequality is necessary: a distance exactly $1/16$ is already sufficient.

Fix the set $R$ of removed baseline speeds. There are 4,944 possibilities for $R$ with $|R|\le5$. The retained baseline speeds already make some times bad. Let $U$ be the remaining times. If a speed set in the family had no suitable time, its $|R|$ external speeds would cover $U$ by their bad-time sets. It suffices to rule out covers by *at most* $|R|$ external speeds.

To check this, select an uncovered time and branch over every external speed that makes it bad, removing the times covered by that speed. A branch succeeds if no times remain and fails if its budget is exhausted. This branching is exhaustive because every cover contains one of the listed speeds for the selected time. A selected speed cannot appear again in the branch: none of the remaining times belongs to its bad set. For equal remaining budgets, if a set of uncovered times has no cover, neither does a superset. A cache is used only with exact equality of the uncovered bit vector and remaining budget. Neither reduction changes the answer.

The certificate contains all 97,024 incidence bits and the recorded output for all 4,944 deletion masks. No cover survives. In each case there must be a time in $T$ at distance at least $1/16$ from every speed, which proves the result.

## Scope and context

This is a restricted result for the ordinary common-start problem. It places no bound on arbitrary sixteen-runner speed sets and does not apply to shifted starting positions. The public literature is stronger in number of complete cases: Allikvere's 2026 preprint treats fourteen and fifteen total runners [1], and a later public archive claims an unrestricted computational proof for sixteen [2]. We do not independently verify that full claim here. This note records an independently replayable finite result, not a priority or record claim.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.

## References

[1] J. Allikvere, [*Fourteen and fifteen lonely runners*](https://arxiv.org/abs/2609.02604v2), arXiv:2609.02604v2 (2026).

[2] J. Allikvere, [sixteen-runner proof archive](https://doi.org/10.5281/zenodo.23304361), Zenodo (2026). Independent implementations and status notes: [Munim Technologies, lonely-runner-16](https://github.com/munimtechnologies/lonely-runner-16).
