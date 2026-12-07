# Lean verification of the robust Caccetta–Häggkvist threshold reduction

[CaccettaHaggkvistRobust.lean](CaccettaHaggkvistRobust.lean) checks the full main theorem of the [note](../solution.md). The endpoint `OSP.CHRobust.caccetta_haggkvist_robust` proves the following for every integer $\ell\ge3$ and $s\ge1$:

- The supremum of minimum outdegree divided by order at directed girth greater than $\ell$ is unchanged in the outregular robust subclass.
- For each nonnegative density strictly below the threshold, a single positive robustness constant works at arbitrarily large orders, with density strictly above the chosen value. Robustness includes strong connectivity after deleting fewer than the stated fraction of vertices and a linear number of common predecessors for each nonempty set of at most $s$ vertices.
- A finite violation of the conjecture exists if and only if there is a robust outregular violation, and if and only if a single positive robustness constant allows strict violations at arbitrarily large orders.

The proof verifies a seed construction using one crossing, then uses balanced blowups to amplify connectivity and predecessor counts. A strict density boost by the lexicographic square handles equality at the counterexample threshold. The file also checks the baseline $1/\ell$ and relates its closed-walk definition of high girth to the usual simple-cycle definition.

## Published input

The only external mathematical input is `PublishedAuxiliary`, the finite high-girth common-predecessor theorem of [Anbalagan, Huang, Lovett, Norin, Vetta and Wu (2015), Theorem 11](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.78) ([Theorem 4.4 of the preprint](https://arxiv.org/abs/1504.03602)). It is an explicit hypothesis, not a Lean axiom. The endpoint's axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

From Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`, using Lean 4.33.1 and with dependencies available:

```sh
lake env lean -j1 -M 4500 /path/to/CaccettaHaggkvistRobust.lean
```
