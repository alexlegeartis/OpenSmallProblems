# Erdős #912: Lean formalization

The endpoint is `OSP.Erdos912.erdos912_factorial_exponents` in [Erdos912Main.lean](Erdos912Main.lean). It counts the **distinct positive exponents** in Mathlib's prime factorization of the actual integer `n.factorial` and proves that the count divided by `sqrt (n / log n)` tends to `sqrt (2 * pi)` as `n` runs through the natural numbers.

## Explicit open antecedent

- `CompactHL`: [Montgomery–Soundararajan, Eq. (20) in Theorem 3 (2004)](https://arxiv.org/pdf/math/0409258#page=5), restricted to positive distinct shifts at most `(log N)^A`, uniformly over all partial endpoints up to `N`. The equation is a hypothesis in their paper. The Lean statement does not take twisted prime counts, moment limits, or any assertion about factorial bins as input.

## Explicit classical inputs

- `GallagherMean`: the unordered positive-shift singular-series mean, [Gallagher (1976)](https://doi.org/10.1112/S0025579300016442), equivalently [Montgomery–Soundararajan, Eq. (7)](https://arxiv.org/pdf/math/0409258#page=3) after dividing the ordered sum by the factorial.
- `MertensUpper`: the one-sided estimate by a fixed constant times `log B` for the product over primes below `B`, [Mertens (1874)](https://doi.org/10.1515/crll.1874.78.46).
- `WeylVdCInput`: classical finite-shift differencing for a zero-extended complex sequence; dropping the triangular weights in [Montgomery–Vaughan, §16, Lemma 16.8](https://assets.cambridge.org/97810094/45054/excerpt/9781009445054_excerpt.pdf#page=10) gives the stated relaxation. The same zero-extension proof applies when the shift cutoff exceeds the support length.
- `FirstDerivativeSum`: the monotone first-derivative estimate in the range from a positive lower bound to one half, [Montgomery–Vaughan, §16, Theorem 16.5](https://assets.cambridge.org/97810094/45054/excerpt/9781009445054_excerpt.pdf#page=6).
- `WeightedErdosTuran`: the half-open interval discrepancy estimate [Erdős–Turán (1948)](https://users.renyi.hu/~p_erdos/1948-02.pdf). The stated real-weight version follows by repetition for rational weights and approximation for nonnegative real weights.
- `PrimeNumberTheorem912`: the standard inclusive prime-counting asymptotic, [Erdős (1949)](https://doi.org/10.1073/pnas.35.7.374).

The replay proves the boundary-phase estimates from the open antecedent, removes prime powers, establishes the moments and occupancy of prime bins, handles both tails and transfers to factorial exponents. It evaluates the limiting integral using Mathlib.

## Replay

Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib project with the imports built:

```sh
lake env bash -euc '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  for m in Base Moments Gaussian Poisson Main; do
    lean -j1 -M6100 -o "Erdos912$m.olean" "Erdos912$m.lean"
  done
' _ /absolute/path/to/this/lean/directory
```

The endpoint prints exactly `[propext, Classical.choice, Quot.sound]`. The seven inputs are ordinary typed theorem parameters rather than additional Lean axioms.
