# Lean verification: Tuza’s inequality and the Fano minor

## Result and scope

[TuzaClassical.lean](TuzaClassical.lean) checks the following results from the [note](../solution.md).

| Lean theorem (in `OSP.Tuza`) | What it proves |
| --- | --- |
| `classical_tuza_adjacency`, `all_tuza_constants_equal` | For every real constant, the sets of universal packing–covering bounds agree for finite simple graphs, simple regular matroids and simple binary matroids with no Fano minor. The proof verifies the incidence-to-triangle correspondence and the sharp lower example \(K_4\). |
| `classical_tuza_pointwise` | A matroid in the last class with ratio strictly above 2 has an actual graphic restriction of at least that ratio, with positive packing number. |
| `fano_restriction_internal4_iff` | For the wider class that forbids a Fano restriction only, every universal bound at least 2 is equivalent to the same bound on internally 4-connected members. This theorem uses no external inputs. |

The equivalence identifies the optimal constants; graph Tuza’s conjecture is the separate claim that this constant is 2.

## External theorems

The first two results take the following published results as explicit theorem parameters:

- `graphicRegular`: signed incidence matrices represent graphic matroids over every field.
- `regularFanoMinorFree`: a regular matroid has no Fano minor. See [Tutte, *Lectures on Matroids* (1965), §§5.6 and 7.5](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p1_A1b.pdf) for these two implications.
- `seymour1981`: an internally 4-connected binary matroid with no Fano minor is regular or isomorphic to \(F_7^*\), by [Seymour (1981), (6.5)](https://doi.org/10.1016/S0195-6698(81)80033-9).
- `seymour1980`: an internally 4-connected regular matroid is graphic, cographic or isomorphic to \(R_{10}\), by [Seymour (1980), (14.3), with (2.1), (2.6), and (2.9)](https://web.math.princeton.edu/~pds/papers/regular/paper.pdf).
- `nv`: the bound 2 on the cographic class, from [Nomoto and van der Pol (2024), Theorem 1.4](https://doi.org/10.1137/22M1511229).

The verified proof establishes the gluing lemma, passage to proper actual restrictions, the rank criterion for internal 4-connectivity, and triangle-freeness of the two exceptional matroids. The kernel reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

From Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1:

```sh
lake env lean -j1 -M 3000 --stdin < /path/to/TuzaClassical.lean
```
