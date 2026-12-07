# Lean verification

## Finite weighted-container upper bound

[WeightedSidonContainers.lean](WeightedSidonContainers.lean) checks the finite counting argument behind (1) in [Weighted Sidon sets: exact pressure, phase transitions, and typical spatial profile](../solution.md), §1.

The main declaration, `OSP.WeightedSidon.weighted_mass_of_injective_encoding`, assumes a weight-dominating injection from the distinct source sets into admitted tagged container/deletion slots and explicit bounds on record costs. It proves that the weighted sum is at most the number of records times W^K M, where W bounds deleted-site weights, K bounds sites recorded as deleted, and M bounds each product of one-element choice factors. For unrestricted profiles each part contributes exactly 1 + the sum of its site weights. The proof uses no independence assumption about the actual sets. The formally checked inequality is for nonnegative integer site weights; a separate parameter in the profile-product identity permits an integer weight for the empty choice.

The encoding's existence and asymptotic budgets come from [Yang (2026), §4](https://arxiv.org/html/2611.39808v1#S4) and remain inputs. This does not formalize Yang's theorem, the full real-activity pressure/transition statements, or the spatial concentration theorem.

Checked with local Lean 4.33.0-pre WASM: Problems 0. All four printed declarations use only [propext, Quot.sound]. Replay with a compatible toolchain: `lean WeightedSidonContainers.lean`. Exact source SHA-256: `7f4a9d075981d33419651e4f63619a20a2d498a1b023534e458d82672332362d`.

## Exact finite modular lower construction

[WeightedSidonLifts.lean](WeightedSidonLifts.lean) is a companion to [section 2 of the weighted Sidon note](../solution.md); independent of the previously checked section 1 container upper bound. The finite seed interface is specifically the CRT and primitive-root data from [Ruzsa's modular construction (Acta Arith., 1993, §4)](https://doi.org/10.4064/aa-65-3-259-282): p>1, prime divisibility, residues in [0,p(p−1)), CRT congruences mod p and p−1, injectivity of the powers, and the power product-period law. From those inputs the file proves the modular Sidon property by sum/product reconstruction (including repetition), then proves all width-a lifts are Sidon inside [1,a p(p−1)] and that distinct option records give different physical sets. It builds the complete independent option list on b=|Fin b| slots, proves no duplicate records, and has a finite theorem giving the support property and exact sum (1+a·activity)^b for natural-number activity. Each chosen option selects exactly one site and no sites coincide across the slots. Taking b=p−1 is the intended seed instance.

The primitive-root and CRT existence, prime-number theorem, passage to arbitrary positive real activities, fixed-size Stirling asymptotics, and limiting pressure are not formalized. Replay `lean WeightedSidonLifts.lean`. Local Lean 4.33.0-pre WASM finished with Problems 0. Eight printed theorem statements use only propext and Quot.sound, plus Classical.choice where needed. No custom axioms/sorry.

Exact source SHA-256: `e3c7c45fb23159ea8eacf57e4a201fcfdf5b8578eafb2020b19acd50635eb4db`.
