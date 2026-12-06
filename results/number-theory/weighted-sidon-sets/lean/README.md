# Lean verification: the finite weighted-container bound

[WeightedSidonContainers.lean](WeightedSidonContainers.lean) checks the finite counting argument behind (1) in [Weighted Sidon sets: exact pressure, phase transitions, and typical spatial profile](../solution.md), §1.

The main declaration, `OSP.WeightedSidon.weighted_mass_of_injective_encoding`, assumes a weight-dominating injection from the distinct source sets into admitted tagged container/deletion slots and explicit bounds on record costs. It proves that the weighted sum is at most the number of records times W^K M, where W bounds deleted-site weights, K bounds sites recorded as deleted, and M bounds each product of one-element choice factors. For unrestricted profiles each part contributes exactly 1 + the sum of its site weights. The proof uses no independence assumption about the actual sets. The formally checked inequality is for nonnegative integer site weights; a separate parameter in the profile-product identity permits an integer weight for the empty choice.

The encoding's existence and asymptotic budgets come from [Yang (2026), §4](https://arxiv.org/html/2611.39808v1#S4) and remain inputs. This does not formalize Yang's theorem, the full real-activity pressure/transition statements, or the spatial concentration theorem.

Checked with local Lean 4.33.0-pre WASM: Problems 0. All four printed declarations use only [propext, Quot.sound]. Replay with a compatible toolchain: `lean WeightedSidonContainers.lean`. Exact source SHA-256: `7f4a9d075981d33419651e4f63619a20a2d498a1b023534e458d82672332362d`.
