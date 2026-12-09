# Lean proof of the Borsuk bounds in dimensions 6 and 8–20

**What Lean verifies.** Given the Jung–Lassak placement theorem below, any diameter-one subset of real Euclidean space has a finite partition into sets of uniformly smaller diameter, with these upper bounds on the number of parts:

| Dimension | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Parts | 79 | 145 | 275 | 533 | 1047 | 1937 | 3433 |

| Dimension | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---:|---:|---:|---:|---:|---:|
| Parts | 6085 | 11233 | 20737 | 39457 | 75077 | 145769 |

The proof builds the angular cells as closed sets of real coordinate vectors and verifies a nonnegative inner product for any two vectors in the same cell. This includes the six-dimensional angular block used in the bounds for dimensions 13 and 14. Lean then verifies the orthogonal product and the strict diameter bound in the lens, including the additional cap. The bound for dimensions at least 20 is strictly smaller than every admissible factorization in Tolmachev's formula. The separate six-dimensional proof uses 26 original labels and four additional labels. Lean verifies their coverage, the lower and cross-layer angular estimates, every scalar diameter case, and the final choice of tags. The separate seven-dimensional construction is not included in this replay.

**Only external geometric input.** [`LassakInput`](BorsukNormalized.lean) states that every diameter-one set in dimension \(m+1\) admits a distance-preserving placement in the intersection of the ball of radius \(\sqrt{(m+1)/(2m+4)}\) centered at zero and the unit ball at height \(\sqrt{(m+1)/(2m+4)}\). This is the Jung–Lassak placement used in [Tolmachev (2026), Proposition 3.3](https://arxiv.org/html/2611.16775v1). Lean proves the partition of this lens, rather than assuming Tolmachev's partition or the new angular cover. The comparison treats his list of admissible factors as given.

**Entry points.**
- [`borsuk_six_thirty`](BorsukSixTheorem.lean): \(b(6)\le 30\), with same-tag squared distance at most \(9999/10000\) in the normalized model.
- [`borsuk_rows_eight_to_twenty`](BorsukRows.lean): all thirteen explicit bounds for arbitrary normalized sets, with a uniform strictly smaller squared diameter on each part.
- [`strict_against_old`](BorsukStrict.lean): strict improvement for every admissible old list with total horizontal dimension at least seven.
- [`block_six`](AcuteSixCover.lean) and [`block_ge_seven`](AcuteAssembly.lean): actual closed angular covers. These do not use the placement theorem.
- [`LensEightScalar.lean`](LensEightScalar.lean): independent scalar checks for the note's alternative eight-dimensional band construction. The main eight-dimensional bound does not require it.

Use Lean 4.33.1 and Mathlib revision [`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). With the project's Mathlib cache available, run `MATHLIB_ROOT=/path/to/mathlib bash verify-native.sh`. The script compiles each module into a fresh directory. The principal theorems print only `propext`, `Classical.choice`, and `Quot.sound` as axioms. `LassakInput` is a theorem parameter, not a Lean axiom.
