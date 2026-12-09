# Lean proof of the Borsuk bounds in dimensions 6–20

**Dimension 7.** The full theorem [`borsuk_seven_upper_forty_four`](seven-full/BorsukSevenThinRoot.lean) proves that every subset of Euclidean 7-space with diameter at most one splits into at most 44 sets with a common diameter bound strictly below one. It derives the size and position of the contact simplex when needed, and checks all enclosing-radius cases. The proof uses only Mathlib and the standard axioms. See the [standalone 242-module replay for all dimensions](seven-full/README.md).

**Dimensions 6 and 8–20.** The full replay derives the Jung–Lassak placement theorem below. In particular, any diameter-one subset of real Euclidean space has a finite partition into sets of uniformly smaller diameter, with these upper bounds on the number of parts:

| Dimension | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Parts | 79 | 145 | 275 | 533 | 1047 | 1937 | 3433 |

| Dimension | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---:|---:|---:|---:|---:|---:|
| Parts | 6085 | 11233 | 20737 | 39457 | 75077 | 145769 |

The proof builds the angular cells as closed sets of real coordinate vectors and verifies a nonnegative inner product for any two vectors in the same cell. This includes the six-dimensional angular block used in the bounds for dimensions 13 and 14. Lean then verifies the orthogonal product and the strict diameter bound in the lens, including the additional cap. The bound for dimensions at least 20 is strictly smaller than every admissible factorization in Tolmachev's formula. The separate six-dimensional proof uses 26 original labels and four additional labels. Lean verifies their coverage, the lower and cross-layer angular estimates, every scalar diameter case, and the final choice of tags. 

**Jung–Lassak placement for dimensions 6 and 8–20.** [`LassakInput`](BorsukNormalized.lean) states that every diameter-one set in dimension \(m+1\) admits a distance-preserving placement in the intersection of the ball of radius \(\sqrt{(m+1)/(2m+4)}\) centered at zero and the unit ball at height \(\sqrt{(m+1)/(2m+4)}\). This is the Jung–Lassak placement used in [Tolmachev (2026), Proposition 3.3](https://arxiv.org/html/2611.16775v1). Lean proves the partition of this lens, rather than assuming Tolmachev's partition or the new angular cover. The comparison uses the definition of an admissible factor list. The [full replay](seven-full/README.md) proves this placement internally for every dimension, then instantiates all bounds; the earlier branch scripts keep the placement as an explicit parameter.

**Dimension 7: enclosing radius at most 0.651.** For a diameter-one subset of real Euclidean 7-space contained in a ball of radius \(651/1000\), Lean constructs a partition into at most 44 sets with uniformly smaller diameter. It checks the compact-closure contact argument, the Householder placement into the lens, all 43 lower angular classes, and the final cap. This branch does not assume Jung–Lassak or an external angular cover.

**Dimension 7: middle radius with seven contacts.** Given a diameter-one subset of real Euclidean 7-space in a centered ball with radius between 0.651 and \(\sqrt{3/7}\), Lean constructs a strict cover by at most 44 sets if seven affinely independent points on the ball boundary belong to the set and their convex hull contains the center. Lean chooses the pole, constructs an orthonormal frame, checks the width of the projected contact lens, and verifies the recoloring. No external theorem or angular-cover premise is used for this branch. The contact assumptions are explicit geometric hypotheses, not an assertion that every set supplies them.

**Dimension 7: least enclosing radius at least 0.6576.** For every nonempty subset of Euclidean 7-space of diameter at most one whose least enclosing radius is at least \(411/625\), Lean constructs a partition into at most 44 sets with uniformly smaller diameter. The proof takes the compact closure, constructs a least enclosing ball, and proves that its center lies in the convex hull of its boundary contacts. Carathéodory's theorem and the radius constraint give eight affinely independent contacts in a supporting simplex. The projected lens estimates use exact rational checks in 145 feasible boxes, evaluated by the Lean kernel. No external input or assumed contact data is used. The eight-contact intermediate case is included in the complete replay above.

**Entry points.**
- [`borsuk_seven_high_minimum_enclosing_radius`](BorsukSevenHighRadius.lean): the complete high-radius branch in Euclidean space, including passage from a general set to its compact closure.
- [`borsuk_seven_middle_seven_contacts`](BorsukSevenMiddleEuclidean.lean): the middle-radius, seven-contact theorem in real Euclidean space.
- [`borsuk_seven_small_enclosing_ball`](BorsukSevenPlacement.lean): the complete 7D small-radius branch, with within-class squared distance at most \(99999/100000\).
- [`seven_angular_forty_three`](BorsukSevenAngularCover.lean): a 43-class unit angular cover in six-dimensional horizontal space; the same-class inner product is at least \(-17/200\). The integer certificate in `BorsukSevenXCoreData.lean` is checked using `decide +kernel`; `python generate-seven-xcore.py` regenerates that file on standard output.
- [`borsuk_six_thirty`](BorsukSixTheorem.lean): \(b(6)\le 30\), with same-tag squared distance at most \(9999/10000\) in the normalized model.
- [`borsuk_rows_eight_to_twenty`](BorsukRows.lean): all thirteen explicit bounds for arbitrary normalized sets, with a uniform strictly smaller squared diameter on each part.
- [`strict_against_old`](BorsukStrict.lean): strict improvement for every admissible old list with total horizontal dimension at least seven.
- [`block_six`](AcuteSixCover.lean) and [`block_ge_seven`](AcuteAssembly.lean): actual closed angular covers. These do not use the placement theorem.
- [`LensEightScalar.lean`](LensEightScalar.lean): independent scalar checks for the note's alternative eight-dimensional band construction. The main eight-dimensional bound does not require it.

Use Lean 4.33.1 and Mathlib revision [`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). With the project's Mathlib cache available, run `MATHLIB_ROOT=/path/to/mathlib bash verify-native.sh`. The script compiles each module into a fresh directory. The principal theorems print only `propext`, `Classical.choice`, and `Quot.sound` as axioms. `LassakInput` is a theorem parameter, not a Lean axiom.

For the middle branch run `MATHLIB_ROOT=/path/to/mathlib bash verify-seven-middle.sh`. The replay compiles 89 project modules, including the new contact, lens, and coordinate proofs. If the Mathlib cache is partial, build `Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional` in the pinned Mathlib checkout before running this script.

For the high-radius branch run `MATHLIB_ROOT=/path/to/mathlib bash verify-seven-high.sh`. It compiles 113 project modules into a fresh directory. With a partial Mathlib cache, build `Mathlib.Analysis.InnerProductSpace.Dual`, `Mathlib.Analysis.LocallyConvex.Separation` and the Mathlib dependencies of the earlier branches first.
