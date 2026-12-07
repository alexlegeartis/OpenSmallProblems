# Ewald to Nill in dimensions at most three

Source: [EwaldNillLee.lean](EwaldNillLee.lean). Mathematical proof: [Ewald-to-Nill reduction](../solution.md). Classical Ewald is Conjecture 2 of Ewald (1988), DOI 10.1007/BF02187895; generalized Nill is formulated as Conjecture 1.5 in Crespo–Pelayo–Santos (2026), DOI 10.1112/plms.70144. The smooth reflexive suspension is from Voskresenskii–Klyachko, Prop. 9 (1984/85).

What the kernel verified. Starting from an exact D-element quotient table in coordinates scaled by D, the code constructs nearest representatives and proves the one-column normalized determinant debit. Thus a determinant-minimal admissible frame implies strict Lee mass greater than D for each nonzero residue. For every coordinate, subtractions with zero in that coordinate have Lee mass at most D. Hence the coordinate projections are injective and (by a proved finite pigeonhole lemma) surjective. In rank three, take a coset with first numerator 1. If D exceeds 2, its double is nonzero, so no coordinate can be exactly D/2 (else its double has a zero coordinate). Therefore the other two Lee coordinates have twice their mass strictly below D, making the total at most D, contradiction. No averaging theorem is used. Zero padding immediately reduces ranks 1–2 to D=1. In rank 3 the D=2 nonzero pattern is all ones. The file constructs a signed residue representative with all coordinates ±1, proves it is in the scaled lattice using periodicity, and provides explicit nonnegative integer convex weights combining the admissible outside vector, three signed basis endpoints and origin. One column swap has scaled determinant 4 rather than 8, excluding this last case. This is connected in minimal_index_one and minimal_index_one_padded. Rank zero is vacuous and not a separate Lean theorem.

Also checked: every integer block sum in [-r,r] can be synthesized by a list of r entries in {-1,0,1}, and the resulting exact iff for simultaneous symmetric lattice projection across an arbitrary finite family of private suspension blocks, including r=0.

Explicit inputs/semantic bridge. QuotientTable D takes the actual finite quotient labeling by Fin D, identity, difference and doubling, and the coordinate congruence laws in denominator D. In the mathematical application these use the standard index/determinant formula and the adjugate giving denominators dividing D. MinimalFrame packages centered representatives' lattice membership, kernel detection, the crosspolytope inclusion, and the choice of a positive determinant-minimal admissible frame (not a basis hypothesis). IndexTwoGeometry packages lattice periodicity, an outside admissible representative from generation, signed axis membership and ordinary convex closure under the displayed type of combination. For ranks 1–2, use two/one dummy zero coordinates in the quotient and compare determinants with dummy axes supplying the equal positive scaling factor. No general real/lattice API theorem, smoothness or reflexivity of the suspension, or proof of classical Ewald claimed; the human proof supplies those connections. The standalone arithmetic conclusions are unconditional relative to the displayed typed geometric records, not arbitrary axioms replacing the Lee argument.

Verification: local Lean WebAssembly 4.33.0-pre reported Problems 0 (3791 ms). Thirteen print-axioms lines, only standard propext, Classical.choice and Quot.sound, no sorry or custom axioms. Native CLI not run. From the proof-package root, run `lean lean/EwaldNillLee.lean` with a compatible Lean version.

Exact source: 18976 bytes; SHA-256 6477fca1340f6444ab2ee0ce1a5645c07ab53b3c997f1d72761780e6f006404e; Git blob 118aa262f6a920b91d86c727807e2afe4af9a691.

## Rank-four arithmetic: quotient index four

[`EwaldNillIndexFour.lean`](EwaldNillIndexFour.lean) checks the normalized generator with numerator pattern \((1,1,1,2)\), scaled by four. For odd tail numerators \(x,y,z\) and an odd positive anchor numerator \(B\ge3\) (anchor coordinate \(B/2\)), `index_four_hull_cost` constructs integers \(j,k,\ell\) and a single coset number \(m\in\{1,3\}\) such that

\[
4+|x-B(m+4j)|+|y-B(m+4k)|+|z-B(m+4\ell)|\le4B.
\]

The Lean statement allows any \(B\ge3\); only odd \(B\) is needed geometrically. Dividing by \(4B\) gives the hull-cost inequality at time \(1/B\). The proof checks the exceptional case \(B=3\) using parity. The chosen coset is common to all three coordinates. The geometric normalization, convex-hull interpretation and other indices in rank four are not formalized in this file.

Replay from the proof-package root: `lean lean/EwaldNillIndexFour.lean`. Lean WebAssembly reported no problems. Both printed axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`.
