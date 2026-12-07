# Smooth fourfold with nonintegral first adjoint (m = 5)

Source note: [The sharp denominator of the first adjoint in dimension four](../solution.md), §5, answering Di Rocco, Haase, Nill and Paffenholz (2013), Remark 4.6.

[SmoothFourfoldAdjoint.lean](SmoothFourfoldAdjoint.lean) verifies the sharp example at $m=5$. The Lean model uses four rational coordinates and midpoint extremality. It proves that the eight listed points are distinct and are all and only midpoint extreme points of the entire original rational region; all coordinates have denominator one. Six nonzero primitive integral rows are linked to their rational linear forms. For each displayed facet, an exact point satisfies that row at equality and every other row strictly. Each vertex has exactly four active rows whose explicit determinant has absolute value one. A rational open box is contained in the original region, whose coordinates are bounded, and the integer point (2,1,1,3) has all six strict slacks. The shifted model is exactly the system that moves all six primitive right sides by one, has a point with all strict inequalities, and its unique lowest point (2,1,1,5/2) is midpoint extreme and not integral.

The shift and determinant certificates do not use external mathematical hypotheses, placeholder axioms, or sorry. This is the explicit coordinate counterexample, not a formalization of the Mathlib bridge from rational inequalities and midpoint extremality to real convex-polytope/toric geometry, the whole family, IDP, or general half-integrality. Strict facet witnesses and explicit linear inequalities give the standard geometric interpretation described in the human proof.

Actual local Lean WebAssembly 4.33.0-pre: Problems 0 (12635 ms); 15 print-axioms lines. Only standard propext, Classical.choice and Quot.sound appeared; primitive facets uses no axioms; cardinality/distinctness omits Classical.choice. Native CLI not replayed; expected standalone command with compatible Lean: lean lean/SmoothFourfoldAdjoint.lean.

Exact source: 19945 bytes. SHA-256 60fbe8bf8dd8e19f7f3b487d624ca146fe896f7675e9929a092226d1b54c2366. Git blob a0e01ec9ec6acfcae153fdda0f602dc503d24040.
