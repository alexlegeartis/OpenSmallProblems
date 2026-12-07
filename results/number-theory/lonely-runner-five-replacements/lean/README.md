# Lean verification: finite Lonely Runner certificate semantics

[LonelyRunnerCover.lean](LonelyRunnerCover.lean) verifies the finite reduction in [Lonely Runner: an exact five-replacement bound for sixteen runners](../solution.md). The ordinary common-start problem is intended.

`search_correct` proves soundness and completeness of the executable selected-time branching rule for deciding whether at most a budgeted number of speeds cover all remaining bad-time slots. It works for arbitrary incidence data; repeated selections do not produce a false cover. `five_replacements_from_certificate` specializes to baseline speeds 1–15, external speeds 16–256, and at most five removals, and yields a positive-denominator rational time satisfying the exact integer 1/16 test simultaneously for all kept and replacement speeds. The strict comparison for a bad time and the boundary case at distance exactly 1/16 are checked. The result is phrased as a removed and external replacement list, not arbitrary 16-runner speeds.

The 379-time table and all 4,944 negative replay outcomes are explicit certificate inputs and are not replayed by Lean in this file. Its functional search omits the package's caching. It does not formalize the real nearest-integer-distance interpretation or shifted-start setting.

Replay: `lean LonelyRunnerCover.lean` with a compatible toolchain. Checked under local Lean WASM 4.33.0-pre, Problems 0; all three printed declarations depend only on standard Lean axioms (no sorry/custom axiom). SHA-256: `bbfb3349072ed93642b13460f1889ca30386377d00fb7813b43beb23aefd9419`.