# Lean formalization: convex ten- and eleven-gons

[The Euclidean theorem](DecagonMain.lean) proves that every strictly
convex cyclic list of ten points in the real plane has a vertex with
five distinct distances. Strict convexity is expressed by injectivity
and positive orientation of every triple in cyclic order.
[The regular decagon](DecagonRegular.lean) is strictly convex and has
exactly five squared distances at every vertex. Thus the bound is sharp.
[The eleven-gon theorem](Hendecagon.lean) restricts to the first ten vertices and verifies that the regular eleven-gon is strictly convex with exactly five Euclidean distances at every vertex. This proves the ten- and eleven-vertex cases of Erdős #982, not the general conjecture.

The proof uses only Mathlib. The two finite order certificates are
compressed Lean source. The replay decompresses them and checks ordinary
propositional proof terms. CaDiCaL was used to generate the certificates,
but is not run or trusted during replay. The geometric modules prove
the minimum-circle normalization and feed actual Euclidean lengths into
the certificates.

Use Lean 4.33.1 and Mathlib at
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).
Run `lake exe cache get` in the Mathlib checkout, then
`bash verify.sh /absolute/path/to/mathlib` from this directory.
The script rebuilds all modules in a temporary directory and prints the
axioms of the endpoints: `propext`, `Classical.choice`, and `Quot.sound`.

To regenerate the two compressed source certificates with CaDiCaL, select
`CAP_CASE=0 CORE=order-core-0.txt` or `CAP_CASE=1 CORE=order-core-1.txt`
and run `python3 generate-order-proof.py /path/to/cadical lean`.
The checked source, not the generator or the solver, is the proof.
