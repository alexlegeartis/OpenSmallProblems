# The non-induced oriented Erdős–Hajnal dichotomy

**Area:** Graph theory and Ramsey theory  
**Problem:** [Harutyunyan–McDiarmid conjecture, non-induced formulation (documented 2025, Conjecture 3)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p27/pdf#page=4)  
**Result:** All oriented graphs that avoid an ordinary copy of \(H\) have polynomial-size acyclic sets and a sublinear-power dichromatic bound **if and only if \(H\) is acyclic**. A cyclic \(H\) is excluded by counterexamples of any prescribed sufficiently large directed girth.  
**Status:** Complete classification for ordinary, not necessarily induced, subdigraph exclusion. A direct consequence of [Hajebi's amplification theorem (3 December 2026)](https://arxiv.org/abs/2612.06264v1); his cyclic-triangle disproof and classification of the induced version are prior. This does not settle classical two-color Erdős–Hajnal.

Alexey Kravatskiy · 6 December 2026

[PDF](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex) · [Bibliography](refs.bib)

## Lean replay

[Lean source for Proposition 2](lean/HajebiCore.lean). The finite projection gives an oriented graph of directed girth exactly \(r\), with no induced acyclic set of size \(m\), from the explicit finite lexicographic amplification hypothesis. It includes a concrete directed 4-cycle example.

The file was checked with Lean 4.33.0-pre on 6 December 2026. Run `lean lean/HajebiCore.lean` from this directory. The five included `#print axioms` checks report only `propext`, `Classical.choice`, and `Quot.sound`. Hajebi's existence theorem is an explicit input, not a Lean axiom. This file checks the finite projection.

[Lean source for the cyclic direction](lean/HajebiCyclic.lean). This standalone file includes the unchanged finite core and was checked together with it. Run `lean lean/HajebiCyclic.lean`. Given Hajebi's eventual amplification hypothesis and a fixed forbidden digraph containing a directed cycle, `cyclic_counterexamples` constructs arbitrarily large avoiding graphs with the required integer-power bounds. The theorem `cyclic_no_polynomial` rules out any fixed natural-coefficient monomial bound on their dichromatic number in terms of independence number. 
[Lean source for finite cyclic families](lean/HajebiFamily.lean). This standalone file extends the same arguments to any finite family of forbidden digraphs each containing a directed cycle. Run `lean lean/HajebiFamily.lean`. The statements `nonacyclic_family_counterexamples` and `nonacyclic_family_no_polynomial` use the negation of the same acyclicity predicate as the positive bound. Lean obtains the directed closed walk itself; no cycle witness is an additional input. The included axiom checks report only `propext`, `Classical.choice`, and `Quot.sound`. The `cofinal_nonacyclic_family_*` variants need the amplification property for arbitrarily large orders, not every sufficiently large order; Lean also checks that the original input implies this weaker one. An amplification existence statement is still external. The conversion to arbitrary real exponents stays in the prose proof.

[Lean source for the positive polynomial bound](lean/HajebiAcyclic.lean). The theorem `acyclic_forbidden_polynomial` checks the polynomial bound for a single acyclic forbidden digraph. The file derives a topological enumeration from acyclicity and proves the tournament and Ramsey bounds, so this positive result uses no external theorem as an input. The same file checks the large acyclic-set half of Theorem 1’s stronger positive claim (`acyclic_forbidden_large_set`), in integer-power form. The theorem `acyclic_forbidden_greedy` checks the next step: for any positive integer threshold \(t\), a valid acyclic coloring exists with \(q t\le n+t^{e+1}\), where \(e=2^{k-1}(2^{k-1}+2)\) and \(k=|V(H)|\). The theorem `acyclic_forbidden_sublinear_coloring` selects the threshold in Lean and checks the resulting sublinear bound \(q^{e+1}\le 4^{e+1}n^e\) for all \(n\), including zero. The theorem `acyclic_forbidden_common_unit_power` also proves both positive bounds of Theorem 1(2) simultaneously in integer-power form: \(n\le a^p\) for an acyclic set of size \(a\) and \(q^p\le n^{p-1}\) for an acyclic coloring on \(q\) colors, with the same explicit integer \(p=8(e+1)\). This includes \(n=0,1\); no external theorem is an input. Run `lean lean/HajebiAcyclic.lean`.

[Lexicographic powers](lean/HajebiLexPower.lean). A separate module checks the local embedding step from [Hajebi, Lemma 3.5](https://arxiv.org/html/2612.06264v1#S3): concatenating finite-coordinate labels preserves local embeddings under lexicographic products and powers. It also checks extension to isolated vertices. The connection to this note’s existing `LocalLex` definition, and the existence theorems used in Hajebi’s construction, remain separate from this module. Run `lean lean/HajebiLexPower.lean`.

## AI Usage

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results.
