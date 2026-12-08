# The Nayar–Tkocz section conjecture from log–Brunn–Minkowski

**Author:** Alexey Kravatskiy (2026)

**Area:** Convex geometry

**Problem:** [Nayar–Tkocz (2018 preprint; 2020 publication), §1 after Theorem 1](https://arxiv.org/html/1810.02038v2#S1). Is the volume of an arbitrary central section of an ℓₚ ball jointly log-concave in the logarithms of the coordinate dilation factors for every p > 1?

**Result and status:** Yes, for every p > 1, every ambient dimension, and every linear subspace. The proof also covers 0 < p ≤ 1. For every finite p > 0, equality holds exactly when the relative diagonal dilation preserves the sectioning subspace. It is a complete consequence of [OpenAI's 2026 proof of symmetric logarithmic Brunn–Minkowski, Theorem 1.1](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-logarithmic-Brunn-Minkowski-conjecture-September-23-2026/paper.pdf), not an independent proof of that theorem. The [upstream theorem is formalized in Lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/docs/091.md); the full finite-p transfer and both equality characterizations now have a separate [Lean replay](lean/README.md).

- [Typeset proof (PDF)](note.pdf)
- [Proof in Markdown](proof.md)
- [LaTeX source](note.tex) and [source references (BibTeX)](references.bib)

Build with `latexmk -pdf note.tex`. The source references are also included in the LaTeX document, so BibTeX is not required to build it. There is no computational verification step.

To cite, use Alexey Kravatskiy (2026), *The Nayar–Tkocz Section Conjecture from Log–Brunn–Minkowski*, OpenSmallProblems, with a commit-pinned link to this package. Please also cite the original conjecture and OpenAI theorem when using the result.

[Lean verification](lean/README.md): intrinsic Euclidean section volumes, log-concavity for all finite $p>0$, and equality characterized in both ways, from the named external theorems.
