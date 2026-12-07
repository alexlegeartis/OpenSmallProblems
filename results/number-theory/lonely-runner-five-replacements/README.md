# Lonely Runner: an exact five-replacement bound for sixteen runners

**Author:** Alexey Kravatskiy.

**Problem.** In the ordinary Lonely Runner Conjecture, can a designated runner among sixteen become at least 1/16 of a lap from every other runner?

**Result and scope.** Verified for fifteen distinct positive relative speeds bounded by 256, with at least ten of the speeds 1 through 15 retained. This is a 19,701,241,952,480-set family, not the unrestricted sixteen-runner case. The note links to stronger published claims and does not assert priority.

- [PDF note](note.pdf)
- [Markdown proof](solution.md)
- [LaTeX source](note.tex) and [references](references.bib)
- [Exact verification package](verify/)

Rebuild the PDF with `latexmk -pdf note.tex`. To verify the incidence and replay the search, follow [the verification instructions](verify/README.md). No Lean formalization is claimed.

[Lean verification](lean/README.md): finite cover search and the implication from the explicit rational-time certificate to the simultaneous integer tests.
