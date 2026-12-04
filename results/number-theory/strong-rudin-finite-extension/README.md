# The strong Rudin conjecture through length 78

**Author:** Alexey Kravatsky.

**Problem.** Does the progression 1, 25, 49, … maximize the number of square terms among all nonconstant progressions of a given length N ≥ 6?

**Result.** Exact finite extension from the published range through 52 to all lengths through 78, with no restriction on the common difference. We also give a lower bound on how many reference square positions any inequivalent progression must miss. The latter is not a bound on its total number of squares.

- [PDF note](note.pdf)
- [Markdown proof](solution.md)
- [LaTeX source](note.tex) and [bibliography](references.bib)
- [Exact computation and replay instructions](verify/)

The finite computation takes as input the complete small-pattern classifications in the cited paper and its supplement. It does not rerun the original arithmetic geometry or establish the conjecture for every length. Rebuild the note with `latexmk -pdf note.tex`.
