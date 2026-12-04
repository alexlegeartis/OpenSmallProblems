# Strong Rudin: reported verification through length 223

**Author:** Alexey Kravatsky.

**Problem.** Does the progression 1, 25, 49, … maximize the number of square terms among all nonconstant progressions of a given length N ≥ 6?

**Publicly replayable result (through length 146).** Exact finite extension from the published range through 52 to all lengths through 146, with no restriction on the common difference. We also give a lower bound on how many reference square positions any inequivalent progression must miss. The latter is not a bound on its total number of squares.

**Reported verification through 223; replay being reconstructed.** On November 27 an exact check was reported through length 211, with $Q(211)=24$; a November 28 research record gives a later checkpoint through 223. The corresponding full replay packages have not been recovered. The PDF and code below certify the public range through 146, not either larger endpoint. See the [archival record and required endpoint checks](ARCHIVE.md).

- [PDF note](note.pdf)
- [Markdown proof](solution.md)
- [LaTeX source](note.tex) and [bibliography](references.bib)
- [Exact computation and replay instructions](verify/)

New independent replays certify $Q(92)=15$, $Q(100)=16$, $Q(117)=17$, $Q(126)=18$ and $Q(145)=19$, giving strong Rudin through 146. The finite computation takes as input the complete small-pattern classifications in the cited paper and its supplement. It does not rerun the original arithmetic geometry or establish the conjecture for every length. Rebuild the note with `latexmk -pdf note.tex`.
