# Alexander's endpoint perimeter inequality for square source configurations

**Area:** Discrete and convex geometry.  
**Problem:** [Alexander’s perimeter conjecture (1985)](https://doi.org/10.1090/S0002-9947-1985-0776397-6), as formulated by [Bezdek, Connelly and Csikós (2006)](https://pi.math.cornell.edu/~connelly/Bezdek-Connelly-Csikos.pdf#page=1). Does the perimeter of the intersection of unit disks never decrease when their centers contract?  
**Result:** For unit disks, suppose the source is a square of circumradius R ≤ 1 with any number of extra centers. The inequality holds if they lie within 0.29R of the center. This allowance rises to 0.40R for R ≥ 0.90 and to 0.45R for R ≥ 0.99. With at most one extra center, 0.40R works for every R ≤ 1.  
**Status:** Restricted proof for arbitrary endpoint contractions in the plane. The general conjecture remains open.

Alexey Kravatskiy · 6 December 2026

[PDF](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex) · [Exact constant checker](verify.cjs)

Run `node verify.cjs` to reproduce the rational interval checks. Build the PDF with `latexmk -pdf note.tex`.
