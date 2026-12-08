# Covering a Disk with Disks of Prescribed Radii

**Alexey Kravatskiy · 8 December 2026**

An upper bound of \(49/20=2.45\) for the worst-case total-area ratio for covering a disk by disks of prescribed radii. The prior upper bound was \(2.97\); Füredi's conjectured \(9/4\) remains unresolved. Covers are offline, by translations; for a countable family at the closed threshold, a finite subfamily suffices.

- [Proof](solution.md)
- [Article PDF](note.pdf) and [LaTeX source](note.tex)
- [Exact integer checker](check.py)

Run `python3 -B check.py`. Expected first line: `PASS 57723 28862 37 0`. The checker verifies the finite geometric inequalities using only Python's standard library; the proof identifies its external rectangle covering theorems.

