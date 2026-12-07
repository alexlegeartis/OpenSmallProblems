# Visibility Bounds for Square Grids at Sixty Degrees

**Area:** Discrete geometry and Diophantine approximation.  
**Problem:** [Visibility of a union of grids (Shirandami, 2023, Problem 1.2)](https://link.springer.com/article/10.1007/s00209-023-03331-5). What length must a segment have to pass within ε of a point in the union?  
**Result:** With arbitrary translations, square grids rotated by 0°, 60° and 120° have visibility length of order 1/ε², with matching bounds. The first two grids alone have visibility length of order 1/ε³.  
**Status:** Sharp orders for these two configurations; optimality over arbitrary unions of grids and the general Danzer problem remain open.

Alexey Kravatskiy · 6 December 2026

[PDF](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex) · [Lean: upper and lower bound replays](lean/README.md)

Lean checks both exact bounds from the real segment and grid coordinates, including the construction of empty corridors, the arbitrary translations, and the visibility infimum. Reduced Dirichlet approximation is proved from Mathlib, so there are no extra theorem hypotheses.
