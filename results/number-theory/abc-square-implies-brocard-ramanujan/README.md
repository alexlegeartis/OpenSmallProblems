# An explicit abc bound implies the Brocard–Ramanujan conjecture

| Area | Problem | Result | Status |
|---|---|---|---|
| Number theory | [Brocard–Ramanujan's factorial-square problem](https://www.numdam.org/item/NAM_1885_3_4__391_0/) (1876, 1885; Ramanujan 1913) | The [explicit abc bound discussed by Granville and Tucker](https://www.ams.org/notices/200210/fea-granville.pdf#page=4) (2002), with exponent 2 and constant 1, implies that the three known solutions are the only ones. | Conditional implication; proof dated 8 December 2026. |

[Browkin (2008, §6)](https://doi.org/10.7169/facm/1229696557) obtained the same classification conditional on the explicit exponent 1.8. The proof here applies the exponent-2 bound to the two consecutive factors of one quarter of the factorial and reduces the problem to $0\le n<1024$.

- [Proof](solution.md)
- [LaTeX source](note.tex)
- [Exact verifier](verify.py): run `python3 verify.py`. It checks the finite range independently by integer square roots and by a modular sieve.

[PDF](note.pdf)
