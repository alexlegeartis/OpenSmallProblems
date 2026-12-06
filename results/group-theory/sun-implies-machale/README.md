# Sun’s prime–pronic conjecture implies MacHale’s odd-order class spectrum

**Alexey Kravatskiy · December 2026**

A conditional proof of the entire [Kourovka Notebook Problem 20.51](https://arxiv.org/pdf/1401.0300v51#page=165) (MacHale, 2022): every odd integer greater than three is the number of conjugacy classes of some nonabelian group of odd order, assuming [Sun’s Conjecture 3.4(i)](https://arxiv.org/pdf/0803.3737v7#page=11) (documented in 2008; published in 2009). Neither conjecture is asserted unconditionally.

- [PDF](note.pdf)
- [Complete Markdown proof](solution.md)
- [LaTeX source](note.tex)
- [References (BibTeX)](references.bib)

To rebuild the PDF, run `latexmk -pdf note.tex` in this directory.

## Lean replay

[SunMacHale.lean](SunMacHale.lean) checks the arithmetic reduction for every odd target above three, including the finite exception and the witness for 21. The result `sun_implies_spectrum` then applies an explicit semidirect-product class-count premise. The arithmetic statement of [Sun's Conjecture 3.4(i)](https://arxiv.org/pdf/0803.3737v7#page=11) and the standard group-theoretic realization step are inputs; this module does not construct the groups in Lean. Run `lean SunMacHale.lean`. Both exported results have no user-defined axioms or `sorry`.
