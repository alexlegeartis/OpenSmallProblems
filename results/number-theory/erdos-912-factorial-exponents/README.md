# The factorial-exponent asymptotic from uniform Hardy–Littlewood

**Alexey Kravatskiy · December 2026**

For $n!$, let $h(n!)$ count the distinct exponents in its prime factorization. We show
$$
h(n!)\sim\sqrt{2\pi}\sqrt{\frac{n}{\log n}}
$$
along all integers $n\to\infty$, conditional on the [uniform quantitative Hardy–Littlewood hypothesis used by Montgomery and Soundararajan (2004), Eq. (20)](https://arxiv.org/pdf/math/0409258#page=5). Only polylogarithmic shifts are needed. This implies the complete [Erdős #912 conjecture](https://www.erdosproblems.com/912), stated by Erdős in 1982. It is not an unconditional solution.

- [PDF](note.pdf)
- [Lean formalization](lean/README.md)
- [Complete Markdown proof](solution.md)
- [LaTeX source](note.tex)
- [References (BibTeX)](references.bib)

To rebuild the PDF, run `latexmk -pdf note.tex` in this directory.
