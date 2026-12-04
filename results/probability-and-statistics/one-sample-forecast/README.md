# One prediction does not determine the value of another sample

**Unconditional finite-model counterexample.** Two experiments give the same Bayesian prediction and data law after one observation, but differ in the expected log-loss improvement from a second observation.

- [PDF note](note.pdf)
- [Markdown proof](solution.md)
- [LaTeX source](note.tex)
- [Exact finite-probability check](verify.py), runnable with `python3 verify.py`

To reproduce the PDF, run `latexmk -pdf note.tex` in this directory.
