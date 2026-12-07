# When the long diagonal is optimal for escaping a rhombus

**Author:** Alexey Kravatskiy.

**Exact rhombus criterion.** The long diagonal is optimal if and only if the smaller angle is at least 60 degrees. A shorter universal escape path is proved for smaller angles; its optimality is not asserted.

- [PDF note](note.pdf)
- [Markdown proof](solution.md)
- [LaTeX source](note.tex)
- [Lean formalization](lean/README.md)
- [Bibliographic records](references.bib)

The proof gives explicit coordinates and verifies escape by projecting against the two edge normals in every orientation. The known 60-degree cover is credited to Gerriets and Poole. To reproduce the PDF, run `latexmk -xelatex note.tex` here.
