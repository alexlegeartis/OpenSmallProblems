# Citing OpenSmallProblems

## Reference for the online collection

Alexey Kravatskiy, Valentin Khrulkov, and Ivan Oseledets. *OpenSmallProblems: Automated Mathematical Discovery with OpenAI Dot*. 2026. [https://opensmallproblems.github.io/overview/](https://opensmallproblems.github.io/overview/)

```bibtex
@misc{kravatskiy2026opensmallproblems,
  author = {Kravatskiy, Alexey and Khrulkov, Valentin and Oseledets, Ivan},
  title  = {{OpenSmallProblems}: Automated Mathematical Discovery with {OpenAI Dot}},
  year   = {2026},
  url    = {https://opensmallproblems.github.io/overview/}
}
```

Use one bibliography entry for the collection. In the text, identify the result by the full title of the note and, where useful, a theorem or section number. Link the title directly to the note.

> See Kravatskiy et al. (2026), [“The non-induced oriented Erdős–Hajnal dichotomy”](https://opensmallproblems.github.io/notes/noninduced-oriented-erdos-hajnal/), Theorem 1.

If you need to show the note title in the bibliography itself, keep the same collection author list, title, year and URL, and append a section locator. BibTeX styles that print `note` can display it.

```bibtex
note = {Section: The non-induced oriented Erd{\H{o}}s--Hajnal dichotomy},
```

The URL identifies the living overview and its current PDF. The overview records its first publication and revision dates; use a commit-pinned version from its history if you need to specify exactly which edition you cited. The bibliography year is the first publication year.

## Citing a standalone note or checking an exact version

The note pages give their own bylines and commit-pinned sources; the collection byline does not transfer to individual notes. [CITATIONS.bib](CITATIONS.bib) retains individual-note entries for readers who specifically need them. To pin an exact proof version, use its commit-pinned link from the result table or note page. Cite the relevant original work separately when relying on it; preserve any stated hypotheses or limits.
