# OpenSmallProblems

Short, self-contained results in mathematics: proofs, counterexamples, exact statements for restricted classes, and reductions between conjectures. Each entry states its scope and points to the proof. A reduction is not listed as an unconditional solution of its conclusion.

| Area | Problem | Result | Status | Proof package |
| --- | --- | --- | --- | --- |
| Number theory | **Borwein–Loring periodicity question (1990).** Does every rational number in the represented interval have an eventually periodic star-binary expansion? | No. A periodic expansion of a non-dyadic rational forces an odd prime square in its reduced denominator. In particular, 1/3 has no periodic tail in any expansion. | Unconditional counterexample to the periodicity question only; other parts of Erdős #261 remain open. | [Read the proof and PDF](results/number-theory/star-binary-periodicity/) |
| Number theory / combinatorics | **Ordinary Lonely Runner, sixteen total runners.** Is there a time when all fifteen nonzero relative speeds are at distance at least 1/16 from an integer? | Yes within the bounded five-replacement family: speeds at most 256, at least ten from 1 through 15. | Exact finite-family replay, not the unrestricted case; stronger external claims are cited. | [Read the proof, PDF, and certificate](results/number-theory/lonely-runner-five-replacements/) |
| Number theory | **Strong Rudin conjecture (González-Jiménez–Xarles, 2014).** Does the progression 1, 25, 49, … maximize the number of squares among all nonconstant progressions of length N? | Yes for every length from 6 through 156, using exact endpoint checks. A separate lemma bounds overlap with the reference squares. | Finite extension of the published range through 52, using published small-pattern classifications. General conjecture open. **Reported verification through 223** (earlier milestone 211); public independent replay currently through 156, with the longer replay being reconstructed. | [Proof and replay through 156](results/number-theory/strong-rudin-finite-extension/) · [Archive status](results/number-theory/strong-rudin-finite-extension/ARCHIVE.md) |
| Number theory | **Erdős’s factorial-exponent conjecture (1982), #912.** How many distinct exponents occur in the prime factorization of $n!$? | The number is asymptotic to $\sqrt{2\pi}\sqrt{n/\log n}$ under the uniform quantitative Hardy–Littlewood prime-tuple hypothesis used by Montgomery and Soundararajan (2004, Eq. (20)). | Complete conditional proof for all integer $n\to\infty$; no unconditional solution. | [Read the proof and PDF](results/number-theory/erdos-912-factorial-exponents/) |
| Geometry | **Bellman's lost-in-a-forest problem for a rhombus.** At which angles is walking straight for the length of the long diagonal optimal? | Exactly when the smaller angle is at least 60°. Below 60°, an explicit three-segment path is shorter, regardless of starting point or orientation. | Exact threshold for rhombi. The optimum below 60° is not determined. | [Read the proof and PDF](results/geometry/bellman-rhombus-diagonal/) |
| Graph theory | **Hitting all maximum independent sets.** Do graphs with a linear-size independent set always have a sublinear set meeting every maximum independent set (Bollobás–Erdős–Tuza, 1991/1994)? | The random-half conjecture of Alon–Friedgut–Kalai–Kindler (2022/2023) implies this statement, with an explicit finite bound. | Proved one-way implication; neither conjecture is resolved unconditionally. | [Read the proof and PDF](results/graph-theory/random-half-implies-small-transversal/) |
| Number theory / algebraic geometry | **Cassady’s rank-four Hasse question (2022/2023).** Does local isotropy at the prime divisors of \(\mathbb P^3_k\) force global isotropy? | Yes for all constant fields in the question, and for every normal projective threefold over them. | Unconditional proof of the rank-four case; does not extend the claim to ranks 5–8 or fewer places. | [Read the proof and PDF](results/number-theory/rank-four-hasse-threefolds/) |
| Group theory / number theory | **MacHale’s odd-order class spectrum (2022), Kourovka #20.51.** Can every odd integer greater than three occur as the conjugacy-class count of a nonabelian group of odd order? | Yes if Sun’s prime–pronic Conjecture 3.4(i) (2008/2009) holds. | Complete one-way conditional implication, not an unconditional solution. | [Read the proof and PDF](results/group-theory/sun-implies-machale/) |

## Supporting examples (not named open problems)

- **Probability and statistics:** [One prediction does not determine the value of another sample](results/probability-and-statistics/one-sample-forecast/). A self-contained counterexample to an identification shortcut in sequential forecasting, not a solution to a named conjecture. The two identical one-observation experiments give second-sample log-loss gains of 0 and about 0.216 nats.

## Reading and verification

Each package lives at `results/<area>/<result>/`. Start with its README for an exact statement of scope and links to the PDF, an indexable Markdown proof, the LaTeX source, and any bibliography or computational check. The PDFs build with `latexmk -pdf note.tex` from their package directories. A computational check is supplementary unless the note says otherwise. No Lean verification is claimed for these packages.

## Authorship and AI use

Alexey Kravatsky maintains and is the sole human contributor to this collection. OpenAI’s Dot assisted with mathematical exploration, drafting, and computational checks. References to prior results and verification dependencies are given in the individual notes.

## Citation

Cite a specific note using its title and a commit-pinned link. See [CITING.md](CITING.md) and the [BibTeX entries](CITATIONS.bib); use [CITATION.cff](CITATION.cff) for the collection as a whole.

## Related work hosted separately

- [Rudin's conjecture on squares in arithmetic progressions from the abc conjecture](https://arxiv.org/abs/2611.37753): conditional square-root bound. The preprint and [separate Lean repository](https://github.com/alexlegeartis/RudinConjecture) are the canonical locations; neither is duplicated here.
