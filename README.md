# OpenSmallProblems

Short, self-contained results in mathematics: proofs, counterexamples, exact statements for restricted classes, and reductions between conjectures. Each entry states its scope and points to the proof. A reduction to an open hypothesis is not listed as an unconditional solution of its conclusion.

## Results by area

Jump to [number theory](#number-theory), [combinatorics and graph theory](#combinatorics-and-graph-theory), [discrete geometry](#discrete-geometry-and-point-configurations), [convex geometry](#convex-geometry-and-geometric-probability), or [group theory and algebraic geometry](#group-theory-and-algebraic-geometry).

### Number theory

| Problem | Result | Status | Proof package |
| --- | --- | --- | --- |
| **[Strong Rudin conjecture (González-Jiménez–Xarles, 2014)](https://arxiv.org/pdf/1301.5122v1#page=1).** Does the progression 1, 25, 49, … maximize the number of squares among all nonconstant progressions of length N? | Yes for every length from 6 through 156, using exact endpoint checks. A separate lemma bounds overlap with the reference squares. | Finite extension of the published range through 52, using published small-pattern classifications. General conjecture open. **Reported verification through 223** (earlier milestone 211); public independent replay currently through 156, with the longer replay being reconstructed. | [Proof and replay through 156](results/number-theory/strong-rudin-finite-extension/) · [Archive status](results/number-theory/strong-rudin-finite-extension/ARCHIVE.md) · Verified through 156: 5 Dec 2026 |
| **[Erdős’s factorial-exponent conjecture (1982, display (4), p. 27)](https://www.renyi.hu/~p_erdos/1982-08.pdf#page=3), #912.** How many distinct exponents occur in the prime factorization of $n!$? | The number is asymptotic to $\sqrt{2\pi}\sqrt{n/\log n}$ under the [uniform quantitative Hardy–Littlewood prime-tuple hypothesis (Montgomery–Soundararajan, 2004, Eq. (20))](https://arxiv.org/pdf/math/0409258#page=5), restricted to polylogarithmic shifts. | Complete conditional proof for all integer $n\to\infty$; no unconditional solution. | [Read the proof and PDF](results/number-theory/erdos-912-factorial-exponents/) · Conditional proof recorded: 5 Dec 2026 |
| **[Borwein–Loring periodicity question (1990, p. 391)](https://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf#page=16).** Does every rational number in the represented interval have an eventually periodic star-binary expansion? | No. A periodic expansion of a non-dyadic rational forces an odd prime square in its reduced denominator. In particular, 1/3 has no periodic tail in any expansion. | Unconditional counterexample to the periodicity question only; other parts of [Erdős #261](https://www.erdosproblems.com/261), documented by [Erdős (1988, p. 104)](https://www.renyi.hu/~p_erdos/1988-22.pdf#page=3), remain open. | [Read the proof and PDF](results/number-theory/star-binary-periodicity/) · Proof recorded: 4 Dec 2026 |

### Combinatorics and graph theory

| Problem | Result | Status | Proof package |
| --- | --- | --- | --- |
| [Binary Ulam word growth (Adutwum et al., 2025, p. 2)](https://math.colgate.edu/~integers/z102/z102.pdf#page=2). Does the number of binary Ulam words grow exponentially? | Yes. For every n ≥ 95 there are at least ρ^(n−103) words, where ρ ≈ 1.1002762355 solves ρ⁻⁴ + ρ⁻¹² = 1. | Complete lower bound for all large lengths; exact growth and the density conjecture remain open. | [Proof, PDF, and checker](results/combinatorics/ulam-words-exponential-growth/) · Proof completed: 6 Dec 2026 |
| **[Bollobás–Erdős–Tuza conjecture on maximum independent sets (1991/1994)](https://arxiv.org/pdf/2208.06858v2#page=13).** Do graphs with a linear-size independent set always have a sublinear set meeting every maximum independent set? The link gives the formulation as Conjecture 4.1. | The [random-half conjecture of Alon–Friedgut–Kalai–Kindler (2022/2023, Conjecture 2.9)](https://arxiv.org/pdf/2208.06858v2#page=7) implies this statement, with an explicit finite bound. | Proved one-way implication; neither conjecture is resolved unconditionally. | [Read the proof and PDF](results/graph-theory/random-half-implies-small-transversal/) · Reduction recorded: 3 Dec 2026 |
| [Harutyunyan–McDiarmid’s oriented Erdős–Hajnal conjecture (2025, Conjecture 3)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p27/pdf#page=4). Which ordinary forbidden subdigraphs guarantee polynomial-size acyclic sets? | Exactly the acyclic forbidden graphs. If the forbidden graph contains a directed cycle, a construction with sufficiently large directed girth violates the bound. | Complete ordinary (non-induced) classification, extending [Hajebi’s cyclic-triangle disproof (2026)](https://arxiv.org/abs/2612.06264v1). The classical undirected conjecture remains open. | [Proof and PDF](results/graph-theory/noninduced-oriented-erdos-hajnal/) · Proof completed: 6 Dec 2026 |
| [The induced six-cycle exception to Reed–Yuditsky’s typical coloring theorem (2025, Theorems 3–4)](https://arxiv.org/html/2506.01070v1#S1). Does the chromatic number typically equal the clique number? | No. Almost every labelled graph without an induced six-cycle has chromatic number at least (1/4 − o(1))n and clique number at most (7/40 + o(1))n. The gap survives every deletion of at most n/8 vertices. | Complete asymptotic comparison, not a statement about every graph. Uses [Reed’s partition theorem (2025)](https://arxiv.org/html/2506.03544v1#S8) and refines [Yang’s counting method (2026)](https://arxiv.org/html/2610.39595v1#S4). | [Proof and PDF](https://github.com/alexlegeartis/OpenSmallProblems/tree/2713559fc06b182fbba69eb4f2e401b3a0c709b8/results/graph-theory/typical-induced-c6-chromatic-gap/) · Proof completed: 6 December 2026 (UTC) |
| **[Ordinary Lonely Runner](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/jctb98runner.pdf#page=4), sixteen total runners.** Is there a time when all fifteen nonzero relative speeds are at distance at least 1/16 from an integer? | Yes within the bounded five-replacement family: speeds at most 256, at least ten from 1 through 15. | Exact finite-family replay, not the unrestricted case; stronger external claims are cited. | [Read the proof, PDF, and certificate](results/number-theory/lonely-runner-five-replacements/) · Posted: 4 Dec 2026 |

### Discrete geometry and point configurations

| Problem | Result | Status | Proof package |
| --- | --- | --- | --- |
| [Extensible no-three-in-line (Erde, 2023, §5)](https://arxiv.org/html/2310.18163v1#S5). Can the known probabilistic existence proof be made explicit? | A deterministic polynomial-time algorithm produces one infinite set with no collinear triple and ≥2⁻²³n points for every sufficiently large [n]². | Complete explicit construction; derandomizes Korsky’s 2026 probabilistic proof. Does not settle finite saturation. | [Proof and PDF](results/geometry/erde-extensible-no-three-in-line/) · Proof completed: 6 Dec 2026 |
| [Spherical distance sums (Steinerberger, §15(2); posed by 2024)](https://faculty.washington.edu/steinerb/openproblems.pdf#page=18). Can one explicit sequence attain the optimal order at every prefix? | Yes. One deterministic sequence has distance-sum deficit O(√N) for every N. | Complete answer for a single explicit sequence on the unit sphere; no claim for greedy insertion. | [Proof, PDF](results/geometry/sphere-prefix-optimal-distance/) · Proof completed: 6 Dec 2026 |
| [Equidissection algebraicity (Kasimatis–Stein, 1990, Question 5)](https://doi.org/10.1016/0012-365X(90)90384-T). Are all tile-vertex coordinates algebraic over the polygon corner field? | Yes, even without edge-to-edge intersections. Prescribing positive tile areas gives finitely many dissections. | Complete answer for every equidissection of a simple polygon; extends Frolov’s projective argument. | [Proof and PDF](results/geometry/kasimatis-stein-equidissection-algebraicity/) · Proof completed: 6 Dec 2026 |
| **[Bellman’s lost-in-a-forest problem (1956)](https://doi.org/10.1090/S0002-9904-1956-10021-9) for a rhombus.** At which angles is walking straight for the length of the long diagonal optimal? | Exactly when the smaller angle is at least 60°. Below 60°, an explicit three-segment path is shorter, regardless of starting point or orientation. | Exact threshold for rhombi. The optimum below 60° is not determined. | [Read the proof and PDF](results/geometry/bellman-rhombus-diagonal/) · Proof recorded: 3 Dec 2026 |

### Convex geometry and geometric probability

| Problem | Result | Status | Proof package |
| --- | --- | --- | --- |
| [Distance-variance isoperimetry (Steinerberger, §28; posed in 2024)](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30). Which fixed-volume sets minimize the variance of the distance between two uniform points? | Balls uniquely minimize in dimensions 1–4. In dimensions ≥5 every minimizer is a spherical shell with a positive inner radius. | Complete shape classification; sharp constant and all minimizing radii are given by a finite scalar prescription. | [Proof, PDF](results/geometry/distance-variance-spherical-shells/) · Proof completed: 6 Dec 2026 |
| **[Nayar–Tkocz conjecture on sections of ℓₚ balls (2018/2020)](https://arxiv.org/html/1810.02038v2#S1).** Is central-section volume log-concave in the logarithms of the coordinate dilation factors for every p > 1? | Yes, in every ambient dimension and for every linear subspace, by a transfer from [symmetric log–Brunn–Minkowski (OpenAI, 2026, Theorem 1.1)](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-logarithmic-Brunn-Minkowski-conjecture-September-23-2026/paper.pdf). | Complete proof and classification of equality for finite p; uses an established theorem. Not formalized in Lean. | [Read the proof and PDF](results/geometry/nayar-tkocz-lp-sections/) · Posted: 5 Dec 2026 |

### Group theory and algebraic geometry

| Problem | Result | Status | Proof package |
| --- | --- | --- | --- |
| **[MacHale’s odd-order class spectrum (2022), Kourovka #20.51](https://arxiv.org/pdf/1401.0300v51#page=165).** Can every odd integer greater than three occur as the conjugacy-class count of a nonabelian group of odd order? | Yes if [Sun’s prime–pronic Conjecture 3.4(i) (2008/2009)](https://arxiv.org/pdf/0803.3737v7#page=11) holds. | Complete one-way conditional implication, not an unconditional solution. | [Read the proof and PDF](results/group-theory/sun-implies-machale/) · Reduction recorded: 5 Dec 2026 |
| **[Cassady’s rank-four Hasse question (2022/2023, Example 3.5 in the revision)](https://arxiv.org/pdf/2204.06368v2#page=9).** Does local isotropy at the prime divisors of \(\mathbb P^3_k\) force global isotropy? | Yes for all constant fields in the question, and for every normal projective threefold over them. | Unconditional proof of the rank-four case; does not extend the claim to ranks 5–8 or fewer places. | [Read the proof and PDF](results/number-theory/rank-four-hasse-threefolds/) · Proof recorded: 5 Dec 2026 |

## Supporting examples (not named open problems)

- **Probability and statistics:** [One prediction does not determine the value of another sample](results/probability-and-statistics/one-sample-forecast/). A self-contained counterexample to an identification shortcut in sequential forecasting, not a solution to a named conjecture. The two identical one-observation experiments give second-sample log-loss gains of 0 and about 0.216 nats. Proof recorded: 4 Dec 2026.

## Reading and verification

Each package lives at `results/<area>/<result>/`. Start with its README for an exact statement of scope and links to the PDF, an indexable Markdown proof, the LaTeX source, and any bibliography or computational check. The package column records when the stated result was completed or first documented (UTC dates). When that day cannot be verified, it instead gives the day the package was posted, explicitly marked as such. These dates are separate from dates of original problem statements. The PDFs build with `latexmk -pdf note.tex` from their package directories. A computational check is supplementary unless the note says otherwise. No Lean verification is claimed for these packages.

## Authorship and AI use

OpenSmallProblems is a project in automated mathematical research. OpenAI’s Dot identifies open problems in the literature, develops proofs and reductions, checks the arguments, and drafts the notes. Alexey Kravatskiy directs the project and curates the results. References to prior results and verification dependencies are given in the individual notes.

## Citation

Cite a specific note using its title and a commit-pinned link. See [CITING.md](CITING.md) and the [BibTeX entries](CITATIONS.bib); use [CITATION.cff](CITATION.cff) for the collection as a whole.

## Related work hosted separately

- [Rudin's conjecture on squares in arithmetic progressions from the abc conjecture](https://arxiv.org/abs/2611.37753): a conditional square-root bound for the [original Rudin conjecture (1960, §4.6)](https://doi.org/10.1512/iumj.1960.9.59013), assuming the [classical abc conjecture (Masser–Oesterlé; Oesterlé’s 1988 exposition, Conjecture 3)](https://www.numdam.org/item/SB_1987-1988__30__165_0.pdf#page=6). The preprint and [separate Lean repository](https://github.com/alexlegeartis/RudinConjecture) are the canonical locations; neither is duplicated here.
