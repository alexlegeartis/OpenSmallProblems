# The Square-Exponent $abc$ Bound Implies the Primitive Jeśmanowicz Conjecture

| Area | Problem | Result | Status |
|---|---|---|---|
| Number theory | [Jeśmanowicz’s primitive Pythagorean conjecture (1956)](https://doi.org/10.14708/wm.v1i2.2796) | The explicit [square-exponent $abc$ bound](https://www.ams.org/notices/200210/fea-granville.pdf#page=4) implies the primitive conjecture. It suffices even to assume $C\le(2\operatorname{rad}(ABC))^{63/25}$. | Conditional implication |

For a primitive positive Pythagorean triple $(a,b,c)$, the only positive integer solution to $a^x+b^y=c^z$ is $(2,2,2)$ under the stated hypothesis. The theorem does not cover arbitrarily scaled triples.

- [Article](note.pdf) · [LaTeX](note.tex) · [Proof](solution.md)
- \`python3 verify.py\` checks Browkin’s 12 tabulated triples and replays all finite residual cases, including 580 ordered exponent pairs at $z=6,7$ with exact integer arithmetic.

Proof date: 8 December 2026.
