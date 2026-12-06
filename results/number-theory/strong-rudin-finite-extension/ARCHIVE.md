# Strong Rudin: later computational milestones

**Alexey Kravatskiy · archive status, December 2026**

This page distinguishes previously reported checks from the replayable proof in [the note](note.pdf) and [the addendum](through156.pdf). The publicly replayable range is $6\le N\le156$, with no restriction on common difference, using the published classifications and [the included verifier](verify/).

| Date | Historical record | Evidence currently available |
| --- | --- | --- |
| 2026-11-27 | Two computations were reported to close lengths 189–210, with $Q(211)=24$. | A contemporaneous progress report. The underlying code, logs and shared arithmetic reduction have not been recovered as a self-contained replay package. |
| 2026-11-28 | A later research record describes finite verification through $N=223$. | A dated research record, not a recovered certificate. |

The first report called its two computations independent; the archived reports also identify a shared arithmetic reduction. Agreement of the two implementations is therefore not by itself an independent proof of their mathematical coverage. These entries record work in progress and do not extend the verified range. The first six new endpoint checks have since been reconstructed and independently replayed. In particular, the reference progression itself attains 24 squares at length 211 and 25 at length 223; the upper bounds at these lengths still require the preceding caps.

## What would certify the extension

Let $Q(N)$ be the maximum number of squares in a nonconstant $N$-term integer progression. The reference progression $1+24j$ has the indicated jump lengths. The next table lists the original ten unrestricted endpoint exclusions needed above 78. The first six are now replayable, yielding the entire range through 156; four generic endpoint searches remain.

| Length just before a jump | Rule out this many square terms | Replay status |
| ---: | ---: | --- |
| 92 | 16 | Complete |
| 100 | 17 | Complete |
| 117 | 18 | Complete (including symmetric-quartet filter) |
| 126 | 19 | Complete (actual-span and symmetric-quartet filters) |
| 145 | 20 | Complete (all twelve exact shards) |
| 155 | 21 | Complete ([exact replay and logs](verify/README-155.md)) |
| 176 | 22 | Generic search not yet replayed |
| 187 | 23 | Generic search not yet replayed |
| 210 | 24 | Generic search not yet replayed |
| 222 | 25 | Generic search not yet replayed |

By monotonicity, a pre-jump upper bound covers the preceding plateau, where the reference count is constant. Also $Q(N+1)\le Q(N)+1$, so the bound $Q(210)\le23$ gives $Q(211)\le24$, and $Q(222)\le24$ gives $Q(223)\le25$. The reference values give the reverse inequalities. A bound assuming a restricted common difference does not certify these endpoints. No independent verification beyond length 156 is asserted here.
