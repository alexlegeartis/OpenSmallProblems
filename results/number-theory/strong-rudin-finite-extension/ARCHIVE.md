# Strong Rudin: later computational milestones

**Alexey Kravatsky · archive status, December 2026**

This page distinguishes previously reported checks from the replayable proof in [the note](note.pdf). The publicly replayable range is (6\le N\le78), with no restriction on common difference, using the published classifications and [the included verifier](verify/).

| Date | Historical record | Evidence currently available |
| --- | --- | --- |
| 2026-11-27 | Two computations were reported to close lengths 189–210, with (Q(211)=24). | A contemporaneous progress report. The underlying code, logs and shared arithmetic reduction have not been recovered as a self-contained replay package. |
| 2026-11-28 | A later research record describes finite verification through (N=223). | A dated research record, not a recovered certificate. |

The first report called its two computations independent; the archived reports also identify a shared arithmetic reduction. Agreement of the two implementations is therefore not by itself an independent proof of their mathematical coverage. These entries record work in progress, not an extension of the theorem in the PDF. In particular, the reference progression itself attains 24 squares at length 211 and 25 at length 223; the upper bounds at these lengths still require the preceding caps.

## What would certify the extension

Let (Q(N)) be the maximum number of squares in a nonconstant (N)-term integer progression. The reference progression (1+24j) has the indicated jump lengths. A replay package covering the whole extension from 78 to 223 needs the following unrestricted endpoint exclusions (or independently proved equivalent bounds).

| Length just before a jump | Rule out this many square terms |
| ---: | ---: |
| 92 | 16 |
| 100 | 17 |
| 117 | 18 |
| 126 | 19 |
| 145 | 20 |
| 155 | 21 |
| 176 | 22 |
| 187 | 23 |
| 210 | 24 |
| 222 | 25 |

By monotonicity, a pre-jump upper bound covers the preceding plateau, where the reference count is constant. Also (Q(N+1)\le Q(N)+1), so the bound (Q(210)\le23) gives (Q(211)\le24), and (Q(222)\le24) gives (Q(223)\le25). The reference values give the reverse inequalities. A bound assuming a restricted common difference does not certify these endpoints. No new independent verification beyond length 78 is asserted here.
