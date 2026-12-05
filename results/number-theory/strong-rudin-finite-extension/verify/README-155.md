# Replay the exact upper bound at length 155

This check rules out 21 square terms in any nonconstant integer arithmetic progression of length 155. See the [addendum](../through156.pdf) for why this extends the earlier range through 156.

**Dependencies:** Python 3 with NumPy, Linux, gcc, as and ld. Download the [official González-Jiménez–Xarles supplement](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/CCC59F8F8B8FB126A3ED6C8ADF6E8393/S1461157013000259sup001.zip) as `gjx.zip`; its SHA-256 is `ba50b834e2d571f9c39f6ce0939131cfaf961ac3bdb65edd7a22233c25ec6637`. Run from this directory (Bash). The classified branch must produce `classified 155 20 1877`.

```sh
set -o pipefail
sed '/^d=native(C,92)/,$d' replay_92_100_117.py | env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 - gjx.zip
env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 replay_155_generic.py gjx.zip --full --cache | tee n155-generic.log
env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 replay_155_center.py gjx.zip --expect-center-sha db585be721675d7248cefc63c8ff2c138cd04e60881732c0d0b8c52c186f400e --center-range 0 32 --center-chunk 32 --center-audit | tee n155-center.log
env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 replay_155_center.py gjx.zip --expect-center-sha db585be721675d7248cefc63c8ff2c138cd04e60881732c0d0b8c52c186f400e --center-range 32 8736 --center-chunk 2176 --center-audit | tee -a n155-center.log
python3 audit_155_ledgers.py n155-generic.log n155-center.log
```

For a shorter generic replay, append `--branch 7` (or 8, 9, 10) or `--range K LO HI`. A partial run alone does not certify the endpoint.

The archived exact shard outputs are [generic](n155-generic.jsonl) and [center](n155-center.jsonl). Check their coverage without repeating the search with `python3 audit_155_ledgers.py n155-generic.jsonl n155-center.jsonl`. This audits the ledgers, not the correctness of the arithmetic or exhaustive search. The original shards completed and the archive audit passed. The packaged wrappers were tested on the full branches 9 and 10 and the initial ranges of branches 6 and 7. The original published classifications and the earlier finite proof are dependencies.
