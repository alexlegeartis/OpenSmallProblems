# Replaying the finite extension

Requires Python 3 and a compiler with GCC-compatible 128-bit integers and C++20 support. Download the [official supplement](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/CCC59F8F8B8FB126A3ED6C8ADF6E8393/S1461157013000259sup001.zip) as `gjx.zip`. The preparation script checks its SHA-256 and extracts only the tables used by the replay; third-party data are not duplicated here.

Run in this directory:

```sh
python3 prepare_gjx.py gjx.zip
python3 finite_extension/audit_published_lists.py
g++ -std=c++20 -O3 finite_extension/extend_windows.cpp -o /tmp/osp_rudin_windows
/tmp/osp_rudin_windows 57 70 77
python3 finite_extension/classify_survivors.py 70:14 77:15
python3 finite_extension/audit_classified_records_independent.py 70:14 77:15
```

The candidate counts and remaining window survivors are 98,760/0, 118,977,462/421 and 257,189,102/1,160. The classification and independent audit must then eliminate all 421 and 1,160 survivors, respectively. The independent audit recomputes the exact rational nonsquare for each relevant source model; it does not validate the external completeness theorem. An optional independent enumeration for the first endpoint is `python3 finite_extension/audit_extension_independent.py 57:13`.

The complete entry for the overlap lemma is mask 167, positions 0,1,2,5,7 in the extracted `5tuples_output.m`; it is marked complete and has the single nonconstant model displayed in the note (besides the constant model).

## Extending the replay through 101

Run the following in the same directory using the same official ZIP. Requires NumPy and Linux GCC/binutils (the short C checker is compiled into temporary anonymous descriptors).

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 replay_92_100.py gjx.zip
```

This scans the exact affine embeddings of all published complete nonconstant five-point models separately, then excludes patterns using none of the complete shapes. The generic branches exhaust 1,319,840 states at length 92 and 2,466,781 at length 100. Both must print `survivors 0`; a timeout, a nonzero exit code or missing rows do not count as a replay. For each tested endpoint, this covers all nonzero common differences. For later endpoints the complete-model scan alone does **not** replace the generic search. The input data and original arithmetic geometry are still independent published dependencies.

## Full replay through 118

Use the same official archive and tools as above:

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 replay_92_100_117.py gjx.zip
```

This independently repeats 92 and 100, then generates the 762 symmetric rank-zero exclusions for 117, verifies their table hash, and exhausts all four generic 117 branches (13,928,399 states total). The upper cap $Q(117)\le17$ applies to every common difference; the reference jump gives equality at 118. To print the exact quartic local obstructions, append `--print-certificates`. No timeout or trial-only result is accepted for the three endpoints. The published Magma classifications remain a dependency.

## Extension through 127

After replaying the checks above, run:

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 replay_126.py gjx.zip --full
```

The same official ZIP is used. The complete-model maximum 18 for 126 is printed by the preceding unified checker. This script regenerates 876 rank-zero classes and completes the four generic branches; the final line must be `COMPLETE N126 generic branch: no size-19 set`. The default, without `--full`, is only a preflight; `--range` is likewise partial. The complete run visits 39,299,043 states and uses the previously verified caps as spacing bounds. Neither replay script embeds upstream data.

## Extension through 146

After the earlier replays, run:

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 replay_145.py gjx.zip --full
```

The unified 92–117 checker already prints the complete-classified branch maximum 19 for length 145. The new script regenerates the rank-zero table (1,111 certified quartets) and tests the generic branch in twelve deterministic shards. The expected complete marker is `COMPLETE N145 generic branch: no size-20 set`. [The full shard ledger](replay_145_shards.jsonl) records ranges, prefix fingerprints, and node counts; total coverage is 1,323,348 prefixes and 229,394,300 nodes. A `--full --range K LO HI` run is only a single shard; `--resume` covers only the specific remaining ranges from the archived interruption. A pilot, an isolated range or an incomplete resume does not prove the cap. The complete run is about 3.5 minutes of single-core search on the audit machine, plus setup.
