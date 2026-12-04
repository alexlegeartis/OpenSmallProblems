# Exact verification

Requires Python 3.10+ and a C++20 compiler. Run from this directory:

```sh
python3 verify_finite_cover_data.py
g++ -std=c++20 -O3 finite_cover.cpp -o /tmp/osp_finite_cover
/tmp/osp_finite_cover five_changes_incidence_0.txt 5 600 /tmp/osp_lonely_replay.json
```

The Python script checks the recorded input and output: it recomputes each incidence bit directly from the exact rational times, checks the file digest, and checks that every prescribed deletion mask occurs exactly once. The C++ run independently replays the exhaustive search. A completed replay must report `exhaustive_no_finite_cover` and `deletion_sets_checked: 4944`. `partial_time_limit` is **not** a completion.

- `five_changes_times_0.json`: rational test times and incidence digest.
- `five_changes_incidence_0.txt`: search input, checked independently by the Python script.
- `five_changes_run_0.json`: recorded original run.
- `finite_cover_independent_audit.json`: additional small exact crosschecks.
