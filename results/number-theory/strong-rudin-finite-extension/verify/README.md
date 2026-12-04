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
