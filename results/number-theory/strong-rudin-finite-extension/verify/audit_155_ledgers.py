from collections import defaultdict
from pathlib import Path
import json,sys

def read_json_rows(path):
    return [json.loads(l) for l in Path(path).read_text().splitlines() if l.lstrip().startswith("{")]

pins = {7:(599742,387128192,"4e4c0f71c37cf64a3f1215df46d30feedca00d916da32c9a34db7e9f839c0e5c"),
        8:(138472,51411679,"8782f47ec5e8fd474783f39c71b4ea3b83035a7bad4361c2479f8e9e43cec02d"),
        9:(4164,714748,"0124a36411096688c1fc66c0c8c40d6f8f91877ce987dd37c811e986a3dd3538"),
        10:(4,319,"d5c864164774b2a13f3b7aa3d1e36e2311498e265d20b69ac8c449ec000d18d0")}
by = defaultdict(list)
for r in read_json_rows(sys.argv[1]):
    if "k" not in r:
        continue
    assert r["cap"] == 155 and r["target"] == 21 and r["k"] in pins
    assert r["status"] == 0 and r["witness"] is None and r["prefixCache"] == 1 and r["frontier"] == 0
    by[r["k"]].append(r)
assert set(by) == set(pins)
for k,(n,nodes,sig) in sorted(pins.items()):
    cursor=seen=0
    for r in sorted(by[k],key=lambda r:r["lo"]):
        assert r["prefixes"]==n and r["prefixSHA"]==sig
        assert r["lo"]==cursor and r["hi"]>cursor and r["hi"]<=n
        assert r["stats"][0]+r["stats"][1]==r["hi"]-cursor
        assert sum(r["depths"])==r["stats"][3]
        seen+=r["stats"][3]; cursor=r["hi"]
    assert cursor==n and seen==nodes
    print(k,len(by[k]),cursor,seen)
ss="db585be721675d7248cefc63c8ff2c138cd04e60881732c0d0b8c52c186f400e"
rows=read_json_rows(sys.argv[2])
ids=[r for r in rows if r.get("kind")=="N155_k6_center_index"]
assert ids and all(i["count"]==8736 and i["count9"]==8730 and i["count10"]==6 and i["centerSHA"]==ss for i in ids)
cur=checked=0
counts=[0]*5
for r in sorted((r for r in rows if r.get("kind")=="N155_k6_center_shard"),key=lambda r:r["lo"]):
    assert r["lo"]==cur and cur<r["hi"]<=8736 and r["centerSHA"]==ss
    assert r["status"]==0 and r["witness"] is None
    c=r["counts"]
    assert c[0]==c[1]+c[2]==r["hi"]-cur and c[4]==sum(r["depths"])
    counts=[a+b for a,b in zip(counts,c)]
    cur=r["hi"]; checked+=r["comparedRightMasks"]
assert cur==8736 and counts==[8736,4076,4660,0,24793] and checked==29539
print("COMPLETE generic ledgers only; the separate classified model scan is required")

