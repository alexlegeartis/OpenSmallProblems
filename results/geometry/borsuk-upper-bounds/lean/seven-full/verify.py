#!/usr/bin/env python3
"""Replay the exact Lean proof. Run with the pinned Mathlib on LEAN_PATH."""
import json, os, pathlib, re, subprocess, tempfile
from collections import deque
from concurrent.futures import ThreadPoolExecutor

BASE = pathlib.Path(__file__).resolve().parent
ROOT = "BorsukCompleteAllRows"
WHO = "OSP.Borsuk.borsuk_rows_eight_to_twenty_verified"
EXPECTED = "[propext, Classical.choice, Quot.sound]"
ROOTS = [
    "OSP.Borsuk.borsuk_six_thirty_verified",
    "OSP.Borsuk.borsuk_seven_forty_four_verified",
    WHO,
    "OSP.Borsuk.borsuk_strict_against_old_verified",
]
sources = {p.stem:p for p in BASE.glob("*.lean")}
deps = {}
def collect(m):
    if m in deps:
        return
    text = sources[m].read_text()
    if re.search(r"\b(?:sorry|admit|native_decide|axiom)\b", text):
        raise SystemExit("Forbidden proof shortcut in "+m)
    ds = sorted({d for row in re.findall(r"^import\s+([^\n]+)",text,re.M)
                  for d in row.split() if d in sources})
    deps[m] = ds
    for d in ds:
        collect(d)
collect(ROOT)
assert len(deps)==242
if "--list" in __import__("sys").argv:
    print(json.dumps([str(sources[m].relative_to(BASE)) for m in sorted(deps)]))
    raise SystemExit
v = subprocess.check_output(["lean","--version"], text=True)
if "4.33.1" not in v:
    raise SystemExit("Use Lean 4.33.1; got "+v)
jobs = max(1,min(2,int(os.environ.get("JOBS","1"))))
with tempfile.TemporaryDirectory(prefix="borsuk-seven-lean-") as tmp:
    env = dict(os.environ)
    env["LEAN_PATH"] = tmp+os.pathsep+env.get("LEAN_PATH","")
    def run(m):
        p = sources[m]
        d = subprocess.run(["lean","-j1","-o",str(pathlib.Path(tmp)/(m+".olean")),p.name],
             cwd=p.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if d.returncode or re.search(r"\bsorryAx\b",d.stdout):
            raise RuntimeError(m+"\n"+d.stdout)
        outputs = [t for t in d.stdout.splitlines() if "depends on axioms:" in t]
        print(m+" PASS",flush=True)
        return outputs
    pending=set(deps)
    done=set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending:
            ready=sorted(m for m in pending if all(d in done for d in deps[m]))
            if not ready:
                raise RuntimeError("Unresolved dependencies: "+repr(pending))
            for m,res in zip(ready,pool.map(run,ready)):
                if m==ROOT:
                    for name in ROOTS:
                        expected=f"'{name}' depends on axioms: {EXPECTED}"
                        if expected not in res:
                            raise RuntimeError("Unexpected final axiom report: "+repr(res))
                        print(expected,flush=True)
                pending.remove(m)
                done.add(m)
    print(f"Verified {len(done)} modules and the full Borsuk upper-bound suite.",flush=True)
