"""Check the Lean endpoint and all of its local dependencies in a fresh directory."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
done = set()

with tempfile.TemporaryDirectory(prefix="marcus-lean-") as tmp:
    env = dict(os.environ)
    env["LEAN_PATH"] = tmp + os.pathsep + env.get("LEAN_PATH", "")

    def verify(module):
        if module in done:
            return
        src = root / (module + ".lean")
        content = src.read_text(encoding="utf-8")
        for dep in re.findall(r"^import (Marcus\w+)$", content, re.M):
            verify(dep)
        print("Checking", src.name, flush=True)
        cmd = ["lean", "-j1", "-o", str(Path(tmp) / (module + ".olean")), str(src)]
        log = subprocess.check_output(cmd, cwd=root, env=env, text=True, stderr=subprocess.STDOUT)
        if re.search(r"sorryAx|declaration uses 'sorry'", log):
            raise RuntimeError(log)
        print(log, end="", flush=True)
        done.add(module)

    verify("MarcusPSD")
    print(f"Verified the published endpoint across {len(done)} Lean modules.")
