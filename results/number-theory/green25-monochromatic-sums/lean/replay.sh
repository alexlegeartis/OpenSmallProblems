#!/usr/bin/env bash
# Run inside Mathlib's "lake env", with Lean 4.33.1 and Mathlib pinned as documented.
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
python3 - <<'PY' > "$out/modules"
import pathlib, re
done, visiting = set(), set()
def visit(path):
    if path in done: return
    if path in visiting: raise RuntimeError(f"Cyclic import: {path}")
    visiting.add(path)
    for dep in re.findall(r"^import\s+(Green25[A-Za-z0-9]+)\s*$", path.read_text(), re.M):
        visit(pathlib.Path(f"{dep}.lean"))
    visiting.remove(path)
    done.add(path)
    print(path.stem)
visit(pathlib.Path("Green25MainTheorem.lean"))
if done != set(pathlib.Path(".").glob("Green25*.lean")):
    raise RuntimeError("Some supplied modules were not reached by Green25MainTheorem")
PY
while IFS= read -r mod; do
  printf '\n>>> %s\n' "$mod"
  lean -j1 -o "$out/$mod.olean" "$mod.lean"
done < "$out/modules"
