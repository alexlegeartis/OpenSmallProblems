#!/usr/bin/env bash
# Run from the pinned Mathlib checkout: lake env bash /absolute/path/replay-deps.sh.
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp -- "$src"/*.lean "$build/"
cd "$build"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
order=$(python3 - <<'PY'
from pathlib import Path
import re
sources = {p.stem: p for p in Path('.').glob('*.lean')}
permanent, temporary = set(), set()
def visit(module):
    if module in permanent:
        return
    if module in temporary:
        raise SystemExit(f'Circular Lean import: {module}')
    temporary.add(module)
    for line in re.findall(r'^import ([^\n]+)', sources[module].read_text(), re.M):
        for dep in line.split():
            if dep in sources:
                visit(dep)
    temporary.remove(module)
    permanent.add(module)
    print(module)
for module in sorted(sources):
    visit(module)
PY
)
mapfile -t modules <<< "$order"
for module in "${modules[@]}"; do
  lean -j1 -M5000 -o "$module.olean" "$module.lean" | tee -a replay.log
done
if grep -qE 'sorryAx|uses .sorry.' replay.log; then
  echo 'Lean replay contains an unproved placeholder.' >&2
  exit 1
fi
echo "PASS: ${#modules[@]} Lean modules checked"
