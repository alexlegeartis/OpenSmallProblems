#!/usr/bin/env bash
set -euo pipefail
source_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
build_dir="$(mktemp -d)"
trap 'rm -rf -- "$build_dir"' EXIT
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
cp -- "$source_dir"/*.lean "$build_dir/"
cd -- "$build_dir"

build() {
  printf 'Checking %s\n' "$1"
  lean -j1 -M "${LEAN_MEMORY_MB:-5600}" -o "${1%.lean}.olean" "$1"
}
build UlamCore.lean
build UlamTable.lean
for family in UlamCertSeed UlamCertReturnShort UlamCertEarly UlamCertLate; do
  for file in "${family}"_Part*.lean; do build "$file"; done
  build "$family.lean"
done
build UlamMainShort.lean
