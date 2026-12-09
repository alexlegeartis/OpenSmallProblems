#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?usage: bash verify.sh /path/to/mathlib}"
lake env bash "$src/replay.sh"
