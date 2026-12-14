#!/usr/bin/env bash
# Usage: REPLAY=1 lake env bash verify.sh
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
bash "$src/verify-capacity.sh"
bash "$src/verify-binary.sh"
