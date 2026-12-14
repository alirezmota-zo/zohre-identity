#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'if not __debug__: raise RuntimeError("Run without Python optimisation")'
for f in examples.py binary_examples.py check_interpolation.py check_two_layers.py tests/*_checks.py; do
  echo "Running $f"
  python3 "$f"
done
