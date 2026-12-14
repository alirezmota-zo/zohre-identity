#!/usr/bin/env bash
# Requires Python and python-flint. See README.md.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p build
python3 polynomials.py | tee build/poly.log
python3 sharp.py | tee build/sharp.log
python3 gradient.py | tee build/gradient.log
python3 example.py | tee build/example.log
python3 rational.py | tee build/rational.log
python3 certify.py --write build/generated.txt | tee build/certificates.log
python3 controls.py | tee build/controls.log
python3 stability_checks.py | tee build/stability.log
python3 certify.py --read seeds.txt > build/seeded.log
echo 'Fresh and seeded computations passed.'
