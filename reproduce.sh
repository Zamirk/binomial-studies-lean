#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "Reproducing 01-carries"
(
  cd 01-carries
  python3 graphs.py
)

echo "Reproducing 02-valuations"
(
  cd 02-valuations
  python3 graphs.py
)

echo "Reproducing 03-square-divisors"
(
  cd 03-square-divisors
  python3 graphs.py
)

echo "Reproducing 04-pascal-cuts"
(
  cd 04-pascal-cuts
  python3 graphs.py
)

echo "Reproducing 05-ballot-powers"
(
  cd 05-ballot-powers
  python3 check.py
)

echo "Reproducing 06-levin-inequality"
(
  cd 06-levin-inequality
  python3 check.py
)
