#!/usr/bin/env bash
# Run independent finite checks from any working directory.
set -euo pipefail
cd "$(dirname "$0")"
python="${PYTHON:-.venv/bin/python}"
if ! command -v "$python" >/dev/null; then
    echo "Set up .venv as described in README.md or set PYTHON." >&2
    exit 2
fi
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
exec "$python" -B checks/run.py "$@"
