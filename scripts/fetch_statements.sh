#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TARGET_DIR="${ROOT_DIR}/data/alpoge-lean-statements"

if [[ -d "${TARGET_DIR}/statements_only" ]]; then
  echo "Upstream statements already present at ${TARGET_DIR}/statements_only"
  exit 0
fi

mkdir -p "${ROOT_DIR}/data"
git clone --depth 1 https://huggingface.co/datasets/nielsr/alpoge-lean-statements "${TARGET_DIR}"
echo "Fetched 41 statement files into ${TARGET_DIR}/statements_only"
