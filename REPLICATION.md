# Replication & Independent Verification Guide

This repository is engineered for 100% deterministic offline replication with **zero Mathlib dependencies**.

## Current files and the historical timestamp

For this revision, check [MANIFEST.sha256](MANIFEST.sha256) on an LF checkout
with `sha256sum -c MANIFEST.sha256`. It lists every tracked file except
itself. The entries hash the exact file contents stored by Git. Record the
commit ID with your results.

[CHECKSUMS.sha256](CHECKSUMS.sha256) and the adjacent `.tsr` and `.ots`
files preserve an earlier timestamp submission. Those receipts concern
the original list, whose SHA-256 digest is
`179e3640e1760dd3344de9b44975d14cac197fcb7c97cddf787800ccb0e740c4`. Some entries predate later edits.
Use that file only when investigating the original submission. The
receipts do not authenticate the new inventory, authorship or the proofs.

## Prerequisites

- **Lean 4.35.0** (managed via `elan`, pinned in `lean/lean-toolchain` as `leanprover/lean4:v4.35.0`)
- **Python 3.12+** with `pytest` (and `matplotlib`, `numpy` only if regenerating figures)
- **Tectonic** (or `pdflatex` / `xelatex` + `bibtex`) only if recompiling PDFs from LaTeX source
- **Optional external Lean kernels:** `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, `nanoda_bin`

## Step-by-Step Verification

```bash
# 1. Clean Lean 4.35.0 build with warnings-as-errors (--wfail)
cd lean
lake build --wfail

# 2. Reproduce verbatim 135-declaration axiom audit (confirm 0 Classical.choice, 0 sorryAx)
lake env lean VerifyAxioms.lean
cd ..

# 3. Run independent exact-arithmetic Python 100-discovery oracle
python scripts/verify_all_100.py

# 4. Run 4/4 live negative tamper gate
python scripts/test_tamper.py

# 5. Run full pytest verification suite (13/13 tests)
python -m pytest tests/test_100_discoveries.py -v

# 6. (Optional, when external kernels are installed) Run 5/5 multi-kernel audit
python scripts/run_6kernels.py

# 7. Verify SHA-256 cryptographic manifest
sha256sum -c MANIFEST.sha256
```

## Recompiling the Manuscripts

```bash
# Paper 1: Winning Fronts A01-A05 & Sharper Bounds (k=3, k=4, k>=5)
cd paper_a01_a05 && tectonic -X compile main.tex

# Paper 2: Complete 100-Discovery Compendium (N001-N100)
cd ../paper && tectonic -X compile main.tex
```

## Inspecting the historical timestamp files

- **DigiCert RFC 3161 TSA (`CHECKSUMS.sha256.tsr`):** Verify against `CHECKSUMS.sha256` with `openssl ts -verify -data CHECKSUMS.sha256 -in CHECKSUMS.sha256.tsr -CAfile ...`.
- **Bitcoin OpenTimestamps (`CHECKSUMS.sha256.ots`):** Verify or upgrade with `ots verify CHECKSUMS.sha256.ots` (submitted to 3 independent calendars: Alice, Bob, Finney).
- **Sigstore Rekor SLSA Build Provenance:** Verify GitHub Release `v1.0.0` artifacts with `gh attestation verify dist/<artifact> --owner 0thernes`.
