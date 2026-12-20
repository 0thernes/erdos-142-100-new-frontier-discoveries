# Replication & Independent Verification Guide

## Archive comparison

On 2026-12-20 the two archive records below listed 1.0.0. The ZIP filenames name different tags. Both tags resolve to [27abec2c0c67f3e5169dbda7a3876cbdab664cc8](https://github.com/0thernes/erdos-142-100-new-frontier-discoveries/tree/27abec2c0c67f3e5169dbda7a3876cbdab664cc8). Each ZIP contains the same 78 file paths and file contents as that commit after removing its wrapper directory. The ZIP bytes differ. Both ZIP comments contain the full commit ID.

| DOI | Tag in ZIP name | SHA-256 of the downloaded ZIP |
|---|---|---|
| [10.5281/zenodo.25266879](https://doi.org/10.5281/zenodo.25266879) | [v1.1.0](https://github.com/0thernes/erdos-142-100-new-frontier-discoveries/releases/tag/v1.1.0) | 96d8bfb644995b66378e0154f44ce6a69d0a50c150c895149f218351189e0bd6 |
| [10.5281/zenodo.25266986](https://doi.org/10.5281/zenodo.25266986) | [v1.0.1](https://github.com/0thernes/erdos-142-100-new-frontier-discoveries/releases/tag/v1.0.1) | 6db7c9602a614943512e437917c2e71adffde5e2c59e0534f0a90cf5ebf1b968 |

Inside each ZIP the VERSION file and citation say 1.1.0. The old .zenodo.json says 1.0.0. [Zenodo gives the latter file precedence](https://help.zenodo.org/docs/vcs/describe-software/zenodo-json/). Main corrects the template for the cited source edition. Both existing deposits retain their own metadata. This comparison says nothing about a future release.

To reproduce the check, download each record's ZIP. Run sha256sum on it and compare the table. Use the following commands in a checkout containing both tags. Set ZIP to the path of one downloaded archive. The Python check rejects missing, duplicate or modified files and unexpected paths. It reads the ZIP without extracting it.

~~~sh
git rev-parse 'v1.1.0^{commit}' 'v1.0.1^{commit}'
python3 - "$ZIP" <<'PY'
import subprocess, sys, zipfile
revision = "27abec2c0c67f3e5169dbda7a3876cbdab664cc8"
def git(*args):
    return subprocess.check_output(["git", *args])
with zipfile.ZipFile(sys.argv[1]) as z:
    if z.comment != revision.encode():
        raise SystemExit("Unexpected archive comment")
    paths = git("ls-tree", "-rz", "--name-only", revision).decode().rstrip("\0").split("\0")
    prefix = z.namelist()[0].split("/")[0] + "/"
    expected = {prefix + p for p in paths}
    names = [s for s in z.namelist() if not s.endswith("/")]
    if len(names) != len(expected) or set(names) != expected:
        raise SystemExit("Archive path mismatch")
    for p in paths:
        if z.read(prefix + p) != git("show", revision + ":" + p):
            raise SystemExit("Archive bytes differ for " + p)
    print("Matched", len(paths), "files")
PY
~~~

## Verification on main

Run these commands from the repository root with Git, Python 3.11 or later and the pinned Lean toolchain.

~~~sh
(cd lean && lake build --wfail)
python3 -B -O scripts/check_edition.py
~~~

The script checks tracked Git bytes against MANIFEST.sha256, the edition fields, the 135 reports requested by VerifyAxioms and 6 additional comparator targets. It requires the reviewed declaration names in order and accepts only propext and Quot.sound. The sandboxed comparator has the separate task of checking the challenge statements against the solutions. Neither test assesses originality or the interpretation in the paper. A checksum alone cannot authenticate the author.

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

## Order of operations

Check the manifest first. Use a separate disposable checkout for regeneration. The oracle and tamper scripts write tracked JSON reports, so an inventory mismatch after regeneration can reflect new run data. Begin each command block at the repository root. Record unavailable or incompatible tools separately. Multiple execution modes can share an implementation or an export.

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

# 6. (Optional, when external kernels are installed) Run the optional checkers
python scripts/run_6kernels.py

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
