# Changelog

## Unreleased verification and citation correction

The citation now identifies the [v1.1.0 source commit](https://github.com/0thernes/erdos-142-100-new-frontier-discoveries/tree/27abec2c0c67f3e5169dbda7a3876cbdab664cc8). The template follows that edition. [Replication notes](REPLICATION.md#archive-comparison) distinguish the two deposited ZIPs from the labels assigned by the registry. The original timestamp files remain unchanged. CI checks the current manifest and enforces the dependency policy on 141 named declarations. The manuscripts and proof sources are unchanged.

All notable changes to this research repository are documented in this file.

## [1.0.0] - 2026-12-15

### Added
- **100 Brand-New Zero-Mathlib, Zero-`Classical.choice` Lean 4.35.0 Theorems (`N001`–`N100`)** organized across 10 modular pillars (`Frontier100.Part01`–`Part10`), plus `Challenge.lean` (222 lines), `Solution.lean`, `NonVacuity.lean` (`nv01`–`nv20`), `AdversarialTests.lean` (`at01`–`at15`), and `VerifyAxioms.lean` (135/135 strictly `⊆ [propext, Quot.sound]`).
- **5/5 ABI-Compatible Independent Lean 4.35.0 Kernel Audit** (`data/six_kernel_audit.json`), **4/4 Live Negative Tamper Gate** (`data/tamper_test_result.json`), **100/100 Exact-Arithmetic Python Oracle** (`data/frontier100_oracle_results.json`), and **13/13 `pytest` Suite** (`tests/test_100_discoveries.py`).
- **Two Zero-Warning AMS-LaTeX Manuscripts & Clean-Room arXiv Tarballs:**
  - `dist/Donahue_2026_Erdos142_A01_A05_Winning_Fronts_Bounds.pdf` (8 pages) + `dist/arxiv_a01_a05_submission.tar.gz`
  - `dist/Donahue_2026_Erdos142_100_New_Frontier_Discoveries.pdf` (9 pages) + `dist/arxiv_100_discoveries_submission.tar.gz`
- **4 Visually Inspected 300-DPI Figures** (`paper/figures/` & `paper_a01_a05/figures/`).
- **Cryptographic Provenance:** `CHECKSUMS.sha256`, DigiCert RFC 3161 TSA (`CHECKSUMS.sha256.tsr`), 3-Calendar Bitcoin OpenTimestamps (`CHECKSUMS.sha256.ots`), and GitHub Actions Sigstore Rekor SLSA Build Provenance.
