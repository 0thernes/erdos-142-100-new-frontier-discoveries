# Security & Proof-Soundness Policy

## Threat Model for Formal Proofs

This repository defends against six canonical formalization failure vectors:
1. **`sorry` / `admit` smuggling:** Blocked by `lake build --wfail`, static tests, and `nanoda_bin` hard-error checking.
2. **Custom `axiom` smuggling:** Blocked by verbatim `#print axioms` audit (`data/verify_axioms_output.txt`) and `nanoda_bin` (`permitted_axioms = ["propext", "Quot.sound"]`).
3. **`Classical.choice` leakage:** Strictly rejected across all 135 declarations.
4. **Compiler-trust escalation (`native_decide`, `implemented_by`, `unsafe`):** Strictly banned and actively tested in `scripts/test_tamper.py` Probe 3.
5. **Statement drift / vacuous specifications:** Isolated inside compact `lean/Challenge.lean` (222 lines), constructively exercised by `lean/NonVacuity.lean` (`nv01`–`nv20`), bounded sharply by `lean/AdversarialTests.lean` (`at01`–`at15`), and tested in Probe 4.
6. **Artifact tampering after release:** Mitigated by `CHECKSUMS.sha256`, DigiCert RFC 3161 TSA (`CHECKSUMS.sha256.tsr`), 3-Calendar Bitcoin OpenTimestamps (`CHECKSUMS.sha256.ots`), and GitHub Actions Sigstore Rekor SLSA Build Provenance.

## Reporting Issues

Report mathematical counterexamples, formalization fidelity concerns, or security findings to `0_0@0thernes.art`.
