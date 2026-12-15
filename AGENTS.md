# Agent Operating Guide (`erdos-142-100-new-frontier-discoveries`)

- **Project status:** Preprint (not peer reviewed). **Erdős Problem #142 remains OPEN.** Never overclaim an asymptotic proof of Erdős Problem #142.
- **Canonical author:** `Alexander Stephen Donahue`, `Independent Researcher, Spokane, Washington, USA`, ORCID `0009-0006-8168-9648`.
- **Lean 4.35.0 purity invariants:** Zero Mathlib, zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `partial def`, zero `Classical.choice` (`axioms ⊆ [propext, Quot.sound]` on all 135 declarations), zero warnings under `lake build --wfail`.
- **Verification commands:** `cd lean && lake build --wfail && lake env lean VerifyAxioms.lean`, `python scripts/verify_all_100.py`, `python scripts/test_tamper.py`, `python -m pytest tests/test_100_discoveries.py -v`.
- **Build Standard v1.2.0 (`R1`–`R8`):** Informational CI only; no git hooks, branch protection, PR templates, or Dependabot; honestly report local `lean4lean.exe` nightly ABI mismatch rather than masking it.
