# Contributing

Contributions that strengthen finite bounds, sharpen proofs, extend independent kernel checks (such as a Release `v4.35.0` `lean4lean` build), or identify statement-fidelity improvements are welcome.

All Lean contributions must preserve:
- Zero external dependencies (zero Mathlib) on pinned `leanprover/lean4:v4.35.0`
- Zero warnings under `lake build --wfail`
- Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `partial def`, and strictly `axioms ⊆ [propext, Quot.sound]` (zero `Classical.choice`)
- Passing `scripts/verify_all_100.py`, `scripts/test_tamper.py`, and `pytest tests/test_100_discoveries.py -v`
