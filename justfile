# Build & verification recipes for erdos-142-100-new-frontier-discoveries

default: verify

lean-build:
    cd lean && lake build --wfail

axioms:
    cd lean && lake env lean VerifyAxioms.lean

oracle:
    python scripts/verify_all_100.py

tamper:
    python scripts/test_tamper.py

test:
    python -m pytest tests/test_100_discoveries.py -v

kernels:
    python scripts/run_6kernels.py

figures:
    python scripts/generate_figures.py

papers:
    cd paper_a01_a05 && tectonic -X compile main.tex
    cd paper && tectonic -X compile main.tex

verify: lean-build axioms oracle tamper test
