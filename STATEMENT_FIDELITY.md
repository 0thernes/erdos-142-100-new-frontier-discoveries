# Statement Fidelity Audit (`lean/Challenge.lean` vs. Manuscripts)

To eliminate formalization loopholes (division-by-zero junk values, empty-set trivialities, weakened hypotheses, or drifted theorem signatures), all 100 theorem statements (`N001_Spec`–`N100_Spec`) are isolated inside the compact specification file `lean/Challenge.lean` (**222 lines, 24.6 KiB**, well within the Palomar auditability ceiling of 1,000 lines / 100 KiB), and `lean/Solution.lean` explicitly proves `theorem N001 : Challenge.N001_Spec` through `theorem N100 : Challenge.N100_Spec`.

## Fidelity Guarantees Checked

1. **Integer & Natural-Number Exactness (No Division-by-Zero / Truncation Traps):**
   - Divisibility hypotheses are explicitly stated wherever exact division appears (e.g., `N021`, `N026`, `N027`, `N095`), or identities are cleared of denominators into exact polynomial/integer form (`N002`, `N007`, `N017`, `N040`, `N045`, `N046`, `N049`, `N059`).
   - Coprimality preconditions (`Nat.gcd 2 N = 1`, `Nat.gcd 3 N = 1`, `Nat.gcd N1 N2 = 1`) are explicitly required and verified sharp by counterexamples (`at02`, `at15`).
2. **Faithful `k`-AP-Freeness & Cardinality Definitions:**
   - `hasKAPIn N k A` requires `∃ a d, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ j < k, A (a + j * d) = true` — strictly ruling out trivial `d = 0` progressions and out-of-range indices.
   - `cardOn N A` sums `(if A x then 1 else 0)` over `x < N`, identically matching $|A \cap \{0,\dots,N-1\}|$.
3. **Exact Sharp Cutoffs Matched 1-to-1:**
   - `N001` (`T ≥ 1`) ↔ `at01` (fails at `T = 0`).
   - `N028` (`m ≥ 6`) ↔ `at04` (fails at `m = 5`).
   - `N029` (`T ≥ 52`) ↔ `at05` (fails at `T = 51`).
   - `N045` ($k=4$ width-4 annulus) ↔ `at07` (width 5 fails via `Q = [9,5,5,9]`).
   - `N046` ($k=5$ width-8 annulus) ↔ `at08` (width 9 fails via `Q = [16,10,8,10,16]`).
   - `N053` ($r_3(19) \le 8$) ↔ `nv13` & `at10` (8-element witness proves $r_3(19) = 8$).
   - `N072` (`3 * trinomM3 4 = 45 < 81`) ↔ `at11` (`3 * trinomM3 3 = 30 ≥ 27`).
   - `N082` (QR mod 5 sharp at `N = 25`) ↔ `nv19` & `at13` (breaks at `N = 26`).
4. **Constructive Non-Vacuity Across All 10 Pillars:** `lean/NonVacuity.lean` instantiates concrete nontrivial witnesses `nv01`–`nv20` verifying satisfiability of every major theorem's hypotheses.
