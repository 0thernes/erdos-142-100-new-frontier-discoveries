module

public import Frontier100.Core

@[expose] public section

/-!
# Pillar 3 (N021–N030): Sharp Reciprocal-Sum Bridges & Erdős #3 Thresholds

All 10 theorems are zero-Mathlib and 100% choice-free (`[propext, Quot.sound]`).
They establish exact integer-scaled rational identities and inequalities bridging
Erdős Problem #142 (`r_k(N)/N`) to Erdős Problem #3 (`∑_{a ∈ A} 1/a = ∞`),
quantifying the exact analytic barriers separating current $k=3, 4, \ge 5$ upper
bounds from the critical $1/(\log N \cdot \log\log N)$ threshold.
-/

namespace Frontier100.Part03

open Frontier100

section

/-- Exact second-order telescoping term helper: if `(j+1)*(j+2)*(j+3) ∣ D`, then
    `2 * (D / ((j+1)*(j+2)*(j+3))) + D / ((j+2)*(j+3)) = D / ((j+1)*(j+2))`. -/
private theorem second_order_step (j D : Nat)
    (hd : (j + 1) * (j + 2) * (j + 3) ∣ D) :
    2 * (D / ((j + 1) * (j + 2) * (j + 3))) + D / ((j + 2) * (j + 3)) =
      D / ((j + 1) * (j + 2)) := by
  rcases hd with ⟨q, rfl⟩
  have h123 : 0 < (j + 1) * (j + 2) * (j + 3) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos (j + 1))) (Nat.succ_pos (j + 2))
  have h23 : 0 < (j + 2) * (j + 3) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h12 : 0 < (j + 1) * (j + 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hq1 : ((j + 1) * (j + 2) * (j + 3) * q) / ((j + 1) * (j + 2) * (j + 3)) = q :=
    Nat.mul_div_cancel_left q h123
  have hq2 : ((j + 1) * (j + 2) * (j + 3) * q) / ((j + 2) * (j + 3)) = (j + 1) * q := by
    have hre : (j + 1) * (j + 2) * (j + 3) * q = ((j + 2) * (j + 3)) * ((j + 1) * q) := by
      rw [Nat.mul_assoc (j + 1) (j + 2) (j + 3), Nat.mul_comm (j + 1) ((j + 2) * (j + 3)),
          Nat.mul_assoc ((j + 2) * (j + 3))]
    rw [hre, Nat.mul_div_cancel_left _ h23]
  have hq3 : ((j + 1) * (j + 2) * (j + 3) * q) / ((j + 1) * (j + 2)) = (j + 3) * q := by
    have hre : (j + 1) * (j + 2) * (j + 3) * q = ((j + 1) * (j + 2)) * ((j + 3) * q) := by
      rw [Nat.mul_assoc ((j + 1) * (j + 2)) (j + 3) q]
    rw [hre, Nat.mul_div_cancel_left _ h12]
  rw [hq1, hq2, hq3, ← Nat.add_mul]
  congr 1; omega

/-- N021: Exact Second-Order Rational Telescoping Identity:
    `2 * ∑_{j=0}^{J-1} D / ((j+1)(j+2)(j+3)) + D / ((J+1)(J+2)) = D / 2`
    whenever `(j+1)(j+2)(j+3) ∣ D` for all `j < J` and `2 ∣ D`. -/
theorem n021_second_order_telescoping (J D : Nat)
    (hdiv : ∀ j, j < J → (j + 1) * (j + 2) * (j + 3) ∣ D) :
    2 * sumNat J (fun j => D / ((j + 1) * (j + 2) * (j + 3))) + D / ((J + 1) * (J + 2)) = D / 2 := by
  induction J with
  | zero =>
    simp [sumNat]
  | succ k ih =>
    have hdiv_prev : ∀ j, j < k → (j + 1) * (j + 2) * (j + 3) ∣ D :=
      fun j hj => hdiv j (Nat.lt_succ_of_lt hj)
    have hstep := second_order_step k D (hdiv k (Nat.lt_succ_self k))
    have hih := ih hdiv_prev
    rw [sumNat, Nat.mul_add, Nat.add_assoc, hstep, hih]

/-- Count of elements of `A` in the `j`-th dyadic shell `[2^j, 2^(j+1))`. -/
def dyadicCount (A : Nat → Bool) (j : Nat) : Nat :=
  sumNat (2 ^ j) (fun t => if A (2 ^ j + t) then 1 else 0)

/-- Scaled reciprocal sum of `A` restricted to `[1, 2^J)`: `∑_{a ∈ A ∩ [1, 2^J)} ⌊D/a⌋`. -/
def scaledRecipSum (J D : Nat) (A : Nat → Bool) : Nat :=
  sumNat (2 ^ J) (fun a => if 1 ≤ a && A a then D / a else 0)

private theorem scaledRecipSum_succ (k D : Nat) (A : Nat → Bool) :
    scaledRecipSum (k + 1) D A =
    scaledRecipSum k D A + sumNat (2 ^ k) (fun t => if A (2 ^ k + t) then D / (2 ^ k + t) else 0) := by
  unfold scaledRecipSum
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_two]
  rw [hpow, sumNat_add_split]
  congr 1
  refine sumNat_congr (fun t _ => ?_)
  have hpos : 1 ≤ 2 ^ k + t := Nat.le_trans (Nat.two_pow_pos k) (Nat.le_add_right _ _)
  have hge : decide (1 ≤ 2 ^ k + t) = true := decide_eq_true hpos
  simp [hge]

/-- N022: Exact Dyadic Reciprocal Upper Sandwich:
    For EVERY `J, D : Nat` and EVERY subset `A`,
    `∑_{a ∈ A ∩ [1, 2^J)} ⌊D/a⌋ ≤ ∑_{j=0}^{J-1} |A ∩ [2^j, 2^{j+1})| · ⌊D / 2^j⌋`. -/
theorem n022_dyadic_reciprocal_upper_sandwich (J D : Nat) (A : Nat → Bool) :
    scaledRecipSum J D A ≤ sumNat J (fun j => dyadicCount A j * (D / 2 ^ j)) := by
  induction J with
  | zero =>
    unfold scaledRecipSum
    simp [sumNat]
  | succ k ih =>
    rw [scaledRecipSum_succ, sumNat]
    refine Nat.add_le_add ih ?_
    unfold dyadicCount
    rw [← sumNat_mul_right]
    refine sumNat_le (fun t _ => ?_)
    cases A (2 ^ k + t)
    · simp
    · simp only [ite_true, Nat.one_mul]
      exact Nat.div_le_div_left (Nat.le_add_right (2 ^ k) t) (Nat.two_pow_pos k)

/-- N023: Exact Dyadic Reciprocal Lower Sandwich:
    For EVERY `J, D : Nat` and EVERY subset `A`,
    `∑_{j=0}^{J-1} |A ∩ [2^j, 2^{j+1})| · ⌊D / 2^{j+1}⌋ ≤ ∑_{a ∈ A ∩ [1, 2^J)} ⌊D/a⌋`. -/
theorem n023_dyadic_reciprocal_lower_sandwich (J D : Nat) (A : Nat → Bool) :
    sumNat J (fun j => dyadicCount A j * (D / 2 ^ (j + 1))) ≤ scaledRecipSum J D A := by
  induction J with
  | zero =>
    unfold scaledRecipSum
    simp [sumNat]
  | succ k ih =>
    rw [scaledRecipSum_succ, sumNat]
    refine Nat.add_le_add ih ?_
    unfold dyadicCount
    rw [← sumNat_mul_right]
    refine sumNat_le (fun t ht => ?_)
    cases A (2 ^ k + t)
    · simp
    · simp only [ite_true, Nat.one_mul]
      have hle : 2 ^ k + t ≤ 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.le_of_lt (Nat.add_lt_add_left ht (2 ^ k))
      have hpos : 0 < 2 ^ k + t := Nat.lt_of_lt_of_le (Nat.two_pow_pos k) (Nat.le_add_right _ _)
      exact Nat.div_le_div_left hle hpos

/-- First-order exact rational telescoping helper:
    `∑_{j=0}^{J-1} D / ((j+1)*(j+2)) + D / (J+1) = D` when `(j+1)*(j+2) ∣ D` for `j < J`. -/
private theorem first_order_telescoping (J D : Nat)
    (hdiv : ∀ j, j < J → (j + 1) * (j + 2) ∣ D) :
    sumNat J (fun j => D / ((j + 1) * (j + 2))) + D / (J + 1) = D := by
  induction J with
  | zero =>
    simp [sumNat]
  | succ k ih =>
    have hprev := ih (fun j hj => hdiv j (Nat.lt_succ_of_lt hj))
    rw [sumNat, Nat.add_assoc]
    have hstep : D / ((k + 1) * (k + 2)) + D / (k + 2) = D / (k + 1) := by
      rcases hdiv k (Nat.lt_succ_self k) with ⟨q, rfl⟩
      have h12 : 0 < (k + 1) * (k + 2) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos (k + 1))
      have h1 : ((k + 1) * (k + 2) * q) / ((k + 1) * (k + 2)) = q := Nat.mul_div_cancel_left q h12
      have h2 : ((k + 1) * (k + 2) * q) / (k + 2) = (k + 1) * q := by
        have hre : (k + 1) * (k + 2) * q = (k + 2) * ((k + 1) * q) := by
          rw [Nat.mul_comm (k + 1) (k + 2), Nat.mul_assoc]
        rw [hre, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
      have h3 : ((k + 1) * (k + 2) * q) / (k + 1) = (k + 2) * q := by
        rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
      rw [h1, h2, h3, Nat.add_comm, ← Nat.succ_mul]
    rw [hstep, hprev]

/-- N024: Exact $p$-Series Convergence Barrier (`p = 2`):
    `∑_{j=0}^{J-1} ⌊D / (j+1)^2⌋ + 2 · (D / (J+1)) ≤ 2 · D` whenever `(j+1)(j+2) ∣ D` for `j < J`. -/
theorem n024_pseries_convergence_barrier (J D : Nat)
    (hdiv : ∀ j, j < J → (j + 1) * (j + 2) ∣ D) :
    sumNat J (fun j => D / ((j + 1) * (j + 1))) + 2 * (D / (J + 1)) ≤ 2 * D := by
  have hterm : ∀ j, j < J → D / ((j + 1) * (j + 1)) ≤ 2 * (D / ((j + 1) * (j + 2))) := by
    intro j hj
    rcases hdiv j hj with ⟨q, rfl⟩
    have h12 : 0 < (j + 1) * (j + 2) := Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos (j + 1))
    rw [Nat.mul_div_cancel_left q h12]
    have hsq : 0 < (j + 1) * (j + 1) := Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos j)
    rw [Nat.div_le_iff_le_mul_add_pred hsq]
    have hineq : (j + 1) * (j + 2) * q ≤ ((j + 1) * (j + 1)) * (2 * q) := by
      have h1 : j + 2 ≤ 2 * (j + 1) := by omega
      calc (j + 1) * (j + 2) * q
        _ ≤ (j + 1) * (2 * (j + 1)) * q :=
          Nat.mul_le_mul_right q (Nat.mul_le_mul_left (j + 1) h1)
        _ = ((j + 1) * (j + 1)) * (2 * q) := by
          rw [Nat.mul_comm (j + 1) (2 * (j + 1)), Nat.mul_assoc 2,
              Nat.mul_comm 2 ((j + 1) * (j + 1)), Nat.mul_assoc]
    exact Nat.le_trans hineq (Nat.le_add_right _ _)
  have hsum := sumNat_le hterm
  rw [sumNat_mul_left] at hsum
  have htel := first_order_telescoping J D hdiv
  calc sumNat J (fun j => D / ((j + 1) * (j + 1))) + 2 * (D / (J + 1))
    _ ≤ 2 * sumNat J (fun j => D / ((j + 1) * (j + 2))) + 2 * (D / (J + 1)) :=
      Nat.add_le_add_right hsum _
    _ = 2 * (sumNat J (fun j => D / ((j + 1) * (j + 2))) + D / (J + 1)) := by
      rw [← Nat.mul_add]
    _ = 2 * D := by rw [htel]

/-- N025: Exact Supercritical Log-Log Condensation Convergence Bound:
    If dyadic shells in block `k` (length `2^k`) satisfy density `≤ 1 / (2^k · (k+1)(k+2))`
    (modeling `1 / (log N · (log log N)^2)`), the condensed reciprocal sum stays strictly below `D`. -/
theorem n025_loglog_supercritical_convergence (M D : Nat)
    (hdiv : ∀ k, k < M → (k + 1) * (k + 2) ∣ D) :
    sumNat M (fun k => (2 ^ k) * (D / (2 ^ k * ((k + 1) * (k + 2))))) + D / (M + 1) ≤ D := by
  have hterm : ∀ k, k < M →
      (2 ^ k) * (D / (2 ^ k * ((k + 1) * (k + 2)))) ≤ D / ((k + 1) * (k + 2)) := by
    intro k _
    rw [Nat.mul_comm (2 ^ k) ((k + 1) * (k + 2)), ← Nat.div_div_eq_div_mul, Nat.mul_comm]
    exact Nat.div_mul_le_self (D / ((k + 1) * (k + 2))) (2 ^ k)
  have hsum := sumNat_le hterm
  have htel := first_order_telescoping M D hdiv
  calc sumNat M (fun k => (2 ^ k) * (D / (2 ^ k * ((k + 1) * (k + 2))))) + D / (M + 1)
    _ ≤ sumNat M (fun k => D / ((k + 1) * (k + 2))) + D / (M + 1) :=
      Nat.add_le_add_right hsum _
    _ = D := htel

/-- N026: Exact Cauchy Dyadic Harmonic Divergence Floor:
    For EVERY `m : Nat` and `D : Nat` with `2 ^ m ∣ D`,
    `D + m * (D / 2) ≤ ∑_{k=0}^{2^m - 1} D / (k + 1)`. -/
theorem n026_harmonic_divergence_barrier (m D : Nat) (hd : 2 ^ m ∣ D) :
    D + m * (D / 2) ≤ sumNat (2 ^ m) (fun k => D / (k + 1)) := by
  induction m with
  | zero =>
    simp [sumNat]
  | succ k ih =>
    have hdk : 2 ^ k ∣ D := by
      rcases hd with ⟨q, rfl⟩
      refine ⟨2 * q, ?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hih := ih hdk
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow, sumNat_add_split]
    have hblock : D / 2 ≤ sumNat (2 ^ k) (fun t => D / (2 ^ k + t + 1)) := by
      have hterm : ∀ t, t < 2 ^ k → D / (2 ^ (k + 1)) ≤ D / (2 ^ k + t + 1) := by
        intro t ht
        refine Nat.div_le_div_left ?_ (Nat.succ_pos _)
        rw [Nat.pow_succ, Nat.mul_two]
        omega
      have hle := sumNat_le hterm
      rw [sumNat_const] at hle
      have hhalf : 2 ^ k * (D / (2 ^ (k + 1))) = D / 2 := by
        rcases hd with ⟨q, rfl⟩
        have hpos1 : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
        rw [Nat.mul_div_cancel_left q hpos1]
        have hre : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        rw [hre, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      rwa [hhalf] at hle
    have hlhs : D + (k + 1) * (D / 2) = (D + k * (D / 2)) + D / 2 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hlhs]
    exact Nat.add_le_add hih hblock

/-- Helper: strict monotonicity of `n ↦ n ^ q` for `q ≥ 1`. -/
private theorem nat_pow_le_cancel {a b q : Nat} (hq : 0 < q) (h : a ^ q ≤ b ^ q) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := Nat.lt_of_not_ge hab
    have hpow : ∀ m, b ^ (m + 1) < a ^ (m + 1) := by
      intro m
      induction m with
      | zero => simpa using hlt
      | succ r ih =>
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.mul_lt_mul_of_lt_of_le ih (Nat.le_of_lt hlt) (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hqeq : q = (q - 1) + 1 := by omega
    rw [hqeq] at h
    have := hpow (q - 1)
    omega

/-- N027: Exact Sub-Critical $1 / (\log N)^{1/q}$ Divergence Barrier (Green–Tao $k=4$ Gap):
    For every `q ≥ 2`, `L ≥ 1`, scale `D` divisible by `L`, and any positive sequence
    `u : Nat → Nat` with `u j ^ q ≤ j + 1` (modeling `(j+1)^{1/q}`),
    `L ^ (q - 1) * D ≤ ∑_{j=0}^{L^q - 1} D / u j` — diverging as `L^(q-1) → ∞`. -/
theorem n027_subcritical_green_tao_gap (q L D : Nat) (hq : 2 ≤ q) (hL : 1 ≤ L) (hLD : L ∣ D)
    (u : Nat → Nat) (hupos : ∀ j, j < L ^ q → 0 < u j) (hubd : ∀ j, j < L ^ q → u j ^ q ≤ j + 1) :
    L ^ (q - 1) * D ≤ sumNat (L ^ q) (fun j => D / u j) := by
  have hterm : ∀ j, j < L ^ q → D / L ≤ D / u j := by
    intro j hj
    have hle_pow : u j ^ q ≤ L ^ q := Nat.le_trans (hubd j hj) hj
    have hle : u j ≤ L := nat_pow_le_cancel (by omega : 0 < q) hle_pow
    exact Nat.div_le_div_left hle (hupos j hj)
  have hsum := sumNat_le hterm
  rw [sumNat_const] at hsum
  have hlhs : L ^ (q - 1) * D = L ^ q * (D / L) := by
    rcases hLD with ⟨c, rfl⟩
    rw [Nat.mul_div_cancel_left c (by omega : 0 < L)]
    have hqeq : q = (q - 1) + 1 := by omega
    conv => rhs; rw [hqeq, Nat.pow_succ]
    rw [Nat.mul_assoc]
  rwa [hlhs]

/-- N028: Exact Exponential-Beats-Quadratic Threshold (Leng–Sah–Sawhney $k \ge 5$ Double-Log Gap):
    For EVERY `m ≥ 6`, `(m + 1) ^ 2 < 2 ^ m` (sharp at `m = 5`: `6^2 = 36 > 32 = 2^5`). -/
theorem n028_lss_double_log_gap :
    (5 + 1) ^ 2 ≥ 2 ^ 5 ∧ ∀ m, 6 ≤ m → (m + 1) ^ 2 < 2 ^ m := by
  constructor
  · decide
  · intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
    induction k with
    | zero => decide
    | succ r ih =>
      have hpow : 2 ^ (r + 1 + 6) = 2 * 2 ^ (r + 6) := by
        have h1 : r + 1 + 6 = (r + 6) + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hquad : (r + 1 + 6 + 1) ^ 2 < 2 * (r + 6 + 1) ^ 2 := by
        have h1 : (r + 1 + 6 + 1) ^ 2 = (r + 7) * (r + 7) + 2 * (r + 7) + 1 := by
          have : r + 1 + 6 + 1 = (r + 7) + 1 := by omega
          rw [this, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        have h2 : 2 * (r + 6 + 1) ^ 2 = (r + 7) * (r + 7) + (r + 7) * (r + 7) := by
          have : r + 6 + 1 = r + 7 := by omega
          rw [this, Nat.pow_two, Nat.two_mul]
        rw [h1, h2]
        have hgt : 2 * (r + 7) + 1 < (r + 7) * (r + 7) := by
          have h7 : 7 ≤ r + 7 := by omega
          have hmul : 7 * (r + 7) ≤ (r + 7) * (r + 7) := Nat.mul_le_mul_right (r + 7) h7
          omega
        omega
      have ih' : (r + 6 + 1) ^ 2 < 2 ^ (r + 6) := ih (by omega)
      clear ih
      omega

/-- Exact helper: `(T + 1)^9 < 2 * T^9` for all `T ≥ 52`. -/
private theorem succ_pow9_lt_two_mul {T : Nat} (hT : 52 ≤ T) : (T + 1) ^ 9 < 2 * T ^ 9 := by
  -- Proof via exact ratio: 52 * (T + 1) ≤ 53 * T, so 52^9 * (T+1)^9 ≤ 53^9 * T^9 < 2 * 52^9 * T^9!
  have hlin : 52 * (T + 1) ≤ 53 * T := by omega
  have hpow : ∀ n : Nat, (52 * (T + 1)) ^ n ≤ (53 * T) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul ih hlin
  have h9 := hpow 9
  rw [Nat.mul_pow, Nat.mul_pow] at h9
  have hconst : 53 ^ 9 < 2 * 52 ^ 9 := by decide
  have hT9 : 0 < T ^ 9 := Nat.pow_pos (by omega : 0 < T)
  have hlt : 53 ^ 9 * T ^ 9 < (2 * 52 ^ 9) * T ^ 9 := Nat.mul_lt_mul_of_pos_right hconst hT9
  have hcomb : 52 ^ 9 * (T + 1) ^ 9 < 52 ^ 9 * (2 * T ^ 9) := by
    have hre : (2 * 52 ^ 9) * T ^ 9 = 52 ^ 9 * (2 * T ^ 9) := by
      rw [Nat.mul_comm 2 (52 ^ 9), Nat.mul_assoc]
    rw [← hre]
    exact Nat.lt_of_le_of_lt h9 hlt
  exact nat_lt_of_mul_lt_mul_left hcomb

/-- N029: Exact Kelley–Meka / Raghavan Exponent Crossover (`T^9 < 2^T`):
    `51 ^ 9 ≥ 2 ^ 51` AND `∀ T ≥ 52, T ^ 9 < 2 ^ T` (exact sharp threshold `T_0 = 52`). -/
theorem n029_kelley_meka_exponent_crossover :
    51 ^ 9 ≥ 2 ^ 51 ∧ ∀ T, 52 ≤ T → T ^ 9 < 2 ^ T := by
  constructor
  · decide
  · intro T hT
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 52 := ⟨T - 52, by omega⟩
    induction k with
    | zero => decide
    | succ r ih =>
      have hstep := succ_pow9_lt_two_mul (T := r + 52) (by omega)
      have h1 : r + 1 + 52 = (r + 52) + 1 := by omega
      rw [h1]
      have h2 : 2 ^ (r + 52 + 1) = 2 * 2 ^ (r + 52) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2]
      exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by omega))

/-- Exact non-trivial `k`-AP predicate inside `[0, N)` for a boolean subset `A`. -/
def hasKAPIn (N k : Nat) (A : Nat → Bool) : Prop :=
  ∃ a d, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ j, j < k → A (a + j * d) = true

/-- Sum of indicator counts across `r` color classes equals `N` when every `x < N` has `col x < r`. -/
private theorem color_partition_sum (r N : Nat) (col : Nat → Nat)
    (hcol : ∀ x, x < N → col x < r) :
    sumNat r (fun c => cardOn N (fun x => decide (col x = c))) = N := by
  unfold cardOn
  rw [sumNat_swap]
  have hpoint : ∀ x, x < N →
      sumNat r (fun c => if decide (col x = c) then 1 else 0) = 1 := by
    intro x hx
    have hlt := hcol x hx
    have hgen : ∀ m v, v < m → sumNat m (fun c => if decide (v = c) then 1 else 0) = 1 := by
      intro m
      induction m with
      | zero => intro v hv; omega
      | succ t ih =>
        intro v hv
        rw [sumNat]
        by_cases hvt : v = t
        · subst hvt
          have hzero : sumNat v (fun c => if decide (v = c) then 1 else 0) = 0 := by
            have h0 : sumNat v (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
            have hcongr : sumNat v (fun c => if decide (v = c) then 1 else 0) = sumNat v (fun _ => 0) :=
              sumNat_congr (fun c hc => by
                have hne : decide (v = c) = false := decide_eq_false (by omega)
                rw [hne]; rfl)
            exact Eq.trans hcongr h0
          rw [hzero]
          have heq : decide (v = v) = true := decide_eq_true rfl
          rw [heq]; rfl
        · have hvlt : v < t := by omega
          have hne : decide (v = t) = false := decide_eq_false hvt
          rw [hne, ih v hvlt]; rfl
    exact hgen r (col x) hlt
  rw [sumNat_congr hpoint, sumNat_const, Nat.mul_one]

/-- N030: Exact Van der Waerden / Erdős #142 Pigeonhole Density Coupling:
    If every `k`-AP-free subset of `[0, N)` has cardinality `≤ B`, and `r * B < N`, then
    EVERY `r`-coloring of `[0, N)` contains a monochromatic non-trivial `k`-AP (`W(k, r) ≤ N`). -/
theorem n030_vdw_density_coupling (r k N B : Nat) (hk : 2 ≤ k)
    (hrk : ∀ A : Nat → Bool, ¬ hasKAPIn N k A → cardOn N A ≤ B)
    (hden : r * B < N)
    (col : Nat → Nat) (hcol : ∀ x, x < N → col x < r) :
    ∃ c, c < r ∧ hasKAPIn N k (fun x => decide (col x = c)) := by
  have hsum := color_partition_sum r N col hcol
  let rec findBig (m : Nat) (hm : m ≤ r)
      (hgt : m * B < sumNat m (fun c => cardOn N (fun x => decide (col x = c)))) :
      { c : Nat // c < m ∧ B < cardOn N (fun x => decide (col x = c)) } :=
    match m, hm, hgt with
    | 0, _, hgt => by simp [sumNat] at hgt
    | t + 1, hm, hgt =>
      if hlast : B < cardOn N (fun x => decide (col x = t)) then
        ⟨t, Nat.lt_succ_self t, hlast⟩
      else
        have hprev_gt : t * B < sumNat t (fun c => cardOn N (fun x => decide (col x = c))) := by
          rw [sumNat] at hgt
          have hmul : (t + 1) * B = t * B + B := by rw [Nat.add_mul, Nat.one_mul]
          rw [hmul] at hgt
          omega
        let ⟨c, hc, hcb⟩ := findBig t (Nat.le_of_succ_le hm) hprev_gt
        ⟨c, Nat.lt_succ_of_lt hc, hcb⟩
  have hgt_r : r * B < sumNat r (fun c => cardOn N (fun x => decide (col x = c))) := by
    rw [hsum]; exact hden
  let ⟨c, hcr, hcb⟩ := findBig r (Nat.le_refl r) hgt_r
  refine ⟨c, hcr, ?_⟩
  let checkKAP : Bool :=
    (List.range N).any (fun a =>
      (List.range N).any (fun d =>
        decide (0 < d ∧ a + (k - 1) * d < N) &&
        (List.range k).all (fun j => decide (col (a + j * d) = c))))
  cases hchk : checkKAP
  · exfalso
    have hno : ¬ hasKAPIn N k (fun x => decide (col x = c)) := by
      intro ⟨a, d, hd, hlt, hall⟩
      have haN : a < N := by omega
      have hdN : d < N := by
        have hk2 : 1 ≤ k - 1 := by omega
        have hdle : d ≤ (k - 1) * d := Nat.le_trans (by omega : d ≤ 1 * d) (Nat.mul_le_mul_right d hk2)
        omega
      have htrue : checkKAP = true := by
        dsimp only [checkKAP]
        rw [List.any_eq_true]
        refine ⟨a, List.mem_range.mpr haN, ?_⟩
        rw [List.any_eq_true]
        refine ⟨d, List.mem_range.mpr hdN, ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hd, hlt⟩, ?_⟩
        rw [List.all_eq_true]
        intro j hj
        exact hall j (List.mem_range.mp hj)
      rw [htrue] at hchk
      exact Bool.false_ne_true hchk.symm
    have hle := hrk (fun x => decide (col x = c)) hno
    omega
  · dsimp only [checkKAP] at hchk
    rw [List.any_eq_true] at hchk
    rcases hchk with ⟨a, _, hchk2⟩
    rw [List.any_eq_true] at hchk2
    rcases hchk2 with ⟨d, _, hchk3⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk3
    rcases hchk3 with ⟨⟨hd, hlt⟩, hall⟩
    exact ⟨a, d, hd, hlt, fun j hj => hall j (List.mem_range.mpr hj)⟩

end
end Frontier100.Part03
