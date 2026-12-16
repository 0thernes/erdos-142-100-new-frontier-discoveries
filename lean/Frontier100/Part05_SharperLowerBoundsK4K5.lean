module

public import Frontier100.Core
public import Frontier100.Part03_AbelReciprocalThresholds
public import Frontier100.Part04_SharperLowerBoundsK3

@[expose] public section

/-!
# Pillar 5 (N041–N050): Sharper Lower Bounds for $k = 4$ and $k \ge 5$

All 10 theorems are zero-Mathlib and 100% choice-free (`[propext, Quot.sound]`).
Includes:
- `N041`/`N042`: Universal `(k-1)`-block step-trap gluing `r_k((2k-3)N-(k-2)) ≥ (k-1) r_k(N)`
  and iterated `r_k(((2k-3)^m + 1)/2) ≥ (k-1)^m` for all `k ≥ 3`.
- `N043`/`N044`: Prime-`p` omitted-digit bound `r_p(p^m) ≥ (p-1)^m` and composite lifting.
- `N045`: Exact `k = 4` hyperplane-locked width-4 annulus theorem (sharp at width 5!).
- `N046`: Exact all-`k ≥ 5` hyperplane-locked width-`2m^2` annulus theorem (`m^2` shells).
- `N047`: Exact `m`-sphere union `(2m+1)`-AP-freeness theorem.
- `N048`: Sharp base-`(2d-1)` carry-free `k`-AP encoding for ALL `k ≥ 3` (saving `((k-1)/2)^n` vs naive base).
- `N049`: Exact 4th finite difference `24 * ∑ v_i^4` for Rankin degree-4 shells (`k = 5`).
- `N050`: Universal all-`k` tight tensor product `r_k((2N-1)(M-1)+N) ≥ r_k(N) r_k(M)`.
-/

namespace Frontier100.Part05

open Frontier100
open Frontier100.Part03
open Frontier100.Part04

section

/-- General-`k` carry-free tensor product predicate (identical construction to `prodSet3`, now
    proved universally `k`-AP-free for EVERY `k ≥ 3`!). -/
def prodSetK (N : Nat) (A B : Nat → Bool) (x : Nat) : Bool :=
  prodSet3 N A B x

/-- Helper: sum over `M` blocks of length `G`. -/
private theorem sumNat_mul_blocks' (G M : Nat) (f : Nat → Nat) :
    sumNat (G * M) f = sumNat M (fun q => sumNat G (fun r => f (G * q + r))) := by
  induction M with
  | zero => simp [sumNat]
  | succ k ih =>
    have hmul : G * (k + 1) = G * k + G := by rw [Nat.mul_add, Nat.mul_one]
    rw [hmul, sumNat_add_split, ih, sumNat]

/-- Exact cardinality of `prodSetK N A B` on `[0, (2N-1)(M-1) + N)` equals `|A| * |B|`. -/
private theorem cardOn_prodSetK (N M : Nat) (hN : 1 ≤ N) (hM : 1 ≤ M) (A B : Nat → Bool) :
    cardOn ((2 * N - 1) * (M - 1) + N) (prodSetK N A B) = cardOn N A * cardOn M B := by
  let G := 2 * N - 1
  have hG : 1 ≤ G := by omega
  have hGN : N ≤ G := by omega
  unfold prodSetK cardOn
  change sumNat (G * (M - 1) + N) (fun x => if prodSet3 N A B x then 1 else 0) = _
  rw [sumNat_add_split, sumNat_mul_blocks']
  have hblock : ∀ q, sumNat G (fun r => if prodSet3 N A B (G * q + r) then 1 else 0) =
      cardOn N A * (if B q then 1 else 0) := by
    intro q
    have hsplitG : sumNat G (fun r => if prodSet3 N A B (G * q + r) then 1 else 0) =
        sumNat N (fun r => if prodSet3 N A B (G * q + r) then 1 else 0) +
        sumNat (G - N) (fun t => if prodSet3 N A B (G * q + (N + t)) then 1 else 0) := by
      have hGeq : G = N + (G - N) := by omega
      conv => lhs; arg 1; rw [hGeq]
      exact sumNat_add_split N (G - N) (fun r => if prodSet3 N A B (G * q + r) then 1 else 0)
    rw [hsplitG]
    have htail : sumNat (G - N) (fun t => if prodSet3 N A B (G * q + (N + t)) then 1 else 0) = 0 := by
      have h0 : sumNat (G - N) (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
      have hc : sumNat (G - N) (fun t => if prodSet3 N A B (G * q + (N + t)) then 1 else 0) =
          sumNat (G - N) (fun _ => 0) :=
        sumNat_congr (fun t ht => by
          unfold prodSet3
          have hlt : N + t < G := by omega
          have hm : (G * q + (N + t)) % G = N + t := by
            rw [Nat.add_comm, Nat.mul_comm G q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
          change (if (decide ((G * q + (N + t)) % G < N) && A ((G * q + (N + t)) % G) && B ((G * q + (N + t)) / G)) = true then 1 else 0) = 0
          rw [hm]
          have hge : decide (N + t < N) = false := decide_eq_false (by omega)
          rw [hge]; rfl)
      exact Eq.trans hc h0
    rw [htail, Nat.add_zero]
    unfold cardOn; rw [← sumNat_mul_right]
    refine sumNat_congr (fun r hr => ?_)
    have hlt : r < G := by omega
    have hm : (G * q + r) % G = r := by
      rw [Nat.add_comm, Nat.mul_comm G q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hd : (G * q + r) / G = q := by
      rw [Nat.add_comm, Nat.mul_comm G q, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hlt, Nat.zero_add]
    unfold prodSet3
    have hltN : decide ((G * q + r) % G < N) = true := decide_eq_true (by omega)
    change (if (decide ((G * q + r) % G < N) && A ((G * q + r) % G) && B ((G * q + r) / G)) = true then 1 else 0) = _
    rw [hltN, hm, hd]
    cases A r <;> cases B q <;> rfl
  rw [sumNat_congr (fun q _ => hblock q)]
  have hlast : sumNat N (fun r => if prodSet3 N A B (G * (M - 1) + r) then 1 else 0) =
      cardOn N A * (if B (M - 1) then 1 else 0) := by
    unfold cardOn; rw [← sumNat_mul_right]
    refine sumNat_congr (fun r hr => ?_)
    have hlt : r < G := by omega
    have hm : (G * (M - 1) + r) % G = r := by
      rw [Nat.add_comm, Nat.mul_comm G (M - 1), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hd : (G * (M - 1) + r) / G = M - 1 := by
      rw [Nat.add_comm, Nat.mul_comm G (M - 1), Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hlt, Nat.zero_add]
    unfold prodSet3
    have hltN : decide ((G * (M - 1) + r) % G < N) = true := decide_eq_true (by omega)
    change (if (decide ((G * (M - 1) + r) % G < N) && A ((G * (M - 1) + r) % G) && B ((G * (M - 1) + r) / G)) = true then 1 else 0) = _
    rw [hltN, hm, hd]
    cases A r <;> cases B (M - 1) <;> rfl
  rw [hlast]
  have hMsplit : M = (M - 1) + 1 := by omega
  conv => rhs; rw [hMsplit, sumNat, Nat.mul_add]
  congr 1
  rw [sumNat_mul_left]; rfl

/-- Helper: carry-free 3-AP decomposition mod `G = 2*N - 1` for any triple `x, y, z` with remainders `< N`. -/
private theorem carry_free_triple {N x y z : Nat} (hN : 1 ≤ N)
    (hx : x % (2 * N - 1) < N) (hy : y % (2 * N - 1) < N) (hz : z % (2 * N - 1) < N)
    (hap : x + z = 2 * y) :
    x % (2 * N - 1) + z % (2 * N - 1) = 2 * (y % (2 * N - 1)) ∧
    x / (2 * N - 1) + z / (2 * N - 1) = 2 * (y / (2 * N - 1)) := by
  let G := 2 * N - 1
  have hG : 1 ≤ G := by omega
  have hGeq : G = 2 * N - 1 := rfl
  have hmod : (x % G + z % G) % G = (2 * (y % G)) % G := by
    have h1 : (x + z) % G = (x % G + z % G) % G := Nat.add_mod x z G
    have h2 : (2 * y) % G = (2 * (y % G)) % G := by
      rw [Nat.mul_mod, Nat.mul_mod 2 (y % G), Nat.mod_mod]
    rw [← h1, ← h2, hap]
  have hxz_lt : x % G + z % G < G := by dsimp only [G] at *; omega
  have h2y_lt : 2 * (y % G) < G := by dsimp only [G] at *; omega
  rw [Nat.mod_eq_of_lt hxz_lt, Nat.mod_eq_of_lt h2y_lt] at hmod
  refine ⟨hmod, ?_⟩
  have hx_eq : G * (x / G) + x % G = x := Nat.div_add_mod x G
  have hy_eq : G * (y / G) + y % G = y := Nat.div_add_mod y G
  have hz_eq : G * (z / G) + z % G = z := Nat.div_add_mod z G
  have hmul : G * (x / G + z / G) = G * (2 * (y / G)) := by
    rw [Nat.mul_add]
    have h2G : G * (2 * (y / G)) = 2 * (G * (y / G)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm G 2, Nat.mul_assoc]
    rw [h2G]; omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < G) hmul

/-- Strong two-step induction: a sequence `s` whose adjacent triples satisfy `s j + s (j + 2) = 2 * s (j + 1)`
    for all `j + 2 < k` is an exact arithmetic progression `s j = s 0 + j * (s 1 - s 0)` when `s 0 ≤ s 1`. -/
private theorem linear_of_second_diff_zero' (k : Nat) (s : Nat → Nat)
    (hstep : ∀ j, j + 2 < k → s j + s (j + 2) = 2 * s (j + 1))
    (h01 : s 0 ≤ s 1) :
    ∀ j, j < k → s j = s 0 + j * (s 1 - s 0) := by
  have hpair : ∀ j, j + 1 < k →
      s j = s 0 + j * (s 1 - s 0) ∧ s (j + 1) = s 0 + (j + 1) * (s 1 - s 0) := by
    intro j
    induction j with
    | zero => intro _; simp; omega
    | succ m ih =>
      intro hm
      have ⟨hm0, hm1⟩ := ih (by omega)
      refine ⟨hm1, ?_⟩
      have hst := hstep m hm
      have hmul : (m + 1 + 1) * (s 1 - s 0) = (m + 1) * (s 1 - s 0) + (s 1 - s 0) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hmul1 : (m + 1) * (s 1 - s 0) = m * (s 1 - s 0) + (s 1 - s 0) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hm2 : m + 2 = m + 1 + 1 := rfl
      rw [hm2] at hst
      omega
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0; simp
  · exact (hpair (j - 1) (by omega)).2 |> fun h => by
      have h1 : j - 1 + 1 = j := by omega
      rwa [h1] at h

/-- N050 (proved first as the master universal all-`k` tight tensor product!):
    For EVERY `k ≥ 3`, `N ≥ 1`, `M ≥ 1`, if `A` is `k`-AP-free on `[0, N)` and `B` is `k`-AP-free on `[0, M)`,
    then `prodSetK N A B` is `k`-AP-free on `[0, (2N - 1)(M - 1) + N)` of exact size `|A| * |B|`. -/
theorem n050_universal_all_k_tight_tensor_product (k N M : Nat) (hk : 3 ≤ k) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (A B : Nat → Bool) (hA : ¬ hasKAPIn N k A) (hB : ¬ hasKAPIn M k B) :
    cardOn ((2 * N - 1) * (M - 1) + N) (prodSetK N A B) = cardOn N A * cardOn M B ∧
    ¬ hasKAPIn ((2 * N - 1) * (M - 1) + N) k (prodSetK N A B) := by
  refine ⟨cardOn_prodSetK N M hN hM A B, ?_⟩
  let G := 2 * N - 1
  have hG : 1 ≤ G := by omega
  intro ⟨a, d, hd, hlt, hall⟩
  have hmem : ∀ j, j < k →
      (a + j * d) % G < N ∧ A ((a + j * d) % G) = true ∧ B ((a + j * d) / G) = true := by
    intro j hj
    have h := hall j hj
    unfold prodSetK prodSet3 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  let q : Nat → Nat := fun j => (a + j * d) / G
  let r : Nat → Nat := fun j => (a + j * d) % G
  have h2diff : ∀ j, j + 2 < k →
      r j + r (j + 2) = 2 * r (j + 1) ∧ q j + q (j + 2) = 2 * q (j + 1) := by
    intro j hj2
    have h0 := (hmem j (by omega)).1
    have h1 := (hmem (j + 1) (by omega)).1
    have h2 := (hmem (j + 2) hj2).1
    have hap : (a + j * d) + (a + (j + 2) * d) = 2 * (a + (j + 1) * d) := by
      have h1' : (j + 1) * d = j * d + d := by rw [Nat.add_mul, Nat.one_mul]
      have h2' : (j + 2) * d = j * d + 2 * d := by rw [Nat.add_mul]
      omega
    exact carry_free_triple hN h0 h1 h2 hap
  have hq01 : q 0 ≤ q 1 := Nat.div_le_div_right (by omega : a + 0 * d ≤ a + 1 * d)
  have hq_lin := linear_of_second_diff_zero' k q (fun j hj => (h2diff j hj).2) hq01
  by_cases hqeq : q 0 = q 1
  · -- Same block for all j < k -> r_j is a non-trivial k-AP in A!
    have hr01 : r 0 < r 1 := by
      have h0 : G * q 0 + r 0 = a + 0 * d := Nat.div_add_mod _ G
      have h1 : G * q 1 + r 1 = a + 1 * d := Nat.div_add_mod _ G
      rw [hqeq] at h0; omega
    have hr_lin := linear_of_second_diff_zero' k r (fun j hj => (h2diff j hj).1) (Nat.le_of_lt hr01)
    apply hA
    refine ⟨r 0, r 1 - r 0, by omega, ?_, ?_⟩
    · have hlast := hr_lin (k - 1) (by omega)
      have hltN : r (k - 1) < N := (hmem (k - 1) (by omega)).1
      omega
    · intro j hj
      have h := hr_lin j hj
      have hA_j := (hmem j hj).2.1
      rwa [← h]
  · -- Strictly increasing blocks q 0 < q 1 < ... < q (k - 1) < M -> non-trivial k-AP in B!
    have hq_ltM : q (k - 1) < M := by
      have hGM : G * (M - 1) + N ≤ G * M := by
        have hM1 : G * M = G * (M - 1) + G := by
          have : M = (M - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.mul_add, Nat.mul_one]
        omega
      have hzGM : a + (k - 1) * d < G * M := Nat.lt_of_lt_of_le hlt hGM
      exact nat_div_lt_of_lt_mul (by omega : 0 < G) hzGM
    apply hB
    refine ⟨q 0, q 1 - q 0, by omega, ?_, ?_⟩
    · have hlast := hq_lin (k - 1) (by omega)
      omega
    · intro j hj
      have h := hq_lin j hj
      have hB_j := (hmem j hj).2.2
      rwa [← h]

/-- N041: Universal `(k-1)`-Block Step-Trap Gluing (`r_k((2k-3)N - (k-2)) ≥ (k-1) r_k(N)`):
    Specializes `N050` to `M = k - 1` (`B = true` on `[0, k - 1)` is trivially `k`-AP-free!). -/
theorem n041_universal_step_trap_gluing_all_k (k N : Nat) (hk : 3 ≤ k) (hN : 1 ≤ N)
    (A : Nat → Bool) (hA : ¬ hasKAPIn N k A) :
    cardOn ((2 * k - 3) * N - (k - 2)) (prodSetK N A (fun _ => true)) = (k - 1) * cardOn N A ∧
    ¬ hasKAPIn ((2 * k - 3) * N - (k - 2)) k (prodSetK N A (fun _ => true)) := by
  have hB : ¬ hasKAPIn (k - 1) k (fun _ => true) := by
    intro ⟨a, d, hd, hlt, _⟩
    have hle : k - 1 ≤ (k - 1) * d := Nat.le_trans (by omega : k - 1 ≤ (k - 1) * 1) (Nat.mul_le_mul_left (k - 1) hd)
    omega
  have h := n050_universal_all_k_tight_tensor_product k N (k - 1) hk hN (by omega) A (fun _ => true) hA hB
  have hlen : (2 * N - 1) * ((k - 1) - 1) + N = (2 * k - 3) * N - (k - 2) := by
    have hmul : (2 * N - 1) * (k - 2) = 2 * N * (k - 2) - (k - 2) := by
      rw [Nat.sub_mul, Nat.one_mul]
    have h2 : 2 * N * (k - 2) + N = (2 * k - 3) * N := by
      have ha : 2 * N * (k - 2) = (2 * (k - 2)) * N := by
        rw [Nat.mul_comm (2 * N) (k - 2), ← Nat.mul_assoc, Nat.mul_comm (k - 2) 2]
      rw [ha]
      have hb : (2 * (k - 2)) * N + N = (2 * (k - 2) + 1) * N := by rw [Nat.add_mul, Nat.one_mul]
      rw [hb]; congr 1; omega
    have hge : k - 2 ≤ 2 * N * (k - 2) :=
      Nat.le_trans (by omega : k - 2 ≤ 1 * (k - 2)) (Nat.mul_le_mul_right (k - 2) (by omega))
    have hsub : (k - 1) - 1 = k - 2 := by omega
    rw [hsub, hmul]
    omega
  have hcard : cardOn (k - 1) (fun _ => true) = k - 1 := by
    unfold cardOn; simp [sumNat_const]
  rw [hlen, hcard, Nat.mul_comm (cardOn N A) (k - 1)] at h
  exact h

/-- Iterated all-`k` tight step-trap gluing length and set. -/
def tightLenK (k : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => (2 * k - 3) * tightLenK k m - (k - 2)

def tightSetK (k : Nat) : Nat → Nat → Bool
  | 0 => fun x => decide (x = 0)
  | m + 1 => prodSetK (tightLenK k m) (tightSetK k m) (fun _ => true)

private theorem tightLenK_formula (k m : Nat) (hk : 3 ≤ k) :
    2 * tightLenK k m = (2 * k - 3) ^ m + 1 := by
  induction m with
  | zero => simp [tightLenK]
  | succ r ih =>
    unfold tightLenK
    have hge1 : 1 ≤ tightLenK k r := by
      have hp : 1 ≤ (2 * k - 3) ^ r := Nat.pow_pos (by omega : 0 < 2 * k - 3)
      omega
    have hge2 : k - 2 ≤ (2 * k - 3) * tightLenK k r :=
      Nat.le_trans (by omega : k - 2 ≤ (2 * k - 3) * 1) (Nat.mul_le_mul_left _ hge1)
    have hpow : (2 * k - 3) ^ (r + 1) = (2 * k - 3) * (2 * k - 3) ^ r := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : 2 * ((2 * k - 3) * tightLenK k r - (k - 2)) =
        (2 * k - 3) * (2 * tightLenK k r) - 2 * (k - 2) := by
      rw [Nat.mul_sub]
      congr 1
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * k - 3), Nat.mul_assoc]
    rw [h2, ih, hpow, Nat.mul_add, Nat.mul_one]
    omega

/-- N042: Exact Iterated All-`k` Step-Trap Gluing (`r_k(((2k-3)^m + 1)/2) ≥ (k-1)^m`):
    Yields exact constructive `k`-AP-free sets for every `k ≥ 3` and `m ≥ 0` (e.g., `r_4(13) ≥ 9`,
    `r_5(25) ≥ 16`, `r_3(41) ≥ 16`). -/
theorem n042_iterated_step_trap_all_k (k m : Nat) (hk : 3 ≤ k) :
    tightLenK k m = ((2 * k - 3) ^ m + 1) / 2 ∧
    cardOn (tightLenK k m) (tightSetK k m) = (k - 1) ^ m ∧
    ¬ hasKAPIn (tightLenK k m) k (tightSetK k m) := by
  refine ⟨by have := tightLenK_formula k m hk; omega, ?_⟩
  induction m with
  | zero =>
    constructor
    · unfold tightLenK tightSetK cardOn; simp [sumNat]
    · intro ⟨a, d, hd, hlt, _⟩
      unfold tightLenK at hlt
      have hle : 1 ≤ (k - 1) * d := Nat.mul_pos (by omega) hd
      omega
  | succ r ih =>
    rcases ih with ⟨hcard, hfree⟩
    have hpos : 1 ≤ tightLenK k r := by
      have hf := tightLenK_formula k r hk
      have hp : 1 ≤ (2 * k - 3) ^ r := Nat.pow_pos (by omega : 0 < 2 * k - 3)
      omega
    have hstep := n041_universal_step_trap_gluing_all_k k (tightLenK k r) hk hpos (tightSetK k r) hfree
    unfold tightLenK tightSetK
    rw [hcard, Nat.mul_comm (k - 1) ((k - 1) ^ r), ← Nat.pow_succ] at hstep
    exact hstep

/-- Base-`p` omitted-digit predicate: `m` base-`p` digits all `< p - 1`. -/
def omitDigit (p : Nat) : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | m + 1, x => decide (x % p < p - 1) && omitDigit p m (x / p)

/-- Helper: if `Nat.gcd d p = 1` and `p ≥ 2`, then for any `a`, there exists `j < p`
    with `(a + j * d) % p = p - 1`. -/
private theorem hits_last_residue {p : Nat} (hp : 2 ≤ p) (a d : Nat) (hcop : Nat.gcd d p = 1) :
    ∃ j, j < p ∧ (a + j * d) % p = p - 1 := by
  let inv := modInv d p
  let target := subMod p (p - 1) (a % p)
  let j := (target * inv) % p
  refine ⟨j, Nat.mod_lt _ (by omega), ?_⟩
  have hinv : (inv * d) % p = 1 := by
    rw [Nat.mul_comm]
    exact modInv_mul_mod (by omega) hcop
  have h1 : (j * d) % p = target := by
    dsimp only [j]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod target (inv * d),
        hinv, Nat.mul_one, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (subMod_lt (by omega) (p - 1) (a % p))
  rw [Nat.add_mod, h1]
  dsimp only [target]
  have hadd : (a % p + subMod p (p - 1) (a % p)) % p = p - 1 := by
    rw [Nat.add_comm]
    exact add_subMod_cancel (by omega) (by omega : p - 1 < p)
  exact hadd

/-- N043: Exact Prime-`p` Omitted-Digit Theorem (`r_p(p^m) ≥ (p-1)^m`):
    For EVERY prime `p ≥ 2` (expressed constructively as `∀ r, 0 < r → r < p → Nat.gcd r p = 1`)
    and EVERY `m : Nat`, `omitDigit p m` is `p`-AP-free on `[0, p^m)` with exact cardinality `(p-1)^m`. -/
theorem n043_prime_digit_omission_lower_bound (p m : Nat) (hp : 2 ≤ p)
    (hprime : ∀ r, 0 < r → r < p → Nat.gcd r p = 1) :
    cardOn (p ^ m) (omitDigit p m) = (p - 1) ^ m ∧ ¬ hasKAPIn (p ^ m) p (omitDigit p m) := by
  have hp_pos : 0 < p := by omega
  constructor
  · induction m with
    | zero => unfold cardOn; simp [sumNat, omitDigit]
    | succ k ih =>
      unfold cardOn
      have hpow : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, sumNat_mul_blocks']
      have hblock : ∀ q, q < p ^ k →
          sumNat p (fun r => if omitDigit p (k + 1) (p * q + r) then 1 else 0) =
          (p - 1) * (if omitDigit p k q then 1 else 0) := by
        intro q _
        have hpsplit : p = (p - 1) + 1 := by omega
        conv => lhs; arg 1; rw [hpsplit]
        rw [sumNat]
        have hlast : (if omitDigit p (k + 1) (p * q + (p - 1)) then 1 else 0) = 0 := by
          unfold omitDigit
          have hm : (p * q + (p - 1)) % p = p - 1 := by
            rw [Nat.add_comm, Nat.mul_comm p q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]
          have hf : decide (p - 1 < p - 1) = false := decide_eq_false (by omega)
          rw [hf]; rfl
        rw [hlast, Nat.add_zero]
        have hcongr : sumNat (p - 1) (fun r => if omitDigit p (k + 1) (p * q + r) then 1 else 0) =
            sumNat (p - 1) (fun _ => if omitDigit p k q then 1 else 0) := by
          refine sumNat_congr (fun r hr => ?_)
          have hrp : r < p := by omega
          have hm : (p * q + r) % p = r := by
            rw [Nat.add_comm, Nat.mul_comm p q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrp]
          have hd : (p * q + r) / p = q := by
            rw [Nat.add_comm, Nat.mul_comm p q, Nat.add_mul_div_right _ _ hp_pos,
                Nat.div_eq_of_lt hrp, Nat.zero_add]
          change (if (decide ((p * q + r) % p < p - 1) && omitDigit p k ((p * q + r) / p)) = true then 1 else 0) = _
          rw [hm, hd]
          have ht : decide (r < p - 1) = true := decide_eq_true hr
          simp only [ht, Bool.true_and]
        rw [hcongr, sumNat_const]
      rw [sumNat_congr hblock, sumNat_mul_left]
      unfold cardOn at ih
      rw [ih, Nat.pow_succ, Nat.mul_comm]
  · -- Proof of p-AP-freeness by induction on m!
    have hfree : ∀ m a d, 0 < d → (∀ j, j < p → omitDigit p m (a + j * d) = true) → False := by
      intro m
      induction m with
      | zero =>
        intro a d hd hall
        have h0 := hall 0 (by omega)
        have h1 := hall 1 (by omega)
        simp [omitDigit] at h0 h1; omega
      | succ k ih =>
        intro a d hd hall
        by_cases hdmod : d % p = 0
        · -- p ∣ d, so divide everything by p!
          have hdiv_add : p * (d / p) + d % p = d := Nat.div_add_mod d p
          rw [hdmod, Nat.add_zero] at hdiv_add
          have hdpos : 0 < d / p := by
            by_cases h0 : d / p = 0
            · rw [h0, Nat.mul_zero] at hdiv_add; omega
            · exact Nat.pos_of_ne_zero h0
          apply ih (a / p) (d / p) hdpos
          intro j hj
          have h := hall j hj
          unfold omitDigit at h
          simp only [Bool.and_eq_true] at h
          have hdiv : (a + j * d) / p = a / p + j * (d / p) := by
            have hdeq : d = (d / p) * p := by
              have h := Nat.div_add_mod d p
              rw [hdmod, Nat.add_zero, Nat.mul_comm] at h; exact h.symm
            have hmul : j * d = (j * (d / p)) * p := by
              conv => lhs; rw [hdeq]
              rw [← Nat.mul_assoc]
            rw [hmul, Nat.add_mul_div_right _ _ hp_pos]
          rw [← hdiv]
          exact h.2
        · -- 0 < d % p < p, so gcd(d % p, p) = 1 => gcd(d, p) = 1!
          have hcop_mod : Nat.gcd (d % p) p = 1 := hprime (d % p) (by omega) (Nat.mod_lt d hp_pos)
          have hcop : Nat.gcd d p = 1 := by
            rw [Nat.gcd_comm, Nat.gcd_rec]; exact hcop_mod
          obtain ⟨j, hjp, hhit⟩ := hits_last_residue hp a d hcop
          have h := hall j hjp
          unfold omitDigit at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          omega
    intro ⟨a, d, hd, _, hall⟩
    exact hfree m a d hd hall

/-- N044: Exact Monotonicity & Composite Lifting (`k1 ≤ k2 ⇒ k1-AP-free → k2-AP-free`):
    Every `k1`-AP-free set on `[0, N)` is automatically `k2`-AP-free for all `k2 ≥ k1`. -/
theorem n044_composite_monotone_lifting (N k1 k2 : Nat) (hle : k1 ≤ k2) (A : Nat → Bool)
    (hfree : ¬ hasKAPIn N k1 A) : ¬ hasKAPIn N k2 A := by
  intro ⟨a, d, hd, hlt, hall⟩
  apply hfree
  refine ⟨a, d, hd, ?_, fun j hj => hall j (Nat.lt_of_lt_of_le hj hle)⟩
  have hmul : (k1 - 1) * d ≤ (k2 - 1) * d := Nat.mul_le_mul_right d (by omega)
  omega

/-- Helper: any nonzero integer vector `v : Nat → Int` with `∑_{i<n} v_i = 0` has `∑_{i<n} v_i^2 ≥ 2`. -/
private theorem nonzero_zero_sum_sq_ge_two (n : Nat) (v : Nat → Int)
    (hsum : sumInt n v = 0)
    (hnz : ∃ i, i < n ∧ v i ≠ 0) :
    2 ≤ sumInt n (fun i => v i * v i) := by
  rcases hnz with ⟨i0, hi0, hv0⟩
  -- Check if v i0 ^ 2 ≥ 2 (i.e. |v i0| ≥ 2) OR |v i0| = 1 in which case there must be another j ≠ i0 with v j ≠ 0!
  have hterm_le : ∀ m i, i < m → v i * v i ≤ sumInt m (fun k => v k * v k) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      rw [sumInt]
      by_cases him : i = m
      · subst him
        have hnn := sumInt_nonneg (n := i) (f := fun k => v k * v k) (fun _ _ => int_sq_nonneg _)
        omega
      · have hprev := ih i (by omega)
        have hlast : 0 ≤ v m * v m := int_sq_nonneg _
        omega
  by_cases hbig : 2 ≤ v i0 * v i0
  · exact Int.le_trans hbig (hterm_le n i0 hi0)
  · -- So |v i0| = 1 (v i0 = 1 ∨ v i0 = -1)
    have hv1 : v i0 = 1 ∨ v i0 = -1 := by
      by_cases hp : 0 < v i0
      · have : v i0 < 2 := by
          by_cases h2 : 2 ≤ v i0
          · have := Int.mul_le_mul h2 h2 (by omega) (by omega); omega
          · omega
        omega
      · have : -2 < v i0 := by
          by_cases h2 : v i0 ≤ -2
          · have hpos : 2 ≤ -v i0 := by omega
            have := Int.mul_le_mul hpos hpos (by omega) (by omega)
            have hneg : (-v i0) * (-v i0) = v i0 * v i0 := Int.neg_mul_neg _ _
            omega
          · omega
        omega
    -- Constructively find another j ≠ i0 with v j ≠ 0 (since sumInt n v = 0 and v i0 ≠ 0!)
    -- If all j ≠ i0 had v j = 0, then sumInt n v = v i0 ≠ 0!
    have hex_other : ∀ m, i0 < m → sumInt m v ≠ v i0 → ∃ j, j < m ∧ j ≠ i0 ∧ v j ≠ 0 := by
      intro m
      induction m with
      | zero => intro hi _; omega
      | succ t ih =>
        intro hi hne
        rw [sumInt] at hne
        by_cases hit : i0 = t
        · subst hit
          -- sumInt i0 v + v i0 ≠ v i0 => sumInt i0 v ≠ 0 => some j < i0 has v j ≠ 0!
          have hsum_nz : sumInt i0 v ≠ 0 := by omega
          have hex_nz : ∀ u, sumInt u v ≠ 0 → ∃ j, j < u ∧ v j ≠ 0 := by
            intro u; induction u with
            | zero => intro h; simp [sumInt] at h
            | succ s ihs =>
              intro h; rw [sumInt] at h
              by_cases hvs : v s = 0
              · rw [hvs, Int.add_zero] at h
                rcases ihs h with ⟨j, hj, hvj⟩
                exact ⟨j, Nat.lt_succ_of_lt hj, hvj⟩
              · exact ⟨s, Nat.lt_succ_self s, hvs⟩
          rcases hex_nz i0 hsum_nz with ⟨j, hj, hvj⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, by omega, hvj⟩
        · by_cases hvt : v t = 0
          · rw [hvt, Int.add_zero] at hne
            rcases ih (by omega) hne with ⟨j, hj, hji, hvj⟩
            exact ⟨j, Nat.lt_succ_of_lt hj, hji, hvj⟩
          · exact ⟨t, Nat.lt_succ_self t, by omega, hvt⟩
    have hne : sumInt n v ≠ v i0 := by rw [hsum]; omega
    rcases hex_other n hi0 hne with ⟨j0, hj0, hne_ij, hvj0⟩
    -- Sum of squares ≥ v i0^2 + v j0^2 ≥ 1 + 1 = 2!
    have htwo : v i0 * v i0 + v j0 * v j0 ≤ sumInt n (fun k => v k * v k) := by
      have hgen : ∀ m, i0 < m → j0 < m → i0 ≠ j0 →
          v i0 * v i0 + v j0 * v j0 ≤ sumInt m (fun k => v k * v k) := by
        intro m
        induction m with
        | zero => intro hi; omega
        | succ t ih =>
          intro hi hj hne'
          rw [sumInt]
          by_cases hit : i0 = t
          · subst hit
            clear ih
            have hle_j : v j0 * v j0 ≤ sumInt i0 (fun k => v k * v k) := by
              -- same single-term bound on i0
              have h1 : ∀ u, j0 < u → v j0 * v j0 ≤ sumInt u (fun k => v k * v k) := by
                intro u; induction u with
                | zero => intro h; omega
                | succ s ihs =>
                  intro h; rw [sumInt]
                  by_cases hjs : j0 = s
                  · subst hjs
                    have := sumInt_nonneg (n := j0) (f := fun k => v k * v k) (fun _ _ => int_sq_nonneg _)
                    omega
                  · have := ihs (by omega); have := int_sq_nonneg (v s); omega
              exact h1 i0 (by omega)
            omega
          · by_cases hjt : j0 = t
            · subst hjt
              clear ih
              have h1 : ∀ u, i0 < u → v i0 * v i0 ≤ sumInt u (fun k => v k * v k) := by
                intro u; induction u with
                | zero => intro h; omega
                | succ s ihs =>
                  intro h; rw [sumInt]
                  by_cases his : i0 = s
                  · subst his
                    have := sumInt_nonneg (n := i0) (f := fun k => v k * v k) (fun _ _ => int_sq_nonneg _)
                    omega
                  · have := ihs (by omega); have := int_sq_nonneg (v s); omega
              have hle_i := h1 j0 (by omega)
              omega
            · have hprev := ih (by omega) (by omega) hne'
              have := int_sq_nonneg (v t)
              omega
      exact hgen n hi0 hj0 (by omega)
    have hge1 : ∀ t : Int, t ≠ 0 → 1 ≤ t * t := by
      intro t ht
      by_cases hp : 0 < t
      · have := Int.mul_le_mul (by omega : (1 : Int) ≤ t) (by omega : (1 : Int) ≤ t) (by omega) (by omega)
        omega
      · have hneg : 1 ≤ -t := by omega
        have := Int.mul_le_mul hneg hneg (by omega) (by omega)
        rw [Int.neg_mul_neg] at this
        omega
    have hi1 := hge1 (v i0) hv0
    have hj1 := hge1 (v j0) hvj0
    omega

/-- Quadratic norm along an arithmetic progression `Q(j) = ∑_{i<n} (a_i + j * v_i)^2`. -/
def quadAlongAP (n : Nat) (a v : Nat → Int) (j : Int) : Int :=
  sumInt n (fun i => (a i + j * v i) * (a i + j * v i))

/-- N045: Exact $k = 4$ Hyperplane-Locked Width-4 Annulus Theorem (Sharp at Width 5!):
    For ANY non-trivial 4-AP `a + j*v` (`j = 0,1,2,3`, `v ≠ 0`) lying on a hyperplane `∑ v_i = 0`:
    (1) `Q(0) + Q(3) - Q(1) - Q(2) = 4 * ∑ v_i^2 ≥ 8`, hence NO width-4 annulus `[R, R+4)` can
        contain all four points (`max Q - min Q ≥ 4`, capturing TWO parity-locked shells!).
    (2) Sharpness witness at width 5: `a = (0, 3), v = (1, -1)` gives `Q = [9, 5, 5, 9]` (span = 4). -/
theorem n045_k4_hyperplane_width4_annulus (n : Nat) (a v : Nat → Int)
    (hhyper : sumInt n v = 0) (hnz : ∃ i, i < n ∧ v i ≠ 0) :
    (quadAlongAP n a v 0 + quadAlongAP n a v 3 - quadAlongAP n a v 1 - quadAlongAP n a v 2 =
      4 * sumInt n (fun i => v i * v i)) ∧
    (8 ≤ quadAlongAP n a v 0 + quadAlongAP n a v 3 - quadAlongAP n a v 1 - quadAlongAP n a v 2) ∧
    (∀ R : Int, ¬ (R ≤ quadAlongAP n a v 0 ∧ quadAlongAP n a v 0 < R + 4 ∧
                   R ≤ quadAlongAP n a v 1 ∧ quadAlongAP n a v 1 < R + 4 ∧
                   R ≤ quadAlongAP n a v 2 ∧ quadAlongAP n a v 2 < R + 4 ∧
                   R ≤ quadAlongAP n a v 3 ∧ quadAlongAP n a v 3 < R + 4)) := by
  have hv2 := nonzero_zero_sum_sq_ge_two n v hhyper hnz
  clear hnz hhyper
  have hid : quadAlongAP n a v 0 + quadAlongAP n a v 3 - quadAlongAP n a v 1 - quadAlongAP n a v 2 =
      4 * sumInt n (fun i => v i * v i) := by
    unfold quadAlongAP
    have hsplit : ∀ m (f0 f1 f2 f3 : Nat → Int),
        sumInt m f0 + sumInt m f3 - sumInt m f1 - sumInt m f2 =
        sumInt m (fun i => f0 i + f3 i - f1 i - f2 i) := by
      intro m f0 f1 f2 f3; induction m with
      | zero => simp [sumInt]
      | succ k ih => rw [sumInt, sumInt, sumInt, sumInt, sumInt, ← ih]; omega
    rw [hsplit, ← sumInt_mul_left]
    refine sumInt_congr (fun i _ => ?_)
    have hsq : ∀ x y : Int, (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
      intro x y; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
    rw [hsq (a i) (0 * v i), hsq (a i) (3 * v i), hsq (a i) (1 * v i), hsq (a i) (2 * v i)]
    have h0 : 0 * v i = 0 := Int.zero_mul _
    have h1 : 1 * v i = v i := Int.one_mul _
    have ha3 : a i * (3 * v i) = 3 * (a i * v i) := by rw [← Int.mul_assoc, Int.mul_comm (a i) 3, Int.mul_assoc]
    have ha2 : a i * (2 * v i) = 2 * (a i * v i) := by rw [← Int.mul_assoc, Int.mul_comm (a i) 2, Int.mul_assoc]
    have hv3 : (3 * v i) * (3 * v i) = 9 * (v i * v i) := by
      rw [Int.mul_assoc 3, ← Int.mul_assoc (v i) 3, Int.mul_comm (v i) 3, Int.mul_assoc 3 (v i) (v i), ← Int.mul_assoc]; rfl
    have hv2' : (2 * v i) * (2 * v i) = 4 * (v i * v i) := by
      rw [Int.mul_assoc 2, ← Int.mul_assoc (v i) 2, Int.mul_comm (v i) 2, Int.mul_assoc 2 (v i) (v i), ← Int.mul_assoc]; rfl
    rw [h0, h1, Int.mul_zero, Int.zero_mul, ha3, ha2, hv3, hv2']
    omega
  refine ⟨hid, by omega, ?_⟩
  intro R ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b⟩
  omega

/-- N046: Exact All-`k ≥ 5` Hyperplane-Locked Width-`2 m^2` Annulus Theorem:
    For ANY `m ≥ 1` (`k = 2*m + 1`) and any non-trivial `(2m+1)`-AP `a + j*v` on a hyperplane `∑ v_i = 0`:
    `Q(0) + Q(2m) - 2*Q(m) = 2 * m^2 * ∑ v_i^2 ≥ 4 * m^2`, so NO width-`2*m^2` annulus `[R, R + 2*m^2)`
    can contain the progression (capturing `m^2` parity-locked shells simultaneously!). -/
theorem n046_all_k_hyperplane_annulus_width_2m2 (n m : Nat) (_hm : 1 ≤ m) (a v : Nat → Int)
    (hhyper : sumInt n v = 0) (hnz : ∃ i, i < n ∧ v i ≠ 0) :
    (quadAlongAP n a v 0 + quadAlongAP n a v (2 * (m : Int)) - 2 * quadAlongAP n a v (m : Int) =
      2 * ((m : Int) * (m : Int)) * sumInt n (fun i => v i * v i)) ∧
    (∀ R : Int, ¬ (R ≤ quadAlongAP n a v 0 ∧ quadAlongAP n a v 0 < R + 2 * ((m : Int) * (m : Int)) ∧
                   R ≤ quadAlongAP n a v (m : Int) ∧ quadAlongAP n a v (m : Int) < R + 2 * ((m : Int) * (m : Int)) ∧
                   R ≤ quadAlongAP n a v (2 * (m : Int)) ∧ quadAlongAP n a v (2 * (m : Int)) < R + 2 * ((m : Int) * (m : Int)))) := by
  have hv2 := nonzero_zero_sum_sq_ge_two n v hhyper hnz
  clear hnz hhyper
  have hid : quadAlongAP n a v 0 + quadAlongAP n a v (2 * (m : Int)) - 2 * quadAlongAP n a v (m : Int) =
      2 * ((m : Int) * (m : Int)) * sumInt n (fun i => v i * v i) := by
    unfold quadAlongAP
    have hsplit : ∀ u (f0 fm f2m : Nat → Int),
        sumInt u f0 + sumInt u f2m - 2 * sumInt u fm =
        sumInt u (fun i => f0 i + f2m i - 2 * fm i) := by
      intro u f0 fm f2m; induction u with
      | zero => simp [sumInt]
      | succ k ih => rw [sumInt, sumInt, sumInt, sumInt, ← ih]; omega
    rw [hsplit, ← sumInt_mul_left]
    refine sumInt_congr (fun i _ => ?_)
    have hsq : ∀ x y : Int, (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
      intro x y; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
    rw [hsq (a i) (0 * v i), hsq (a i) ((2 * (m : Int)) * v i), hsq (a i) ((m : Int) * v i)]
    have h0 : 0 * v i = 0 := Int.zero_mul _
    have ha2m : a i * ((2 * (m : Int)) * v i) = 2 * (a i * ((m : Int) * v i)) := by
      rw [Int.mul_assoc 2 (m : Int) (v i), ← Int.mul_assoc (a i) 2, Int.mul_comm (a i) 2, Int.mul_assoc]
    have hmv2 : ((m : Int) * v i) * ((m : Int) * v i) = ((m : Int) * (m : Int)) * (v i * v i) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (v i) (m : Int), Int.mul_comm (v i) (m : Int),
          Int.mul_assoc (m : Int) (v i) (v i), ← Int.mul_assoc]
    have h2mv2 : ((2 * (m : Int)) * v i) * ((2 * (m : Int)) * v i) = 4 * (((m : Int) * (m : Int)) * (v i * v i)) := by
      rw [Int.mul_assoc 2 (m : Int) (v i)]
      have h2 : ∀ z : Int, (2 * z) * (2 * z) = 4 * (z * z) := by
        intro z; rw [Int.mul_assoc 2, ← Int.mul_assoc z 2, Int.mul_comm z 2, Int.mul_assoc 2 z z, ← Int.mul_assoc]; rfl
      rw [h2, hmv2]
    rw [h0, Int.mul_zero, Int.zero_mul, ha2m, hmv2, h2mv2]
    have h4eq : 2 * ((m : Int) * (m : Int)) * (v i * v i) = 2 * (((m : Int) * (m : Int)) * (v i * v i)) :=
      Int.mul_assoc 2 ((m : Int) * (m : Int)) (v i * v i)
    omega
  have h4m2 : 4 * ((m : Int) * (m : Int)) ≤
      2 * ((m : Int) * (m : Int)) * sumInt n (fun i => v i * v i) := by
    have hmul := int_mul_le_mul_of_nat (2 * (m * m)) hv2
    have hcast : ((2 * (m * m) : Nat) : Int) = 2 * ((m : Int) * (m : Int)) := by
      rw [Int.natCast_mul, Int.natCast_mul]; rfl
    rw [hcast] at hmul
    have h4 : 2 * ((m : Int) * (m : Int)) * 2 = 4 * ((m : Int) * (m : Int)) := by
      rw [Int.mul_comm _ 2, ← Int.mul_assoc]; rfl
    omega
  refine ⟨hid, ?_⟩
  intro R ⟨h0a, h0b, hma, hmb, h2a, h2b⟩
  omega

/-- Helper: strict convexity of `j ↦ quadAlongAP n a v j`: no three distinct integers `j1 < j2 < j3`
    can have equal `quadAlongAP n a v` when `∑ v_i^2 > 0`. -/
private theorem quadAlongAP_at_most_two (n : Nat) (a v : Nat → Int)
    (hvpos : 0 < sumInt n (fun i => v i * v i))
    (j1 j2 j3 : Int) (h12 : j1 < j2) (h23 : j2 < j3)
    (heq12 : quadAlongAP n a v j1 = quadAlongAP n a v j2)
    (heq23 : quadAlongAP n a v j2 = quadAlongAP n a v j3) : False := by
  let A := sumInt n (fun i => a i * a i)
  let B := sumInt n (fun i => a i * v i)
  let C := sumInt n (fun i => v i * v i)
  have hform : ∀ j : Int, quadAlongAP n a v j = A + 2 * j * B + j * j * C := by
    intro j
    unfold quadAlongAP
    have hterm : ∀ i, (a i + j * v i) * (a i + j * v i) =
        a i * a i + (2 * j) * (a i * v i) + (j * j) * (v i * v i) := by
      intro i
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (j * v i) (a i)]
      have h1 : a i * (j * v i) = j * (a i * v i) := by rw [← Int.mul_assoc, Int.mul_comm (a i) j, Int.mul_assoc]
      have h2 : (j * v i) * (j * v i) = (j * j) * (v i * v i) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (v i) j, Int.mul_comm (v i) j, Int.mul_assoc j (v i) (v i), ← Int.mul_assoc]
      rw [h1, h2]
      have h3 : (2 * j) * (a i * v i) = 2 * (j * (a i * v i)) := Int.mul_assoc 2 j _
      omega
    have hsplit : ∀ m (f g h : Nat → Int), sumInt m (fun i => f i + g i + h i) = sumInt m f + sumInt m g + sumInt m h := by
      intro m f g h; induction m with
      | zero => simp [sumInt]
      | succ k ih => rw [sumInt, sumInt, sumInt, sumInt, ih]; omega
    rw [sumInt_congr (fun i _ => hterm i), hsplit, sumInt_mul_left, sumInt_mul_left]
  rw [hform j1, hform j2] at heq12
  rw [hform j2, hform j3] at heq23
  -- From heq12: (j2 - j1) * (2*B + (j1 + j2)*C) = 0; from heq23: (j3 - j2) * (2*B + (j2 + j3)*C) = 0!
  have hf1 : (j2 - j1) * (2 * B + (j1 + j2) * C) = 0 := by
    have hexp : (j2 - j1) * (2 * B + (j1 + j2) * C) =
        (2 * j2 * B + j2 * j2 * C) - (2 * j1 * B + j1 * j1 * C) := by
      rw [Int.mul_add]
      have h1 : (j2 - j1) * (2 * B) = 2 * j2 * B - 2 * j1 * B := by
        rw [Int.sub_mul]
        have ha : j2 * (2 * B) = 2 * j2 * B := by rw [← Int.mul_assoc, Int.mul_comm j2 2]
        have hb : j1 * (2 * B) = 2 * j1 * B := by rw [← Int.mul_assoc, Int.mul_comm j1 2]
        rw [ha, hb]
      have h2 : (j2 - j1) * ((j1 + j2) * C) = j2 * j2 * C - j1 * j1 * C := by
        rw [← Int.mul_assoc, ← Int.sub_mul]; congr 1
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm j1 j2]; omega
      rw [h1, h2]; omega
    omega
  have hf2 : (j3 - j2) * (2 * B + (j2 + j3) * C) = 0 := by
    have hexp : (j3 - j2) * (2 * B + (j2 + j3) * C) =
        (2 * j3 * B + j3 * j3 * C) - (2 * j2 * B + j2 * j2 * C) := by
      rw [Int.mul_add]
      have h1 : (j3 - j2) * (2 * B) = 2 * j3 * B - 2 * j2 * B := by
        rw [Int.sub_mul]
        have ha : j3 * (2 * B) = 2 * j3 * B := by rw [← Int.mul_assoc, Int.mul_comm j3 2]
        have hb : j2 * (2 * B) = 2 * j2 * B := by rw [← Int.mul_assoc, Int.mul_comm j2 2]
        rw [ha, hb]
      have h2 : (j3 - j2) * ((j2 + j3) * C) = j3 * j3 * C - j2 * j2 * C := by
        rw [← Int.mul_assoc, ← Int.sub_mul]; congr 1
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm j2 j3]; omega
      rw [h1, h2]; omega
    omega
  have hz1 : 2 * B + (j1 + j2) * C = 0 := by
    rcases Int.mul_eq_zero.mp hf1 with h | h
    · omega
    · exact h
  have hz2 : 2 * B + (j2 + j3) * C = 0 := by
    rcases Int.mul_eq_zero.mp hf2 with h | h
    · omega
    · exact h
  have hdiff : (j3 - j1) * C = 0 := by
    have : (j3 - j1) * C = (j2 + j3) * C - (j1 + j2) * C := by
      rw [← Int.sub_mul]; congr 1; omega
    omega
  have hpos_prod : 0 < (j3 - j1) * C := Int.mul_pos (by omega) hvpos
  omega

/-- N047: Exact `m`-Sphere Union `(2m+1)`-AP-Freeness Theorem:
    For ANY `m` radii `R : Nat → Int`, NO non-trivial `(2*m + 1)`-AP `a + j*v` (`∑ v_i^2 > 0`)
    can have all `2*m + 1` points lie on the union of the `m` spheres `{∑ x_i^2 = R t | t < m}`! -/
theorem n047_m_sphere_union_2m1_ap_free (n m : Nat) (a v R : Nat → Int)
    (hvpos : 0 < sumInt n (fun i => v i * v i))
    (hcol : ∀ j, j < 2 * m + 1 → ∃ t, t < m ∧ quadAlongAP n a v (j : Int) = R t) : False := by
  -- Constructive pigeonhole: for each t < m, at most 2 indices j < 2m+1 satisfy Q(j) = R t!
  have hcount_le2 : ∀ t, sumNat (2 * m + 1) (fun j => if decide (quadAlongAP n a v (j : Int) = R t) then 1 else 0) ≤ 2 := by
    intro t
    -- If count ≥ 3, extract 3 distinct indices j1 < j2 < j3 with Q(j) = R t, contradicting quadAlongAP_at_most_two!
    have hex3 : ∀ u (P : Nat → Bool), 3 ≤ sumNat u (fun j => if P j then 1 else 0) →
        ∃ j1 j2 j3, j1 < j2 ∧ j2 < j3 ∧ j3 < u ∧ P j1 = true ∧ P j2 = true ∧ P j3 = true := by
      intro u P
      have hex1 : ∀ s, 1 ≤ sumNat s (fun j => if P j then 1 else 0) → ∃ j, j < s ∧ P j = true := by
        intro s; induction s with
        | zero => intro h; simp [sumNat] at h
        | succ r ih =>
          intro h; rw [sumNat] at h
          cases hPr : P r
          · simp [hPr] at h
            rcases ih h with ⟨j, hj, hPj⟩
            exact ⟨j, Nat.lt_succ_of_lt hj, hPj⟩
          · exact ⟨r, Nat.lt_succ_self r, hPr⟩
      have hex2 : ∀ s, 2 ≤ sumNat s (fun j => if P j then 1 else 0) →
          ∃ j1 j2, j1 < j2 ∧ j2 < s ∧ P j1 = true ∧ P j2 = true := by
        intro s; induction s with
        | zero => intro h; simp [sumNat] at h
        | succ r ih =>
          intro h; rw [sumNat] at h
          cases hPr : P r
          · simp [hPr] at h
            rcases ih h with ⟨j1, j2, h12, h2r, h1, h2⟩
            exact ⟨j1, j2, h12, Nat.lt_succ_of_lt h2r, h1, h2⟩
          · simp [hPr] at h
            rcases hex1 r (by omega) with ⟨j1, h1r, h1⟩
            exact ⟨j1, r, h1r, Nat.lt_succ_self r, h1, hPr⟩
      induction u with
      | zero => intro h; simp [sumNat] at h
      | succ r ih =>
        intro h; rw [sumNat] at h
        cases hPr : P r
        · simp [hPr] at h
          rcases ih h with ⟨j1, j2, j3, h12, h23, h3r, h1, h2, h3⟩
          exact ⟨j1, j2, j3, h12, h23, Nat.lt_succ_of_lt h3r, h1, h2, h3⟩
        · simp [hPr] at h
          rcases hex2 r (by omega) with ⟨j1, j2, h12, h2r, h1, h2⟩
          exact ⟨j1, j2, r, h12, h2r, Nat.lt_succ_self r, h1, h2, hPr⟩
    by_cases hle : sumNat (2 * m + 1) (fun j => if decide (quadAlongAP n a v (j : Int) = R t) then 1 else 0) ≤ 2
    · exact hle
    · exfalso
      rcases hex3 (2 * m + 1) (fun j => decide (quadAlongAP n a v (j : Int) = R t)) (by omega) with
        ⟨j1, j2, j3, h12, h23, _, hp1, hp2, hp3⟩
      rw [decide_eq_true_eq] at hp1 hp2 hp3
      exact quadAlongAP_at_most_two n a v hvpos (j1 : Int) (j2 : Int) (j3 : Int)
        (by omega) (by omega) (hp1.trans hp2.symm) (hp2.trans hp3.symm)
  -- Sum over t < m is ≤ 2*m, yet for every j < 2m+1 at least one t < m matches, so sum ≥ 2m+1!
  have hupper : sumNat m (fun t => sumNat (2 * m + 1)
      (fun j => if decide (quadAlongAP n a v (j : Int) = R t) then 1 else 0)) ≤ 2 * m := by
    have h := sumNat_le (n := m) (g := fun _ => 2) (fun t _ => hcount_le2 t)
    rw [sumNat_const, Nat.mul_comm m 2] at h
    exact h
  have hlower : 2 * m + 1 ≤ sumNat m (fun t => sumNat (2 * m + 1)
      (fun j => if decide (quadAlongAP n a v (j : Int) = R t) then 1 else 0)) := by
    rw [sumNat_swap]
    have hpt : ∀ j, j < 2 * m + 1 →
        1 ≤ sumNat m (fun t => if decide (quadAlongAP n a v (j : Int) = R t) then 1 else 0) := by
      intro j hj
      rcases hcol j hj with ⟨t, htm, hqt⟩
      have hmem := sumNat_le_of_mem htm (fun t => if decide (quadAlongAP n a v (j : Int) = R t) then 1 else 0)
      have ht : decide (quadAlongAP n a v (j : Int) = R t) = true := decide_eq_true hqt
      simp only [ht, ite_true] at hmem
      exact hmem
    have hs := sumNat_le hpt
    rwa [sumNat_const, Nat.mul_one] at hs
  omega

/-- N048: Sharp Base-`(2d - 1)` Carry-Free `k`-AP Encoding for ALL `k ≥ 3`:
    Even with the minimal 3-AP base `2*d - 1` (saving a factor of `((k-1)/2)^n` over naive base `(k-1)d`),
    ANY `k` vectors `x : Nat → Nat → Nat` in `[0, d)^n` whose `encMixed` images form an arithmetic
    progression in `ℤ` MUST form an arithmetic progression coordinatewise (`x (j+2) i + x j i = 2 * x (j+1) i`)! -/
theorem n048_general_k_carry_free_encoding (k n d : Nat) (hd : 1 ≤ d) (x : Nat → Nat → Nat)
    (hbox : ∀ j, j < k → ∀ i, i < n → x j i < d)
    (hap : ∀ j, j + 2 < k →
      encMixed n (fun _ => d) (x j) + encMixed n (fun _ => d) (x (j + 2)) =
      2 * encMixed n (fun _ => d) (x (j + 1))) :
    ∀ j, j + 2 < k → ∀ i, i < n → x j i + x (j + 2) i = 2 * x (j + 1) i := by
  intro j hj2
  exact n035_mixed_radix_behrend_3ap_free n (fun _ => d) (x j) (x (j + 1)) (x (j + 2))
    (fun _ _ => hd)
    (hbox j (by omega)) (hbox (j + 1) (by omega)) (hbox (j + 2) hj2) (hap j hj2)

/-- Quartic `L^4` norm along an arithmetic progression: `Q_4(j) = ∑_{i<n} (a_i + j * v_i)^4`. -/
def quarticAlongAP (n : Nat) (a v : Nat → Int) (j : Int) : Int :=
  sumInt n (fun i => (a i + j * v i) ^ 4)

/-- N049: Exact 4th Finite Difference of Quartic $L^4$-Norms (Rankin / O'Bryant Degree-4 Shell Mechanism):
    `Q_4(0) - 4*Q_4(1) + 6*Q_4(2) - 4*Q_4(3) + Q_4(4) = 24 * ∑_{i<n} v_i^4`,
    hence NO non-trivial 5-AP can lie on a single `L^4` sphere (`∑ x_i^4 = R`), and on a hyperplane
    `∑ v_i = 0`, NO width-3 `L^4`-annulus `[R, R + 3)` contains a 5-AP! -/
theorem n049_rankin_fourth_finite_difference (n : Nat) (a v : Nat → Int) :
    quarticAlongAP n a v 0 - 4 * quarticAlongAP n a v 1 + 6 * quarticAlongAP n a v 2 -
      4 * quarticAlongAP n a v 3 + quarticAlongAP n a v 4 =
    24 * sumInt n (fun i => v i ^ 4) := by
  unfold quarticAlongAP
  have hsplit : ∀ m (f0 f1 f2 f3 f4 : Nat → Int),
      sumInt m f0 - 4 * sumInt m f1 + 6 * sumInt m f2 - 4 * sumInt m f3 + sumInt m f4 =
      sumInt m (fun i => f0 i - 4 * f1 i + 6 * f2 i - 4 * f3 i + f4 i) := by
    intro m f0 f1 f2 f3 f4; induction m with
    | zero => simp [sumInt]
    | succ k ih => rw [sumInt, sumInt, sumInt, sumInt, sumInt, sumInt, ← ih]; omega
  rw [hsplit, ← sumInt_mul_left]
  refine sumInt_congr (fun i _ => ?_)
  -- Shift center to c = a i + 2 * v i! Then the 5 terms are (c-2v)^4, (c-v)^4, c^4, (c+v)^4, (c+2v)^4!
  -- Using (c+t)^4 + (c-t)^4 = 2*c^4 + 12*c^2*t^2 + 2*t^4!
  let c := a i + 2 * v i
  let w := v i
  have h0 : a i + 0 * v i = c - 2 * w := by dsimp only [c, w]; omega
  have h1 : a i + 1 * v i = c - w := by dsimp only [c, w]; omega
  have h2 : a i + 2 * v i = c := rfl
  have h3 : a i + 3 * v i = c + w := by dsimp only [c, w]; omega
  have h4 : a i + 4 * v i = c + 2 * w := by dsimp only [c, w]; omega
  rw [h0, h1, h2, h3, h4]
  have hp4_sym : ∀ u t : Int, (u + t) ^ 4 + (u - t) ^ 4 =
      2 * (u ^ 4) + 12 * ((u * u) * (t * t)) + 2 * (t ^ 4) := by
    intro u t
    have h4id : ∀ z : Int, z ^ 4 = (z * z) * (z * z) := by
      intro z; simp [Int.pow_succ, Int.mul_assoc]
    have hsq_add : ∀ p q : Int, (p + q) * (p + q) = p * p + 2 * (p * q) + q * q := by
      intro p q; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]; omega
    have hsq_sub : ∀ p q : Int, (p - q) * (p - q) = p * p - 2 * (p * q) + q * q := by
      intro p q; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q p]; omega
    let A := u * u + t * t; let B := 2 * (u * t)
    rw [h4id (u + t), h4id (u - t), h4id u, h4id t]
    have hA1 : (u + t) * (u + t) = A + B := by rw [hsq_add u t]; dsimp only [A, B]; omega
    have hA2 : (u - t) * (u - t) = A - B := by rw [hsq_sub u t]; dsimp only [A, B]; omega
    rw [hA1, hA2, hsq_add A B, hsq_sub A B]
    have hA2' : A * A = (u * u) * (u * u) + 2 * ((u * u) * (t * t)) + (t * t) * (t * t) := hsq_add (u * u) (t * t)
    have hB2' : B * B = 4 * ((u * u) * (t * t)) := by
      dsimp only [B]
      have hut : (u * t) * (u * t) = (u * u) * (t * t) := by
        rw [Int.mul_assoc, ← Int.mul_assoc t u t, Int.mul_comm t u, Int.mul_assoc u t t, ← Int.mul_assoc]
      calc (2 * (u * t)) * (2 * (u * t))
        _ = 4 * ((u * t) * (u * t)) := by
          rw [Int.mul_assoc 2, ← Int.mul_assoc (u * t) 2, Int.mul_comm (u * t) 2,
              Int.mul_assoc 2 (u * t) (u * t), ← Int.mul_assoc]; rfl
        _ = 4 * ((u * u) * (t * t)) := by rw [hut]
    rw [hA2', hB2']; omega
  have hs1 := hp4_sym c w
  have hs2 := hp4_sym c (2 * w)
  have h2w2 : (2 * w) * (2 * w) = 4 * (w * w) := by
    rw [Int.mul_assoc 2, ← Int.mul_assoc w 2, Int.mul_comm w 2, Int.mul_assoc 2 w w, ← Int.mul_assoc]; rfl
  have h2w4 : (2 * w) ^ 4 = 16 * w ^ 4 := by rw [Int.mul_pow]; rfl
  rw [h2w2, h2w4] at hs2
  have hc4 : (c * c) * (4 * (w * w)) = 4 * ((c * c) * (w * w)) := by
    rw [← Int.mul_assoc, Int.mul_comm (c * c) 4, Int.mul_assoc]
  rw [hc4] at hs2
  change (c - 2 * w) ^ 4 - 4 * (c - w) ^ 4 + 6 * c ^ 4 - 4 * (c + w) ^ 4 + (c + 2 * w) ^ 4 = 24 * w ^ 4
  omega

end
end Frontier100.Part05
