module

public import Solution

@[expose] public section

/-!
# AdversarialTests — 15 Formal Sharpness & Counterexample Proofs (at01–at15)

Proves formally that weakening any critical boundary or hypothesis in our flagship
theorems causes the claim to FAIL — establishing exact mathematical sharpness.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
-/

namespace AdversarialTests

open Frontier100
open Frontier100.Part01 Frontier100.Part02 Frontier100.Part03 Frontier100.Part04 Frontier100.Part05
open Frontier100.Part06 Frontier100.Part07 Frontier100.Part08 Frontier100.Part09 Frontier100.Part10

/-- at01 (N001 sharpness): `q = 5` Faulhaber strict inequality FAILS at `T = 0` (`0^6 = 0 = 6 * 0`). -/
theorem at01_raghavan_wall_fails_at_T0 : ¬ (0 ^ 6 < 6 * sumPow 5 0) := by decide

/-- at02 (N007 sharpness): Balanced 3-AP exact identity FAILS for EVEN modulus `N = 4` (`A = {0, 2}`):
    `4^3 * 4 = 256 ≠ 128 + 0 = 4^2 * 2^3 + S3(f_A)` (coprimality `gcd(2, N) = 1` is ESSENTIAL!). -/
theorem at02_balanced_3ap_fails_even_N4 :
    let A : Nat → Bool := fun x => decide (x = 0 ∨ x = 2)
    (4 : Int) ^ 3 * ap3CountZ 4 A ≠
      (4 : Int) ^ 2 * (cardOn 4 A : Int) ^ 3 + ap3FormZ 4 (balInd 4 A) (balInd 4 A) (balInd 4 A) := by
  decide

/-- at03 (N016 sharpness): Cubic phase on `F_2^3` is strictly `U^3`-small (`1408 < 4096 = 8^4`) yet `U^4`-maximal. -/
theorem at03_cubic_strict_U3_drop :
    gowersU3Xor 8 (cubicFn 1) < ((8 : Int) ^ 4) ∧ gowersU4Xor 8 (cubicFn 1) = ((8 : Int) ^ 5) := by
  decide

/-- at04 (N028 sharpness): Exponential-beats-quadratic `(m+1)^2 < 2^m` FAILS at `m = 5` (`36 ≥ 32`). -/
theorem at04_lss_gap_fails_at_m5 : ¬ ((5 + 1) ^ 2 < 2 ^ 5) := by decide

/-- at05 (N029 sharpness): Kelley–Meka / Raghavan crossover `T^9 < 2^T` FAILS at `T = 51` (`51^9 ≥ 2^51`). -/
theorem at05_km_crossover_fails_at_T51 : ¬ (51 ^ 9 < 2 ^ 51) := by decide

/-- at06 (N036 sharpness): Stanley–Szekeres `isStanley 2` breaks immediately upon adding `2` (`0, 1, 2`). -/
theorem at06_stanley_breaks_adding_2 :
    hasKAPIn (3 ^ 2) 3 (fun y => isStanley 2 y || decide (y = 2)) :=
  Solution.N087 2 2 (by omega) (by decide)

/-- at07 (N045 sharpness): `k = 4` hyperplane annulus width `4` is EXACTLY SHARP — width `5` FAILS!
    Explicit 4-AP `(0,3), (1,2), (2,1), (3,0)` on hyperplane `x_0 + x_1 = 3` fits inside `[5, 10)` (width `5`). -/
theorem at07_k4_annulus_width5_fails :
    let a : Nat → Int := fun i => if i = 0 then 0 else 3
    let v : Nat → Int := fun i => if i = 0 then 1 else -1
    sumInt 2 v = 0 ∧
    (5 ≤ quadAlongAP 2 a v 0 ∧ quadAlongAP 2 a v 0 < 5 + 5) ∧
    (5 ≤ quadAlongAP 2 a v 1 ∧ quadAlongAP 2 a v 1 < 5 + 5) ∧
    (5 ≤ quadAlongAP 2 a v 2 ∧ quadAlongAP 2 a v 2 < 5 + 5) ∧
    (5 ≤ quadAlongAP 2 a v 3 ∧ quadAlongAP 2 a v 3 < 5 + 5) := by
  decide

/-- at08 (N046 sharpness): `k = 5` (`m = 2`) hyperplane annulus width `8` is EXACTLY SHARP — width `9` FAILS!
    Explicit 5-AP `(0,4), (1,3), (2,2), (3,1), (4,0)` has squared norms `[16, 10, 8, 10, 16] ⊆ [8, 17)` (width `9`). -/
theorem at08_k5_annulus_width9_fails :
    let a : Nat → Int := fun i => if i = 0 then 0 else 4
    let v : Nat → Int := fun i => if i = 0 then 1 else -1
    sumInt 2 v = 0 ∧
    quadAlongAP 2 a v 0 = 16 ∧ quadAlongAP 2 a v 1 = 10 ∧ quadAlongAP 2 a v 2 = 8 ∧
    quadAlongAP 2 a v 3 = 10 ∧ quadAlongAP 2 a v 4 = 16 := by
  decide

/-- at09 (N047 sharpness): `1` sphere CAN contain a 2-AP (so `2m + 1 = 3` cannot be lowered to `2m = 2`). -/
theorem at09_sphere_contains_2ap :
    let a : Nat → Int := fun i => if i = 0 then 0 else 1
    let v : Nat → Int := fun i => if i = 0 then 1 else -1
    quadAlongAP 2 a v 0 = 1 ∧ quadAlongAP 2 a v 1 = 1 := by
  decide

/-- at10 (N053 sharpness): `r_3(19) ≤ 7` is FALSE — `[0, 19)` admits an 8-element 3-AP-free set! -/
theorem at10_r3_19_cannot_be_7 :
    ∃ A : Nat → Bool, cardOn 19 A = 8 ∧ ¬ hasKAPIn 19 3 A := by
  let W : Nat → Bool := fun x => decide (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 14 ∨ x = 15 ∨ x = 17 ∨ x = 18)
  refine ⟨W, by decide, ?_⟩
  intro ⟨a, d, hd, hlt, hall⟩
  have h0 := hall 0 (by omega); have h1 := hall 1 (by omega); have h2 := hall 2 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1
  have hcheck : (List.range 19).all (fun x =>
      (List.range 19).all (fun step =>
        if 0 < step ∧ x + 2 * step < 19 then !(W x && W (x + step) && W (x + 2 * step)) else true)) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  have ha := hcheck a (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at ha
  have hd_chk := ha d (List.mem_range.mpr (by omega))
  have hcond : 0 < d ∧ a + 2 * d < 19 := ⟨hd, hlt⟩
  split at hd_chk
  · rw [h0, h1, h2] at hd_chk
    exact Bool.false_ne_true hd_chk
  · contradiction

/-- at11 (N072 sharpness): Ellenberg–Gijswijt `3 * trinomM3 n < 3^n` FAILS at `n = 3` (`30 ≥ 27`)! -/
theorem at11_ell_gijswijt_fails_n3 : ¬ (3 * trinomM3 3 < 3 ^ 3) := by decide

/-- at12 (N075 sharpness): Bruhat–Tits equilateral `valP p (2*d) = valP p d` FAILS for even prime `p = 2`! -/
theorem at12_padic_equilateral_fails_p2 : valP 2 (2 * 1) ≠ valP 2 1 := by
  have h1 : valP 2 1 = 0 := by unfold valP; simp
  have h2 : valP 2 (2 * 1) = 1 := by
    conv => lhs; unfold valP
    have hcond : 2 ≤ 2 ∧ 0 < 2 * 1 ∧ (2 * 1) % 2 = 0 := by decide
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hdiv : (2 * 1) / 2 = 1 := by decide
    rw [hdiv, h1]
  rw [h1, h2]; decide

/-- at13 (N082 sharpness): Sárközy QR-mod-5 set `sarkozyP5` FAILS at `N = 26` (`0 + 5^2 = 25`). -/
theorem at13_sarkozy_P5_breaks_at_26 : hasSqDiffIn 26 sarkozyP5 :=
  Solution.N082.2.2

/-- at14 (N097 sharpness): Van der Waerden `W(3, 2) ≤ 8` is FALSE — `[0, 8)` has a monochromatic-3-AP-free 2-coloring! -/
theorem at14_vdw_3_2_fails_at_N8 :
    let col : Nat → Nat := fun x => if x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 5 then 0 else 1
    (∀ x, x < 8 → col x < 2) ∧
    ¬ hasKAPIn 8 3 (fun x => decide (col x = 0)) ∧
    ¬ hasKAPIn 8 3 (fun x => decide (col x = 1)) := by
  let col : Nat → Nat := fun x => if x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 5 then 0 else 1
  refine ⟨fun x hx => by match x with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide | _ + 8 => omega, ?_, ?_⟩
  · intro ⟨a, d, hd, hlt, hall⟩
    have h0 := hall 0 (by omega); have h1 := hall 1 (by omega); have h2 := hall 2 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1
    have hcheck : (List.range 8).all (fun x => (List.range 8).all (fun s =>
        if 0 < s ∧ x + 2 * s < 8 then
          !(decide (col x = 0) && decide (col (x + s) = 0) && decide (col (x + 2 * s) = 0))
        else true)) = true := by decide
    rw [List.all_eq_true] at hcheck
    have ha := hcheck a (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at ha
    have hs := ha d (List.mem_range.mpr (by omega))
    have hcond : 0 < d ∧ a + 2 * d < 8 := ⟨hd, hlt⟩
    split at hs
    · have h0' : decide (col a = 0) = true := h0
      have h1' : decide (col (a + d) = 0) = true := h1
      have h2' : decide (col (a + 2 * d) = 0) = true := h2
      rw [h0', h1', h2'] at hs
      exact Bool.false_ne_true hs
    · contradiction
  · intro ⟨a, d, hd, hlt, hall⟩
    have h0 := hall 0 (by omega); have h1 := hall 1 (by omega); have h2 := hall 2 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1
    have hcheck : (List.range 8).all (fun x => (List.range 8).all (fun s =>
        if 0 < s ∧ x + 2 * s < 8 then
          !(decide (col x = 1) && decide (col (x + s) = 1) && decide (col (x + 2 * s) = 1))
        else true)) = true := by decide
    rw [List.all_eq_true] at hcheck
    have ha := hcheck a (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at ha
    have hs := ha d (List.mem_range.mpr (by omega))
    have hcond : 0 < d ∧ a + 2 * d < 8 := ⟨hd, hlt⟩
    split at hs
    · have h0' : decide (col a = 1) = true := h0
      have h1' : decide (col (a + d) = 1) = true := h1
      have h2' : decide (col (a + 2 * d) = 1) = true := h2
      rw [h0', h1', h2'] at hs
      exact Bool.false_ne_true hs
    · contradiction

/-- at15 (N098 sharpness): CRT cyclic product cardinality FAILS when `gcd(N1, N2) ≠ 1` (`N1 = N2 = 4`)! -/
theorem at15_crt_fails_non_coprime :
    let A : Nat → Bool := fun x => decide (x = 0)
    let B : Nat → Bool := fun x => decide (x = 1)
    cardOn (4 * 4) (crtSet 4 4 A B) ≠ cardOn 4 A * cardOn 4 B := by
  decide

end AdversarialTests
