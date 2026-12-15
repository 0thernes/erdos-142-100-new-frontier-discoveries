module

public import Frontier100.Core

/-!
# Frontier100.Part02_HigherOrderGowersK4K5 — Pillar 2 (N011–N020)
Upgrading Winning Fronts A02–A03 for k = 4 and k >= 5:
  - N011: Exact Integer Gowers U^4 Nonnegativity on Z/NZ
  - N012: Exact Constant-1 U^3 <= U^4 Monotonicity: (U^3)^2 <= N^3 * U^4
  - N013: Exact Universal Shift-Invariance of U^2, U^3, U^4 on Z/NZ
  - N014: Exact Universal Scaling Homogeneity of U^2 (c^4), U^3 (c^8), U^4 (c^{16})
  - N015: Exact Linear-Phase Invariance of U^2_xor & Quadratic-Phase Invariance of U^3_xor on F_2^m
  - N016: Exact All-n Cubic-Phase U^3-Blindness vs U^4-Detection on F_2^{3n}:
          U^3(cubic_n) = 1408^n ((11/32)^n -> 0) vs U^4(cubic_n) = (8^n)^5 (= 1!)
  - N017: Exact Constant-1 5-AP Generalized von Neumann Theorem on Z/NZ (all N > 1, gcd(6, N) = 1):
          (S_5)^16 <= N^{27} * M^{64} * U^4_Z(f_0)
  - N018: Exact Gowers–Cauchy–Schwarz Inequality for U^2 Inner Product
  - N019: Exact Cyclic k-AP Trivial Diagonal Count Floor (|A| <= T_k(A))
  - N020: Exact Gowers U^2_Z(1_A) = E_{Z/NZ}(A) Cyclic Additive Energy Identity

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
All theorems 100% zero-Mathlib and 100% choice-free (`[propext, Quot.sound]`).
-/

namespace Frontier100.Part02

@[expose] public section

open Frontier100

-- ============================================================================
-- Foundational Nonnegativity & U^2 <= U^3 Helper (Zero-Choice)
-- ============================================================================

theorem gowersU2_nonneg (N : Nat) (f : Nat → Int) : 0 ≤ gowersU2Z N f :=
  sumInt_nonneg (fun _ _ => int_sq_nonneg _)

theorem gowersU3_nonneg (N : Nat) (f : Nat → Int) : 0 ≤ gowersU3Z N f :=
  sumInt_nonneg (fun h1 _ => gowersU2_nonneg N (fun x => f x * f ((x + h1) % N)))

/-- N011: Exact Integer Gowers U^4 Cube Norm Nonnegativity on Z/NZ. -/
theorem n011_gowers_U4_nonneg (N : Nat) (f : Nat → Int) : 0 ≤ gowersU4Z N f :=
  sumInt_nonneg (fun h1 _ => gowersU3_nonneg N (fun x => f x * f ((x + h1) % N)))

private theorem gowersU2Z_eq_double_sum (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    gowersU2Z N f =
    sumInt N (fun h1 => sumInt N (fun h2 =>
      sumInt N (fun x => f x * f ((x + h1) % N) * f ((x + h2) % N) * f ((x + h1 + h2) % N)))) := by
  unfold gowersU2Z
  refine sumInt_congr (fun h1 _ => ?_)
  let s := sumInt N (fun x => f x * f ((x + h1) % N))
  have hexp : s * s = sumInt N (fun x => sumInt N (fun y =>
      (f x * f ((x + h1) % N)) * (f y * f ((y + h1) % N)))) := by
    change (sumInt N (fun x => f x * f ((x + h1) % N))) * s = _
    rw [← sumInt_mul_right]
    exact sumInt_congr (fun x _ => (sumInt_mul_left N _ _).symm)
  rw [hexp]
  have hshift : sumInt N (fun x => sumInt N (fun y =>
      (f x * f ((x + h1) % N)) * (f y * f ((y + h1) % N)))) =
      sumInt N (fun x => sumInt N (fun h2 =>
      f x * f ((x + h1) % N) * f ((x + h2) % N) * f ((x + h1 + h2) % N))) := by
    refine sumInt_congr (fun x _ => ?_)
    have hbij := sumInt_bij (N := N) (fun h2 => (x + h2) % N) (fun y => subMod N y x)
      (fun y => (f x * f ((x + h1) % N)) * (f y * f ((y + h1) % N)))
      (fun _ _ => Nat.mod_lt _ hN) (fun j _ => subMod_lt hN j x)
      (fun i hi => by rw [Nat.add_comm x i]; exact subMod_add_cancel hN hi)
      (fun j hj => by rw [Nat.add_comm x]; exact add_subMod_cancel hN hj)
    rw [← hbij]
    refine sumInt_congr (fun h2 _ => ?_)
    have hmod : ((x + h2) % N + h1) % N = (x + h1 + h2) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : x + h2 + h1 = x + h1 + h2 := by omega
      rw [this]
    rw [hmod, ← Int.mul_assoc]
  rw [hshift, sumInt_swap]

private theorem gowersU2_le_U3 (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    (gowersU2Z N f) * (gowersU2Z N f) ≤ ((N : Int) * (N : Int)) * gowersU3Z N f := by
  let g : Nat → Nat → Int := fun h1 h2 =>
    sumInt N (fun x => f x * f ((x + h1) % N) * f ((x + h2) % N) * f ((x + h1 + h2) % N))
  have hu2 : gowersU2Z N f = sumInt N (fun h1 => sumInt N (fun h2 => g h1 h2)) :=
    gowersU2Z_eq_double_sum N hN f
  have hu3 : gowersU3Z N f = sumInt N (fun h1 => sumInt N (fun h2 => g h1 h2 * g h1 h2)) := by
    unfold gowersU3Z gowersU2Z
    refine sumInt_congr (fun h1 _ => sumInt_congr (fun h2 _ => ?_))
    have heq : sumInt N (fun x =>
        (f x * f ((x + h1) % N)) * (f ((x + h2) % N) * f (((x + h2) % N + h1) % N))) = g h1 h2 := by
      refine sumInt_congr (fun x _ => ?_)
      have hmod : ((x + h2) % N + h1) % N = (x + h1 + h2) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x + h2 + h1 = x + h1 + h2 := by omega
        rw [this]
      rw [hmod, ← Int.mul_assoc]
    rw [heq]
  rw [hu2, hu3]
  have h1 := sumInt_sq_le N (fun h1 => sumInt N (fun h2 => g h1 h2))
  have h2 : sumInt N (fun h1 => (sumInt N (fun h2 => g h1 h2)) * (sumInt N (fun h2 => g h1 h2))) ≤
      sumInt N (fun h1 => (N : Int) * sumInt N (fun h2 => g h1 h2 * g h1 h2)) :=
    sumInt_le (fun h1 _ => sumInt_sq_le N (fun h2 => g h1 h2))
  rw [sumInt_mul_left] at h2
  have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg N)
  rw [← Int.mul_assoc] at h3
  exact Int.le_trans h1 h3

/-- N012: Exact Constant-1 Gowers U^3 <= U^4 Monotonicity on Z/NZ:
    `(gowersU3Z N f)^2 <= N^3 * gowersU4Z N f` for ALL `N > 0` and `f : Nat -> Int`. -/
theorem n012_gowers_U3_le_U4 (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    (gowersU3Z N f) * (gowersU3Z N f) ≤ (N : Int) ^ 3 * gowersU4Z N f := by
  unfold gowersU3Z gowersU4Z
  have h1 := sumInt_sq_le N (fun h1 => gowersU2Z N (fun x => f x * f ((x + h1) % N)))
  have h2 : sumInt N (fun h1 =>
      gowersU2Z N (fun x => f x * f ((x + h1) % N)) * gowersU2Z N (fun x => f x * f ((x + h1) % N))) ≤
      sumInt N (fun h1 =>
        ((N : Int) * (N : Int)) * gowersU3Z N (fun x => f x * f ((x + h1) % N))) :=
    sumInt_le (fun h1 _ => gowersU2_le_U3 N hN (fun x => f x * f ((x + h1) % N)))
  rw [sumInt_mul_left] at h2
  have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg N)
  have hN3 : (N : Int) * ((N : Int) * (N : Int)) = (N : Int) ^ 3 := by
    simp [Int.pow_succ, Int.mul_assoc]
  rw [← Int.mul_assoc, hN3] at h3
  exact Int.le_trans h1 h3

-- ============================================================================
-- N013 & N014: Universal Shift-Invariance & Scaling Homogeneity (U^2, U^3, U^4)
-- ============================================================================

theorem gowersU2Z_shift (N a : Nat) (hN : 0 < N) (f : Nat → Int) :
    gowersU2Z N (fun x => f ((x + a) % N)) = gowersU2Z N f := by
  unfold gowersU2Z
  refine sumInt_congr (fun h _ => ?_)
  have hinner : sumInt N (fun x => f ((x + a) % N) * f (((x + h) % N + a) % N)) =
      sumInt N (fun y => f y * f ((y + h) % N)) := by
    have hre : ∀ x, ((x + h) % N + a) % N = ((x + a) % N + h) % N := by
      intro x
      rw [Nat.add_mod ((x + h) % N), Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((x + a) % N), Nat.mod_mod, ← Nat.add_mod]
      have : x + h + a = x + a + h := by omega
      rw [this]
    rw [sumInt_congr (fun x _ => by rw [hre x])]
    exact sumInt_bij (N := N) (fun x => (x + a) % N) (fun y => subMod N y a)
      (fun y => f y * f ((y + h) % N))
      (fun _ _ => Nat.mod_lt _ hN) (fun y _ => subMod_lt hN y a)
      (fun _ hx => subMod_add_cancel hN hx) (fun _ hy => add_subMod_cancel hN hy)
  rw [hinner]

theorem gowersU3Z_shift (N a : Nat) (hN : 0 < N) (f : Nat → Int) :
    gowersU3Z N (fun x => f ((x + a) % N)) = gowersU3Z N f := by
  unfold gowersU3Z
  refine sumInt_congr (fun h1 _ => ?_)
  have hre : (fun x => f ((x + a) % N) * f (((x + h1) % N + a) % N)) =
      (fun x => (fun y => f y * f ((y + h1) % N)) ((x + a) % N)) := by
    funext x
    have : ((x + h1) % N + a) % N = ((x + a) % N + h1) % N := by
      rw [Nat.add_mod ((x + h1) % N), Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((x + a) % N), Nat.mod_mod, ← Nat.add_mod]
      have : x + h1 + a = x + a + h1 := by omega
      rw [this]
    rw [this]
  rw [hre]
  exact gowersU2Z_shift N a hN (fun y => f y * f ((y + h1) % N))

/-- N013: Exact Universal Shift-Invariance of Gowers U^2, U^3, and U^4 on Z/NZ. -/
theorem n013_gowers_shift_invariance (N a : Nat) (hN : 0 < N) (f : Nat → Int) :
    gowersU2Z N (fun x => f ((x + a) % N)) = gowersU2Z N f ∧
    gowersU3Z N (fun x => f ((x + a) % N)) = gowersU3Z N f ∧
    gowersU4Z N (fun x => f ((x + a) % N)) = gowersU4Z N f := by
  refine ⟨gowersU2Z_shift N a hN f, gowersU3Z_shift N a hN f, ?_⟩
  unfold gowersU4Z
  refine sumInt_congr (fun h1 _ => ?_)
  have hre : (fun x => f ((x + a) % N) * f (((x + h1) % N + a) % N)) =
      (fun x => (fun y => f y * f ((y + h1) % N)) ((x + a) % N)) := by
    funext x
    have : ((x + h1) % N + a) % N = ((x + a) % N + h1) % N := by
      rw [Nat.add_mod ((x + h1) % N), Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((x + a) % N), Nat.mod_mod, ← Nat.add_mod]
      have : x + h1 + a = x + a + h1 := by omega
      rw [this]
    rw [this]
  rw [hre]
  exact gowersU3Z_shift N a hN (fun y => f y * f ((y + h1) % N))

theorem gowersU2Z_scale (N : Nat) (c : Int) (f : Nat → Int) :
    gowersU2Z N (fun x => c * f x) = c ^ 4 * gowersU2Z N f := by
  unfold gowersU2Z
  rw [← sumInt_mul_left]
  refine sumInt_congr (fun h _ => ?_)
  have hinner : sumInt N (fun x => (c * f x) * (c * f ((x + h) % N))) =
      (c * c) * sumInt N (fun x => f x * f ((x + h) % N)) := by
    rw [← sumInt_mul_left]
    refine sumInt_congr (fun x _ => ?_)
    rw [Int.mul_assoc, ← Int.mul_assoc (f x) c, Int.mul_comm (f x) c, Int.mul_assoc c (f x), ← Int.mul_assoc]
  rw [hinner]
  let s := sumInt N (fun x => f x * f ((x + h) % N))
  change ((c * c) * s) * ((c * c) * s) = c ^ 4 * (s * s)
  have hc4 : (c * c) * (c * c) = c ^ 4 := by simp [Int.pow_succ, Int.mul_assoc]
  rw [← hc4, Int.mul_assoc, ← Int.mul_assoc s (c * c) s, Int.mul_comm s (c * c),
      Int.mul_assoc (c * c) s s, ← Int.mul_assoc]

theorem gowersU3Z_scale (N : Nat) (c : Int) (f : Nat → Int) :
    gowersU3Z N (fun x => c * f x) = c ^ 8 * gowersU3Z N f := by
  unfold gowersU3Z
  rw [← sumInt_mul_left]
  refine sumInt_congr (fun h1 _ => ?_)
  have hre : (fun x => (c * f x) * (c * f ((x + h1) % N))) =
      (fun x => (c * c) * (f x * f ((x + h1) % N))) := by
    funext x
    rw [Int.mul_assoc, ← Int.mul_assoc (f x) c, Int.mul_comm (f x) c, Int.mul_assoc c (f x), ← Int.mul_assoc]
  rw [hre, gowersU2Z_scale, int_sq_eq_pow2, ← Int.pow_mul]

/-- N014: Exact Universal Scaling Homogeneity of Gowers U^2 (c^4), U^3 (c^8), U^4 (c^16). -/
theorem n014_gowers_scaling_homogeneity (N : Nat) (c : Int) (f : Nat → Int) :
    gowersU2Z N (fun x => c * f x) = c ^ 4 * gowersU2Z N f ∧
    gowersU3Z N (fun x => c * f x) = c ^ 8 * gowersU3Z N f ∧
    gowersU4Z N (fun x => c * f x) = c ^ 16 * gowersU4Z N f := by
  refine ⟨gowersU2Z_scale N c f, gowersU3Z_scale N c f, ?_⟩
  unfold gowersU4Z
  rw [← sumInt_mul_left]
  refine sumInt_congr (fun h1 _ => ?_)
  have hre : (fun x => (c * f x) * (c * f ((x + h1) % N))) =
      (fun x => (c * c) * (f x * f ((x + h1) % N))) := by
    funext x
    rw [Int.mul_assoc, ← Int.mul_assoc (f x) c, Int.mul_comm (f x) c, Int.mul_assoc c (f x), ← Int.mul_assoc]
  rw [hre, gowersU3Z_scale, int_sq_eq_pow2, ← Int.pow_mul]

-- ============================================================================
-- N015: Exact Linear-Phase Invariance of U^2_xor & Quadratic-Phase Invariance of U^3_xor
-- ============================================================================

/-- Sign character `chi : Nat -> Int` obeying `chi(x) * chi(x) = 1` and `chi(x ^^^ h) = chi(x) * chi(h)`. -/
def isLinearCharXor (chi : Nat → Int) : Prop :=
  (∀ x, chi x * chi x = 1) ∧ (∀ x h, chi (x ^^^ h) = chi x * chi h)

/-- Quadratic phase `q : Nat -> Int` whose discrete derivative `q(x) * q(x ^^^ h)` is a linear char in `x` up to sign! -/
def isQuadraticPhaseXor (q : Nat → Int) : Prop :=
  (∀ x, q x * q x = 1) ∧
  (∀ h, ∃ (c : Int) (chi : Nat → Int), c * c = 1 ∧ isLinearCharXor chi ∧
    ∀ x, q x * q (x ^^^ h) = c * chi x)

theorem gowersU2Xor_linear_phase (M : Nat) (f chi : Nat → Int) (hlin : isLinearCharXor chi) :
    gowersU2Xor M (fun x => chi x * f x) = gowersU2Xor M f := by
  unfold gowersU2Xor
  refine sumInt_congr (fun h _ => ?_)
  have hinner : sumInt M (fun x => (chi x * f x) * (chi (x ^^^ h) * f (x ^^^ h))) =
      chi h * sumInt M (fun x => f x * f (x ^^^ h)) := by
    rw [← sumInt_mul_left]
    refine sumInt_congr (fun x _ => ?_)
    have hch : chi x * chi (x ^^^ h) = chi h := by
      rw [hlin.2 x h, ← Int.mul_assoc, hlin.1 x, Int.one_mul]
    calc (chi x * f x) * (chi (x ^^^ h) * f (x ^^^ h))
      _ = (chi x * chi (x ^^^ h)) * (f x * f (x ^^^ h)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (f x), Int.mul_comm (f x) (chi (x ^^^ h)),
              Int.mul_assoc (chi (x ^^^ h)), ← Int.mul_assoc]
      _ = chi h * (f x * f (x ^^^ h)) := by rw [hch]
  rw [hinner]
  let s := sumInt M (fun x => f x * f (x ^^^ h))
  change (chi h * s) * (chi h * s) = s * s
  calc (chi h * s) * (chi h * s)
    _ = (chi h * chi h) * (s * s) := by
        rw [Int.mul_assoc, ← Int.mul_assoc s (chi h) s, Int.mul_comm s (chi h),
            Int.mul_assoc (chi h) s s, ← Int.mul_assoc]
    _ = 1 * (s * s) := by rw [hlin.1 h]
    _ = s * s := Int.one_mul _

/-- N015: Linear-phase invariance of `U^2_xor` AND quadratic-phase invariance of `U^3_xor` on `F_2^m`. -/
theorem n015_gowers_xor_phase_invariance (M : Nat) (f chi q : Nat → Int)
    (hlin : isLinearCharXor chi) (hquad : isQuadraticPhaseXor q) :
    gowersU2Xor M (fun x => chi x * f x) = gowersU2Xor M f ∧
    gowersU3Xor M (fun x => q x * f x) = gowersU3Xor M f := by
  refine ⟨gowersU2Xor_linear_phase M f chi hlin, ?_⟩
  unfold gowersU3Xor
  refine sumInt_congr (fun h1 _ => ?_)
  rcases hquad.2 h1 with ⟨c, ch, hc2, hch_lin, hderiv⟩
  have hre : (fun x => (q x * f x) * (q (x ^^^ h1) * f (x ^^^ h1))) =
      (fun x => c * (ch x * (f x * f (x ^^^ h1)))) := by
    funext x
    calc (q x * f x) * (q (x ^^^ h1) * f (x ^^^ h1))
      _ = (q x * q (x ^^^ h1)) * (f x * f (x ^^^ h1)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (f x), Int.mul_comm (f x) (q (x ^^^ h1)),
              Int.mul_assoc (q (x ^^^ h1)), ← Int.mul_assoc]
      _ = (c * ch x) * (f x * f (x ^^^ h1)) := by rw [hderiv x]
      _ = c * (ch x * (f x * f (x ^^^ h1))) := Int.mul_assoc _ _ _
  rw [hre]
  have hscale : gowersU2Xor M (fun x => c * (ch x * (f x * f (x ^^^ h1)))) =
      gowersU2Xor M (fun x => ch x * (f x * f (x ^^^ h1))) := by
    unfold gowersU2Xor
    refine sumInt_congr (fun h2 _ => ?_)
    have hpt : ∀ x, (c * (ch x * (f x * f (x ^^^ h1)))) *
          (c * (ch (x ^^^ h2) * (f (x ^^^ h2) * f ((x ^^^ h2) ^^^ h1)))) =
        (ch x * (f x * f (x ^^^ h1))) *
          (ch (x ^^^ h2) * (f (x ^^^ h2) * f ((x ^^^ h2) ^^^ h1))) := by
      intro x
      let u := ch x * (f x * f (x ^^^ h1))
      let v := ch (x ^^^ h2) * (f (x ^^^ h2) * f ((x ^^^ h2) ^^^ h1))
      change (c * u) * (c * v) = u * v
      calc (c * u) * (c * v)
        _ = (c * c) * (u * v) := by
            rw [Int.mul_assoc, ← Int.mul_assoc u c v, Int.mul_comm u c, Int.mul_assoc c u v, ← Int.mul_assoc]
        _ = 1 * (u * v) := by rw [hc2]
        _ = u * v := Int.one_mul _
    rw [sumInt_congr (fun x _ => hpt x)]
  rw [hscale]
  exact gowersU2Xor_linear_phase M (fun x => f x * f (x ^^^ h1)) ch hch_lin

-- ============================================================================
-- N016: Exact All-n Cubic-Phase U^3-Blindness vs U^4-Detection on F_2^{3n}
-- ============================================================================

def cubicBase (u : Nat) : Int := if u % 8 == 7 then -1 else 1

def cubicFn : Nat → Nat → Int
  | 0, _ => 1
  | n + 1, x => cubicBase (x % 8) * cubicFn n (x / 8)

def tensor8 (g h : Nat → Int) (x : Nat) : Int := g (x % 8) * h (x / 8)

private theorem xor_mul8_add (q1 r1 q2 r2 : Nat) (hr1 : r1 < 8) (hr2 : r2 < 8) :
    (8 * q1 + r1) ^^^ (8 * q2 + r2) = 8 * (q1 ^^^ q2) + (r1 ^^^ r2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  have hdecomp : ∀ q r, r < 8 → (8 * q + r).testBit i =
      if i < 3 then r.testBit i else q.testBit (i - 3) := by
    intro q r hr
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hi : i < 3
    · simp only [hi, ite_true]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv8 : 8 = 2 ^ i * (2 * 2 ^ (2 - i)) := by
        match i with | 0 => rfl | 1 => rfl | 2 => rfl
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      have hdiv : (8 * q + r) / 2 ^ i = r / 2 ^ i + 2 * (2 ^ (2 - i) * q) := by
        have hre : 8 * q + r = r + 2 ^ i * (2 * (2 ^ (2 - i) * q)) := by
          rw [Nat.add_comm (8 * q) r, hdiv8]
          rw [Nat.mul_assoc (2 ^ i), Nat.mul_assoc 2]
        rw [hre, Nat.add_mul_div_left _ _ hpos]
      rw [hdiv, Nat.add_mul_mod_self_left]
    · simp only [hi, ite_false]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hi3 : i = 3 + (i - 3) := by omega
      have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
        conv => lhs; rw [hi3]
        rw [Nat.pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hq : (8 * q + r) / 8 = q := by
        rw [Nat.add_comm, Nat.mul_comm 8 q, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [hq]
  have hrx : r1 ^^^ r2 < 8 := Nat.xor_lt_two_pow (n := 3) hr1 hr2
  rw [hdecomp q1 r1 hr1, hdecomp q2 r2 hr2, hdecomp (q1 ^^^ q2) (r1 ^^^ r2) hrx]
  by_cases hi : i < 3
  · simp [hi, Nat.testBit_xor]
  · simp [hi, Nat.testBit_xor]

private theorem sumInt_mul8_split (M : Nat) (f : Nat → Int) :
    sumInt (8 * M) f = sumInt M (fun q => sumInt 8 (fun r => f (8 * q + r))) := by
  induction M with
  | zero => simp [sumInt]
  | succ k ih =>
    have hmul : 8 * (k + 1) = 8 * k + 8 := by omega
    rw [hmul, sumInt_add_split, ih]
    rfl

private theorem sumInt_tensor8 (M : Nat) (g h : Nat → Int) :
    sumInt (8 * M) (tensor8 g h) = sumInt 8 g * sumInt M h := by
  rw [sumInt_mul8_split]
  have hinner : ∀ q, q < M →
      sumInt 8 (fun r => tensor8 g h (8 * q + r)) = sumInt 8 g * h q := by
    intro q _
    rw [← sumInt_mul_right]
    refine sumInt_congr (fun r hr => ?_)
    unfold tensor8
    have hm : (8 * q + r) % 8 = r := by
      rw [Nat.add_comm, Nat.mul_comm 8 q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hd : (8 * q + r) / 8 = q := by
      rw [Nat.add_comm, Nat.mul_comm 8 q, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hr, Nat.zero_add]
    rw [hm, hd]
  rw [sumInt_congr hinner, sumInt_mul_left]

private theorem tensor8_deriv (g h : Nat → Int) (q' r' : Nat) (hr' : r' < 8) :
    ∀ x, tensor8 g h x * tensor8 g h (x ^^^ (8 * q' + r')) =
      tensor8 (fun r => g r * g (r ^^^ r')) (fun q => h q * h (q ^^^ q')) x := by
  intro x
  let q := x / 8
  let r := x % 8
  have hr : r < 8 := Nat.mod_lt x (by omega)
  have hx : x = 8 * q + r := by omega
  have hxor : x ^^^ (8 * q' + r') = 8 * (q ^^^ q') + (r ^^^ r') := by
    conv => lhs; rw [hx]
    exact xor_mul8_add q r q' r' hr hr'
  have hrx : r ^^^ r' < 8 := Nat.xor_lt_two_pow (n := 3) hr hr'
  have hm : (x ^^^ (8 * q' + r')) % 8 = r ^^^ r' := by
    rw [hxor, Nat.add_comm, Nat.mul_comm 8 (q ^^^ q'), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrx]
  have hd : (x ^^^ (8 * q' + r')) / 8 = q ^^^ q' := by
    rw [hxor, Nat.add_comm, Nat.mul_comm 8 (q ^^^ q'), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hrx, Nat.zero_add]
  unfold tensor8
  rw [hm, hd]
  change (g r * h q) * (g (r ^^^ r') * h (q ^^^ q')) = (g r * g (r ^^^ r')) * (h q * h (q ^^^ q'))
  rw [Int.mul_assoc, ← Int.mul_assoc (h q), Int.mul_comm (h q) (g (r ^^^ r')),
      Int.mul_assoc (g (r ^^^ r')), ← Int.mul_assoc]

private theorem gowersU2Xor_tensor8 (M : Nat) (g h : Nat → Int) :
    gowersU2Xor (8 * M) (tensor8 g h) = gowersU2Xor 8 g * gowersU2Xor M h := by
  conv => lhs; unfold gowersU2Xor
  rw [sumInt_mul8_split]
  have hq : ∀ q', q' < M →
      sumInt 8 (fun r' =>
        let s := sumInt (8 * M) (fun x => tensor8 g h x * tensor8 g h (x ^^^ (8 * q' + r')))
        s * s) =
      gowersU2Xor 8 g * (sumInt M (fun q => h q * h (q ^^^ q')) * sumInt M (fun q => h q * h (q ^^^ q'))) := by
    intro q' _
    unfold gowersU2Xor
    rw [← sumInt_mul_right]
    refine sumInt_congr (fun r' hr' => ?_)
    have hsum : sumInt (8 * M) (fun x => tensor8 g h x * tensor8 g h (x ^^^ (8 * q' + r'))) =
        sumInt 8 (fun r => g r * g (r ^^^ r')) * sumInt M (fun q => h q * h (q ^^^ q')) := by
      rw [sumInt_congr (fun x _ => tensor8_deriv g h q' r' hr' x)]
      exact sumInt_tensor8 M _ _
    rw [hsum]
    let A := sumInt 8 (fun r => g r * g (r ^^^ r'))
    let B := sumInt M (fun q => h q * h (q ^^^ q'))
    change (A * B) * (A * B) = (A * A) * (B * B)
    rw [Int.mul_assoc, ← Int.mul_assoc B A B, Int.mul_comm B A, Int.mul_assoc A B B, ← Int.mul_assoc]
  rw [sumInt_congr hq, sumInt_mul_left]
  rfl

private theorem gowersU3Xor_tensor8 (M : Nat) (g h : Nat → Int) :
    gowersU3Xor (8 * M) (tensor8 g h) = gowersU3Xor 8 g * gowersU3Xor M h := by
  conv => lhs; unfold gowersU3Xor
  rw [sumInt_mul8_split]
  have hq : ∀ q', q' < M →
      sumInt 8 (fun r' => gowersU2Xor (8 * M) (fun x => tensor8 g h x * tensor8 g h (x ^^^ (8 * q' + r')))) =
      gowersU3Xor 8 g * gowersU2Xor M (fun q => h q * h (q ^^^ q')) := by
    intro q' _
    unfold gowersU3Xor
    rw [← sumInt_mul_right]
    refine sumInt_congr (fun r' hr' => ?_)
    have hfun : (fun x => tensor8 g h x * tensor8 g h (x ^^^ (8 * q' + r'))) =
        tensor8 (fun r => g r * g (r ^^^ r')) (fun q => h q * h (q ^^^ q')) :=
      funext (tensor8_deriv g h q' r' hr')
    rw [hfun]
    exact gowersU2Xor_tensor8 M _ _
  rw [sumInt_congr hq, sumInt_mul_left]
  rfl

private theorem gowersU4Xor_tensor8 (M : Nat) (g h : Nat → Int) :
    gowersU4Xor (8 * M) (tensor8 g h) = gowersU4Xor 8 g * gowersU4Xor M h := by
  conv => lhs; unfold gowersU4Xor
  rw [sumInt_mul8_split]
  have hq : ∀ q', q' < M →
      sumInt 8 (fun r' => gowersU3Xor (8 * M) (fun x => tensor8 g h x * tensor8 g h (x ^^^ (8 * q' + r')))) =
      gowersU4Xor 8 g * gowersU3Xor M (fun q => h q * h (q ^^^ q')) := by
    intro q' _
    unfold gowersU4Xor
    rw [← sumInt_mul_right]
    refine sumInt_congr (fun r' hr' => ?_)
    have hfun : (fun x => tensor8 g h x * tensor8 g h (x ^^^ (8 * q' + r'))) =
        tensor8 (fun r => g r * g (r ^^^ r')) (fun q => h q * h (q ^^^ q')) :=
      funext (tensor8_deriv g h q' r' hr')
    rw [hfun]
    exact gowersU3Xor_tensor8 M _ _
  rw [sumInt_congr hq, sumInt_mul_left]
  rfl

private theorem cubicBase_U3 : gowersU3Xor 8 cubicBase = 1408 := by decide

private theorem cubicBase_U4 : gowersU4Xor 8 cubicBase = 32768 := by
  have h0 : gowersU3Xor 8 (fun x => cubicBase x * cubicBase (x ^^^ 0)) = 4096 := by decide
  have h1 : gowersU3Xor 8 (fun x => cubicBase x * cubicBase (x ^^^ 1)) = 4096 := by decide
  have h2 : gowersU3Xor 8 (fun x => cubicBase x * cubicBase (x ^^^ 2)) = 4096 := by decide
  have h3 : gowersU3Xor 8 (fun x => cubicBase x * cubicBase (x ^^^ 3)) = 4096 := by decide
  have h4 : gowersU3Xor 8 (fun x => cubicBase x * cubicBase (x ^^^ 4)) = 4096 := by decide
  have h5 : gowersU3Xor 8 (fun x => cubicBase x * cubicBase (x ^^^ 5)) = 4096 := by decide
  have h6 : gowersU3Xor 8 (fun x => cubicBase x * cubicBase (x ^^^ 6)) = 4096 := by decide
  have h7 : gowersU3Xor 8 (fun x => cubicBase x * cubicBase (x ^^^ 7)) = 4096 := by decide
  unfold gowersU4Xor
  simp only [sumInt, h0, h1, h2, h3, h4, h5, h6, h7]
  decide

/-- N016: Exact All-`n` Cubic-Phase `U^3`-Blindness vs `U^4`-Detection on `F_2^{3n}` (k = 5 Obstruction!):
    For EVERY `n : Nat`, `U^3(cubic_n) = 1408^n` (normalized `(11/32)^n -> 0`) while
    `U^4(cubic_n) = (8^n)^5` (normalized `= 1` identically!). -/
theorem n016_cubic_phase_U3_vs_U4_all_n (n : Nat) :
    gowersU3Xor (8 ^ n) (cubicFn n) = (1408 : Int) ^ n ∧
    gowersU4Xor (8 ^ n) (cubicFn n) = ((8 ^ n : Nat) : Int) ^ 5 := by
  induction n with
  | zero =>
    constructor <;> decide
  | succ k ih =>
    have h8 : 8 ^ (k + 1) = 8 * 8 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hfn : cubicFn (k + 1) = tensor8 cubicBase (cubicFn k) := by
      funext x; rfl
    rw [h8, hfn]
    constructor
    · rw [gowersU3Xor_tensor8, cubicBase_U3, ih.1, Int.pow_succ, Int.mul_comm]
    · rw [gowersU4Xor_tensor8, cubicBase_U4, ih.2]
      have hcast : ((8 * 8 ^ k : Nat) : Int) ^ 5 = (32768 : Int) * ((8 ^ k : Nat) : Int) ^ 5 := by
        rw [Int.natCast_mul, Int.mul_pow]
        rfl
      exact hcast.symm

-- ============================================================================
-- N017: Exact Constant-1 5-AP Generalized von Neumann Theorem on Z/NZ!
-- ============================================================================

def sum3AP (N : Nat) (f0 f1 f2 : Nat → Int) : Int :=
  sumInt N (fun x => sumInt N (fun d => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N)))

def sum4AP (N : Nat) (f0 f1 f2 f3 : Nat → Int) : Int :=
  sumInt N (fun x => sumInt N (fun d =>
    f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)))

def sum5AP (N : Nat) (f0 f1 f2 f3 f4 : Nat → Int) : Int :=
  sumInt N (fun x => sumInt N (fun d =>
    f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N) * f4 ((x + 4 * d) % N)))

private theorem gcd4_of_gcd2 {N : Nat} (hodd : Nat.gcd 2 N = 1) : Nat.gcd 4 N = 1 := by
  have h1 : N % 2 = 1 := by
    have : Nat.gcd 2 N = Nat.gcd (N % 2) 2 := Nat.gcd_rec 2 N
    rw [hodd] at this
    match hm : N % 2 with
    | 0 => rw [hm] at this; simp at this
    | 1 => rfl
    | k + 2 => have := Nat.mod_lt N (by omega : 0 < 2); omega
  have h4 : N % 4 = 1 ∨ N % 4 = 3 := by omega
  have hrec : Nat.gcd 4 N = Nat.gcd (N % 4) 4 := Nat.gcd_rec 4 N
  rw [hrec]
  rcases h4 with h | h <;> rw [h] <;> decide

private theorem gvn3_exact {N : Nat} (hN : 1 < N) (hodd : Nat.gcd 2 N = 1)
    (M : Int) (f0 f1 f2 : Nat → Int)
    (hf1 : ∀ x, x < N → f1 x * f1 x ≤ M * M)
    (hf2 : ∀ x, x < N → f2 x * f2 x ≤ M * M) :
    (sum3AP N f0 f1 f2) ^ 4 ≤ (N : Int) ^ 5 * M ^ 8 * gowersU2Z N f0 := by
  have hNpos : 0 < N := by omega
  have hN_nn : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
  have hM2_nn : 0 ≤ M * M := int_sq_nonneg M
  have hstep1 : sum3AP N f0 f1 f2 =
      sumInt N (fun u => f2 u * sumInt N (fun d => f0 (subMod N u (2 * d)) * f1 (subMod N u d))) := by
    unfold sum3AP; rw [sumInt_swap]
    have hinner : ∀ d, d < N →
        sumInt N (fun x => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N)) =
        sumInt N (fun u => f2 u * (f0 (subMod N u (2 * d)) * f1 (subMod N u d))) := by
      intro d _
      have hbij := sumInt_bij (N := N) (fun x => (x + 2 * d) % N) (fun u => subMod N u (2 * d))
        (fun u => f2 u * (f0 (subMod N u (2 * d)) * f1 (subMod N u d)))
        (fun _ _ => Nat.mod_lt _ hNpos) (fun j _ => subMod_lt hNpos j (2 * d))
        (fun _ hi => subMod_add_cancel hNpos hi) (fun _ hj => add_subMod_cancel hNpos hj)
      rw [← hbij]
      refine sumInt_congr (fun x hx => ?_)
      have hx0 : subMod N ((x + 2 * d) % N) (2 * d) = x := subMod_add_cancel hNpos hx
      have hx1 : subMod N ((x + 2 * d) % N) d = (x + d) % N := by
        simpa [Nat.one_mul] using subMod_add_mul_sub (x := x) (c := 2) (k := 1) (d := d) hNpos (by omega)
      rw [hx0, hx1, Int.mul_comm]
    rw [sumInt_congr hinner, sumInt_swap]
    exact sumInt_congr (fun u _ => sumInt_mul_left N (f2 u) _)
  have hcs1 := cauchy_schwarz_int N f2 (fun u => sumInt N (fun d => f0 (subMod N u (2 * d)) * f1 (subMod N u d)))
  rw [← hstep1] at hcs1
  have hf2_sum : sumInt N (fun u => f2 u * f2 u) ≤ (N : Int) * (M * M) := by
    have := sumInt_le (n := N) (f := fun u => f2 u * f2 u) (g := fun _ => M * M) hf2
    rwa [sumInt_const] at this
  let innerSum := sumInt N (fun u =>
    let s := sumInt N (fun d => f0 (subMod N u (2 * d)) * f1 (subMod N u d))
    s * s)
  have hinner_nn : 0 ≤ innerSum := sumInt_nonneg (fun _ _ => int_sq_nonneg _)
  have hbd1 : (sum3AP N f0 f1 f2) * (sum3AP N f0 f1 f2) ≤ ((N : Int) * (M * M)) * innerSum :=
    Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_right hf2_sum hinner_nn)
  have hinner_eq : innerSum =
      sumInt N (fun h =>
        (sumInt N (fun y => f1 y * f1 ((y + h) % N))) *
        (sumInt N (fun z => f0 z * f0 ((z + (2 * h) % N) % N)))) := by
    have h1 : innerSum = sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun d2 =>
        (f0 (subMod N u (2 * d1)) * f1 (subMod N u d1)) *
        (f0 (subMod N u (2 * d2)) * f1 (subMod N u d2))))) := by
      refine sumInt_congr (fun u _ => ?_)
      let su := sumInt N (fun d => f0 (subMod N u (2 * d)) * f1 (subMod N u d))
      change (sumInt N _) * su = _
      rw [← sumInt_mul_right]
      exact sumInt_congr (fun d1 _ => (sumInt_mul_left N _ _).symm)
    rw [h1]
    have h2 : sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun d2 =>
        (f0 (subMod N u (2 * d1)) * f1 (subMod N u d1)) *
        (f0 (subMod N u (2 * d2)) * f1 (subMod N u d2))))) =
        sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun h =>
        (f1 (subMod N u d1) * f1 ((subMod N u d1 + h) % N)) *
        (f0 (subMod N u (2 * d1)) * f0 ((subMod N u (2 * d1) + (2 * h) % N) % N))))) := by
      refine sumInt_congr (fun u _ => sumInt_congr (fun d1 _ => ?_))
      have hbij := sumInt_bij (N := N) (fun h => subMod N d1 h) (fun d2 => subMod N d1 d2)
        (fun d2 => (f0 (subMod N u (2 * d1)) * f1 (subMod N u d1)) *
                   (f0 (subMod N u (2 * d2)) * f1 (subMod N u d2)))
        (fun i _ => subMod_lt hNpos d1 i) (fun j _ => subMod_lt hNpos d1 j)
        (fun _ hi => subMod_inv_invol hNpos hi) (fun _ hj => subMod_inv_invol hNpos hj)
      rw [← hbij]
      refine sumInt_congr (fun h _ => ?_)
      have hm1 : subMod N u (subMod N d1 h) = (subMod N u d1 + h) % N := by
        simpa [Nat.one_mul] using subMod_mul_shift (u := u) (c := 1) (d1 := d1) (h1 := h) hNpos
      have hm2 : subMod N u (2 * subMod N d1 h) = (subMod N u (2 * d1) + (2 * h) % N) % N := by
        rw [subMod_mul_shift hNpos]
        conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hm1, hm2]
      let a := f0 (subMod N u (2 * d1))
      let b := f1 (subMod N u d1)
      let c := f0 ((subMod N u (2 * d1) + (2 * h) % N) % N)
      let e := f1 ((subMod N u d1 + h) % N)
      change (a * b) * (c * e) = (b * e) * (a * c)
      rw [Int.mul_assoc, ← Int.mul_assoc b c e, Int.mul_comm b c, Int.mul_assoc c b e,
          ← Int.mul_assoc a c (b * e), Int.mul_comm (a * c) (b * e)]
    rw [h2]
    have hsw1 : sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun h =>
        (f1 (subMod N u d1) * f1 ((subMod N u d1 + h) % N)) *
        (f0 (subMod N u (2 * d1)) * f0 ((subMod N u (2 * d1) + (2 * h) % N) % N))))) =
        sumInt N (fun h => sumInt N (fun d1 => sumInt N (fun u =>
        (f1 (subMod N u d1) * f1 ((subMod N u d1 + h) % N)) *
        (f0 (subMod N u (2 * d1)) * f0 ((subMod N u (2 * d1) + (2 * h) % N) % N))))) := by
      rw [sumInt_swap]; rw [sumInt_congr (fun d1 _ => sumInt_swap N N _)]; rw [sumInt_swap]
    rw [hsw1]
    refine sumInt_congr (fun h _ => ?_)
    have hre_u : sumInt N (fun d1 => sumInt N (fun u =>
        (f1 (subMod N u d1) * f1 ((subMod N u d1 + h) % N)) *
        (f0 (subMod N u (2 * d1)) * f0 ((subMod N u (2 * d1) + (2 * h) % N) % N)))) =
        sumInt N (fun d1 => sumInt N (fun y =>
        (f1 y * f1 ((y + h) % N)) *
        (f0 (subMod N y d1) * f0 ((subMod N y d1 + (2 * h) % N) % N)))) := by
      refine sumInt_congr (fun d1 _ => ?_)
      have hbij := sumInt_bij (N := N) (fun y => (y + d1) % N) (fun u => subMod N u d1)
        (fun u => (f1 (subMod N u d1) * f1 ((subMod N u d1 + h) % N)) *
                  (f0 (subMod N u (2 * d1)) * f0 ((subMod N u (2 * d1) + (2 * h) % N) % N)))
        (fun _ _ => Nat.mod_lt _ hNpos) (fun j _ => subMod_lt hNpos j d1)
        (fun _ hi => subMod_add_cancel hNpos hi) (fun _ hj => add_subMod_cancel hNpos hj)
      rw [← hbij]
      refine sumInt_congr (fun y hy => ?_)
      have hy1 : subMod N ((y + d1) % N) d1 = y := subMod_add_cancel hNpos hy
      have hy2 : subMod N ((y + d1) % N) (2 * d1) = subMod N y d1 := by
        have hlt : subMod N ((y + d1) % N) (2 * d1) < N := subMod_lt hNpos _ _
        have hlt2 : subMod N y d1 < N := subMod_lt hNpos _ _
        rw [← Nat.mod_eq_of_lt hlt, ← Nat.mod_eq_of_lt hlt2]
        apply mod_eq_of_int_emod_eq
        rw [int_subMod_emod hNpos, int_subMod_emod hNpos, Int.natCast_emod,
            Int.sub_emod, Int.emod_emod, ← Int.sub_emod, Int.natCast_add, Int.natCast_mul]
        congr 1; omega
      rw [hy1, hy2]
    rw [hre_u, sumInt_swap]
    have hre_z : sumInt N (fun y => sumInt N (fun d1 =>
        (f1 y * f1 ((y + h) % N)) *
        (f0 (subMod N y d1) * f0 ((subMod N y d1 + (2 * h) % N) % N)))) =
        sumInt N (fun y =>
          (f1 y * f1 ((y + h) % N)) *
          sumInt N (fun z => f0 z * f0 ((z + (2 * h) % N) % N))) := by
      refine sumInt_congr (fun y _ => ?_)
      rw [sumInt_mul_left]; congr 1
      exact sumInt_bij (N := N) (fun d1 => subMod N y d1) (fun z => subMod N y z)
        (fun z => f0 z * f0 ((z + (2 * h) % N) % N))
        (fun i _ => subMod_lt hNpos y i) (fun j _ => subMod_lt hNpos y j)
        (fun _ hi => subMod_inv_invol hNpos hi) (fun _ hj => subMod_inv_invol hNpos hj)
    rw [hre_z, sumInt_mul_right]
  have hcs2 := cauchy_schwarz_int N
    (fun h => sumInt N (fun y => f1 y * f1 ((y + h) % N)))
    (fun h => sumInt N (fun z => f0 z * f0 ((z + (2 * h) % N) % N)))
  rw [← hinner_eq] at hcs2
  have hf1_bd : sumInt N (fun h => (sumInt N (fun y => f1 y * f1 ((y + h) % N))) *
      (sumInt N (fun y => f1 y * f1 ((y + h) % N)))) ≤ (N : Int) ^ 3 * M ^ 4 := by
    have hper : ∀ h, h < N →
        (sumInt N (fun y => f1 y * f1 ((y + h) % N))) *
        (sumInt N (fun y => f1 y * f1 ((y + h) % N))) ≤ ((N : Int) * (M * M)) * ((N : Int) * (M * M)) := by
      intro h _
      have hcsy := cauchy_schwarz_int N f1 (fun y => f1 ((y + h) % N))
      have hbA : sumInt N (fun y => f1 y * f1 y) ≤ (N : Int) * (M * M) := by
        have := sumInt_le (n := N) (f := fun y => f1 y * f1 y) (g := fun _ => M * M) hf1
        rwa [sumInt_const] at this
      have hbB : sumInt N (fun y => f1 ((y + h) % N) * f1 ((y + h) % N)) ≤ (N : Int) * (M * M) := by
        have := sumInt_le (n := N) (f := fun y => f1 ((y + h) % N) * f1 ((y + h) % N))
          (g := fun _ => M * M) (fun y _ => hf1 _ (Nat.mod_lt _ hNpos))
        rwa [sumInt_const] at this
      exact Int.le_trans hcsy (Int.mul_le_mul hbA hbB
        (sumInt_nonneg (fun _ _ => int_sq_nonneg _)) (Int.mul_nonneg hN_nn hM2_nn))
    have hsum := sumInt_le hper
    rw [sumInt_const] at hsum
    have halg : (N : Int) * (((N : Int) * (M * M)) * ((N : Int) * (M * M))) = (N : Int) ^ 3 * M ^ 4 := by
      have h1 : ((N : Int) * (M * M)) * ((N : Int) * (M * M)) = (N : Int) ^ 2 * M ^ 4 := by
        rw [int_sq_eq_pow2, Int.mul_pow, int_sq_eq_pow2 M, ← Int.pow_mul]
      rw [h1, ← Int.mul_assoc]; congr 1; simp [Int.pow_succ, Int.mul_comm]
    rwa [halg] at hsum
  have hf0_u2 : sumInt N (fun h =>
      (sumInt N (fun z => f0 z * f0 ((z + (2 * h) % N) % N))) *
      (sumInt N (fun z => f0 z * f0 ((z + (2 * h) % N) % N)))) = gowersU2Z N f0 := by
    unfold gowersU2Z
    exact sumInt_bij (N := N) (fun h => (2 * h) % N) (fun k => (modInv 2 N * k) % N)
      (fun k => let s := sumInt N (fun z => f0 z * f0 ((z + k) % N)); s * s)
      (fun _ _ => Nat.mod_lt _ hNpos) (fun _ _ => Nat.mod_lt _ hNpos)
      (fun _ hi => mul_modInv_cancel hN hodd hi) (fun _ hj => mul_modInv_cancel_right hN hodd hj)
  rw [hf0_u2] at hcs2
  have hbd2 : innerSum * innerSum ≤ ((N : Int) ^ 3 * M ^ 4) * gowersU2Z N f0 :=
    Int.le_trans hcs2 (Int.mul_le_mul_of_nonneg_right hf1_bd (gowersU2_nonneg N f0))
  have hsq1 := Int.mul_le_mul hbd1 hbd1 (int_sq_nonneg _) (Int.mul_nonneg (Int.mul_nonneg hN_nn hM2_nn) hinner_nn)
  have hre : (((N : Int) * (M * M)) * innerSum) * (((N : Int) * (M * M)) * innerSum) =
      (((N : Int) * (M * M)) * ((N : Int) * (M * M))) * (innerSum * innerSum) := by
    rw [Int.mul_assoc, ← Int.mul_assoc innerSum, Int.mul_comm innerSum ((N : Int) * (M * M)),
        Int.mul_assoc ((N : Int) * (M * M)), ← Int.mul_assoc]
  rw [hre] at hsq1
  have hcomb := Int.le_trans hsq1 (Int.mul_le_mul_of_nonneg_left hbd2 (int_sq_nonneg ((N : Int) * (M * M))))
  have hlhs : (sum3AP N f0 f1 f2) ^ 4 =
      ((sum3AP N f0 f1 f2) * (sum3AP N f0 f1 f2)) * ((sum3AP N f0 f1 f2) * (sum3AP N f0 f1 f2)) := by
    simp [Int.pow_succ, Int.mul_assoc]
  have hrhs : (((N : Int) * (M * M)) * ((N : Int) * (M * M))) * (((N : Int) ^ 3 * M ^ 4) * gowersU2Z N f0) =
      (N : Int) ^ 5 * M ^ 8 * gowersU2Z N f0 := by
    rw [← Int.mul_assoc]; congr 1
    have hnm : ((N : Int) * (M * M)) * ((N : Int) * (M * M)) = (N : Int) ^ 2 * M ^ 4 := by
      rw [int_sq_eq_pow2, Int.mul_pow, int_sq_eq_pow2 M, ← Int.pow_mul]
    rw [hnm]
    have hpow : ((N : Int) ^ 2 * M ^ 4) * ((N : Int) ^ 3 * M ^ 4) =
        ((N : Int) ^ 2 * (N : Int) ^ 3) * (M ^ 4 * M ^ 4) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (M ^ 4), Int.mul_comm (M ^ 4) ((N : Int) ^ 3),
          Int.mul_assoc ((N : Int) ^ 3), ← Int.mul_assoc]
    rw [hpow, ← Int.pow_add, ← Int.pow_add]
  rw [hlhs, ← hrhs]; exact hcomb

private theorem gvn4_exact {N : Nat} (hN : 1 < N)
    (hodd : Nat.gcd 2 N = 1) (hcop3 : Nat.gcd 3 N = 1)
    (M : Int) (f0 f1 f2 f3 : Nat → Int)
    (hf1 : ∀ x, x < N → f1 x * f1 x ≤ M * M)
    (hf2 : ∀ x, x < N → f2 x * f2 x ≤ M * M)
    (hf3 : ∀ x, x < N → f3 x * f3 x ≤ M * M) :
    (sum4AP N f0 f1 f2 f3) ^ 8 ≤ (N : Int) ^ 12 * M ^ 24 * gowersU3Z N f0 := by
  have hNpos : 0 < N := by omega
  have hN_nn : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
  have hM2_nn : 0 ≤ M * M := int_sq_nonneg M
  have hstep1 : sum4AP N f0 f1 f2 f3 =
      sumInt N (fun u => f3 u * sumInt N (fun d =>
        f0 (subMod N u (3 * d)) * f1 (subMod N u (2 * d)) * f2 (subMod N u d))) := by
    unfold sum4AP; rw [sumInt_swap]
    have hinner : ∀ d, d < N →
        sumInt N (fun x => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) =
        sumInt N (fun u => f3 u * (f0 (subMod N u (3 * d)) * f1 (subMod N u (2 * d)) * f2 (subMod N u d))) := by
      intro d _
      have hbij := sumInt_bij (N := N) (fun x => (x + 3 * d) % N) (fun u => subMod N u (3 * d))
        (fun u => f3 u * (f0 (subMod N u (3 * d)) * f1 (subMod N u (2 * d)) * f2 (subMod N u d)))
        (fun _ _ => Nat.mod_lt _ hNpos) (fun j _ => subMod_lt hNpos j (3 * d))
        (fun _ hi => subMod_add_cancel hNpos hi) (fun _ hj => add_subMod_cancel hNpos hj)
      rw [← hbij]
      refine sumInt_congr (fun x hx => ?_)
      have hx0 : subMod N ((x + 3 * d) % N) (3 * d) = x := subMod_add_cancel hNpos hx
      have hx1 : subMod N ((x + 3 * d) % N) (2 * d) = (x + d) % N := by
        simpa [Nat.one_mul] using subMod_add_mul_sub (x := x) (c := 3) (k := 2) (d := d) hNpos (by omega)
      have hx2 : subMod N ((x + 3 * d) % N) d = (x + 2 * d) % N := by
        simpa [Nat.one_mul] using subMod_add_mul_sub (x := x) (c := 3) (k := 1) (d := d) hNpos (by omega)
      rw [hx0, hx1, hx2, Int.mul_comm]
    rw [sumInt_congr hinner, sumInt_swap]
    exact sumInt_congr (fun u _ => sumInt_mul_left N (f3 u) _)
  have hcs1 := cauchy_schwarz_int N f3 (fun u => sumInt N (fun d =>
    f0 (subMod N u (3 * d)) * f1 (subMod N u (2 * d)) * f2 (subMod N u d)))
  rw [← hstep1] at hcs1
  have hf3_sum : sumInt N (fun u => f3 u * f3 u) ≤ (N : Int) * (M * M) := by
    have := sumInt_le (n := N) (f := fun u => f3 u * f3 u) (g := fun _ => M * M) hf3
    rwa [sumInt_const] at this
  let innerSum := sumInt N (fun u =>
    let s := sumInt N (fun d => f0 (subMod N u (3 * d)) * f1 (subMod N u (2 * d)) * f2 (subMod N u d))
    s * s)
  have hinner_nn : 0 ≤ innerSum := sumInt_nonneg (fun _ _ => int_sq_nonneg _)
  have hbd1 : (sum4AP N f0 f1 f2 f3) * (sum4AP N f0 f1 f2 f3) ≤ ((N : Int) * (M * M)) * innerSum :=
    Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_right hf3_sum hinner_nn)
  let g0 : Nat → Nat → Int := fun h1 y => f0 y * f0 ((y + (3 * h1) % N) % N)
  let g1 : Nat → Nat → Int := fun h1 y => f1 y * f1 ((y + (2 * h1) % N) % N)
  let g2 : Nat → Nat → Int := fun h1 y => f2 y * f2 ((y + h1) % N)
  have hinner_eq : innerSum = sumInt N (fun h1 => sum3AP N (g0 h1) (g1 h1) (g2 h1)) := by
    have h1 : innerSum = sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun d2 =>
        (f0 (subMod N u (3 * d1)) * f1 (subMod N u (2 * d1)) * f2 (subMod N u d1)) *
        (f0 (subMod N u (3 * d2)) * f1 (subMod N u (2 * d2)) * f2 (subMod N u d2))))) := by
      refine sumInt_congr (fun u _ => ?_)
      let su := sumInt N (fun d => f0 (subMod N u (3 * d)) * f1 (subMod N u (2 * d)) * f2 (subMod N u d))
      change (sumInt N _) * su = _
      rw [← sumInt_mul_right]; exact sumInt_congr (fun d1 _ => (sumInt_mul_left N _ _).symm)
    rw [h1]
    have h2 : sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun d2 =>
        (f0 (subMod N u (3 * d1)) * f1 (subMod N u (2 * d1)) * f2 (subMod N u d1)) *
        (f0 (subMod N u (3 * d2)) * f1 (subMod N u (2 * d2)) * f2 (subMod N u d2))))) =
        sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun h1 =>
        g0 h1 (subMod N u (3 * d1)) * g1 h1 (subMod N u (2 * d1)) * g2 h1 (subMod N u d1)))) := by
      refine sumInt_congr (fun u _ => sumInt_congr (fun d1 _ => ?_))
      have hbij := sumInt_bij (N := N) (fun h1 => subMod N d1 h1) (fun d2 => subMod N d1 d2)
        (fun d2 => (f0 (subMod N u (3 * d1)) * f1 (subMod N u (2 * d1)) * f2 (subMod N u d1)) *
                   (f0 (subMod N u (3 * d2)) * f1 (subMod N u (2 * d2)) * f2 (subMod N u d2)))
        (fun i _ => subMod_lt hNpos d1 i) (fun j _ => subMod_lt hNpos d1 j)
        (fun _ hi => subMod_inv_invol hNpos hi) (fun _ hj => subMod_inv_invol hNpos hj)
      rw [← hbij]
      refine sumInt_congr (fun h1 _ => ?_)
      have hm1 : subMod N u (subMod N d1 h1) = (subMod N u d1 + h1) % N := by
        simpa [Nat.one_mul] using subMod_mul_shift (u := u) (c := 1) (d1 := d1) (h1 := h1) hNpos
      have hm2 : subMod N u (2 * subMod N d1 h1) = (subMod N u (2 * d1) + (2 * h1) % N) % N := by
        rw [subMod_mul_shift hNpos]
        conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hm3 : subMod N u (3 * subMod N d1 h1) = (subMod N u (3 * d1) + (3 * h1) % N) % N := by
        rw [subMod_mul_shift hNpos]
        conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hm1, hm2, hm3]; dsimp only [g0, g1, g2]
      let a0 := f0 (subMod N u (3 * d1)); let a1 := f1 (subMod N u (2 * d1)); let a2 := f2 (subMod N u d1)
      let b0 := f0 ((subMod N u (3 * d1) + (3 * h1) % N) % N)
      let b1 := f1 ((subMod N u (2 * d1) + (2 * h1) % N) % N)
      let b2 := f2 ((subMod N u d1 + h1) % N)
      change (a0 * a1 * a2) * (b0 * b1 * b2) = (a0 * b0) * (a1 * b1) * (a2 * b2)
      have hre6 : (a0 * a1 * a2) * (b0 * b1 * b2) = (a0 * b0) * (a1 * b1) * (a2 * b2) := by
        rw [Int.mul_assoc a0 a1 a2, Int.mul_assoc b0 b1 b2]
        rw [Int.mul_assoc a0 (a1 * a2), ← Int.mul_assoc (a1 * a2) b0, Int.mul_comm (a1 * a2) b0,
            Int.mul_assoc b0 (a1 * a2), ← Int.mul_assoc a0 b0]
        rw [Int.mul_assoc a1 a2 (b1 * b2), ← Int.mul_assoc a2 b1 b2, Int.mul_comm a2 b1,
            Int.mul_assoc b1 a2 b2, ← Int.mul_assoc a1 b1 (a2 * b2), ← Int.mul_assoc (a0 * b0)]
      exact hre6
    rw [h2]
    have hsw : sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun h1 =>
        g0 h1 (subMod N u (3 * d1)) * g1 h1 (subMod N u (2 * d1)) * g2 h1 (subMod N u d1)))) =
        sumInt N (fun h1 => sumInt N (fun d1 => sumInt N (fun u =>
        g0 h1 (subMod N u (3 * d1)) * g1 h1 (subMod N u (2 * d1)) * g2 h1 (subMod N u d1)))) := by
      rw [sumInt_swap]; rw [sumInt_congr (fun d1 _ => sumInt_swap N N _)]; rw [sumInt_swap]
    rw [hsw]
    refine sumInt_congr (fun h1 _ => ?_)
    unfold sum3AP; conv => rhs; rw [sumInt_swap]
    refine sumInt_congr (fun d1 _ => ?_)
    have hbij := sumInt_bij (N := N) (fun y => (y + 3 * d1) % N) (fun u => subMod N u (3 * d1))
      (fun u => g0 h1 (subMod N u (3 * d1)) * g1 h1 (subMod N u (2 * d1)) * g2 h1 (subMod N u d1))
      (fun _ _ => Nat.mod_lt _ hNpos) (fun j _ => subMod_lt hNpos j (3 * d1))
      (fun _ hi => subMod_add_cancel hNpos hi) (fun _ hj => add_subMod_cancel hNpos hj)
    rw [← hbij]
    refine sumInt_congr (fun y hy => ?_)
    have hy0 : subMod N ((y + 3 * d1) % N) (3 * d1) = y := subMod_add_cancel hNpos hy
    have hy1 : subMod N ((y + 3 * d1) % N) (2 * d1) = (y + d1) % N := by
      simpa [Nat.one_mul] using subMod_add_mul_sub (x := y) (c := 3) (k := 2) (d := d1) hNpos (by omega)
    have hy2 : subMod N ((y + 3 * d1) % N) d1 = (y + 2 * d1) % N := by
      simpa [Nat.one_mul] using subMod_add_mul_sub (x := y) (c := 3) (k := 1) (d := d1) hNpos (by omega)
    rw [hy0, hy1, hy2]
  have hpow4_slice := sumInt_pow4_le N (fun h1 => sum3AP N (g0 h1) (g1 h1) (g2 h1))
  rw [← hinner_eq] at hpow4_slice
  have hslice_bd : ∀ h1, h1 < N →
      (sum3AP N (g0 h1) (g1 h1) (g2 h1)) ^ 4 ≤ (N : Int) ^ 5 * (M * M) ^ 8 * gowersU2Z N (g0 h1) := by
    intro h1 _
    refine gvn3_exact hN hodd (M * M) (g0 h1) (g1 h1) (g2 h1) ?_ ?_
    · intro x hx; dsimp only [g1]
      have ha := hf1 x hx; have hb := hf1 ((x + (2 * h1) % N) % N) (Nat.mod_lt _ hNpos)
      have hmul := Int.mul_le_mul ha hb (int_sq_nonneg _) hM2_nn
      have hre : (f1 x * f1 ((x + (2 * h1) % N) % N)) * (f1 x * f1 ((x + (2 * h1) % N) % N)) =
          (f1 x * f1 x) * (f1 ((x + (2 * h1) % N) % N) * f1 ((x + (2 * h1) % N) % N)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (f1 ((x + (2 * h1) % N) % N)),
            Int.mul_comm (f1 ((x + (2 * h1) % N) % N)) (f1 x), Int.mul_assoc (f1 x), ← Int.mul_assoc]
      rw [hre]; exact hmul
    · intro x hx; dsimp only [g2]
      have ha := hf2 x hx; have hb := hf2 ((x + h1) % N) (Nat.mod_lt _ hNpos)
      have hmul := Int.mul_le_mul ha hb (int_sq_nonneg _) hM2_nn
      have hre : (f2 x * f2 ((x + h1) % N)) * (f2 x * f2 ((x + h1) % N)) =
          (f2 x * f2 x) * (f2 ((x + h1) % N) * f2 ((x + h1) % N)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (f2 ((x + h1) % N)),
            Int.mul_comm (f2 ((x + h1) % N)) (f2 x), Int.mul_assoc (f2 x), ← Int.mul_assoc]
      rw [hre]; exact hmul
  have hsum_slices := sumInt_le hslice_bd
  rw [sumInt_mul_left] at hsum_slices
  have hu3_eq : sumInt N (fun h1 => gowersU2Z N (g0 h1)) = gowersU3Z N f0 := by
    unfold gowersU3Z
    exact sumInt_bij (N := N) (fun h1 => (3 * h1) % N) (fun k => (modInv 3 N * k) % N)
      (fun k => gowersU2Z N (fun y => f0 y * f0 ((y + k) % N)))
      (fun _ _ => Nat.mod_lt _ hNpos) (fun _ _ => Nat.mod_lt _ hNpos)
      (fun _ hi => mul_modInv_cancel hN hcop3 hi) (fun _ hj => mul_modInv_cancel_right hN hcop3 hj)
  rw [hu3_eq] at hsum_slices
  have hN3_nn : (0 : Int) ≤ (N : Int) ^ 3 := Int.pow_nonneg hN_nn
  have hinner_pow4 : innerSum ^ 4 ≤ (N : Int) ^ 8 * M ^ 16 * gowersU3Z N f0 := by
    have h1 := Int.le_trans hpow4_slice (Int.mul_le_mul_of_nonneg_left hsum_slices hN3_nn)
    have halg : (N : Int) ^ 3 * ((N : Int) ^ 5 * (M * M) ^ 8 * gowersU3Z N f0) =
        (N : Int) ^ 8 * M ^ 16 * gowersU3Z N f0 := by
      have hm16 : (M * M) ^ 8 = M ^ 16 := by rw [int_sq_eq_pow2 M, ← Int.pow_mul]
      rw [hm16, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.pow_add]
    rwa [halg] at h1
  have hbd1_pow4 : ((sum4AP N f0 f1 f2 f3) * (sum4AP N f0 f1 f2 f3)) ^ 4 ≤
      (((N : Int) * (M * M)) * innerSum) ^ 4 := by
    have h0 : 0 ≤ (sum4AP N f0 f1 f2 f3) * (sum4AP N f0 f1 f2 f3) := int_sq_nonneg _
    have hRHS_nn : 0 ≤ ((N : Int) * (M * M)) * innerSum :=
      Int.mul_nonneg (Int.mul_nonneg hN_nn hM2_nn) hinner_nn
    have hsq := Int.mul_le_mul hbd1 hbd1 h0 hRHS_nn
    have hq := Int.mul_le_mul hsq hsq (int_sq_nonneg _) (int_sq_nonneg _)
    simpa [Int.pow_succ, Int.mul_assoc] using hq
  have hlhs8 : ((sum4AP N f0 f1 f2 f3) * (sum4AP N f0 f1 f2 f3)) ^ 4 = (sum4AP N f0 f1 f2 f3) ^ 8 := by
    rw [int_sq_eq_pow2, ← Int.pow_mul]
  rw [hlhs8, Int.mul_pow] at hbd1_pow4
  have hcoeff_nn : 0 ≤ ((N : Int) * (M * M)) ^ 4 := Int.pow_nonneg (Int.mul_nonneg hN_nn hM2_nn)
  have hfinal := Int.le_trans hbd1_pow4 (Int.mul_le_mul_of_nonneg_left hinner_pow4 hcoeff_nn)
  have hrhs_alg : ((N : Int) * (M * M)) ^ 4 * ((N : Int) ^ 8 * M ^ 16 * gowersU3Z N f0) =
      (N : Int) ^ 12 * M ^ 24 * gowersU3Z N f0 := by
    rw [Int.mul_pow, int_sq_eq_pow2 M, ← Int.pow_mul, ← Int.mul_assoc]; congr 1
    have hre : ((N : Int) ^ 4 * M ^ 8) * ((N : Int) ^ 8 * M ^ 16) =
        ((N : Int) ^ 4 * (N : Int) ^ 8) * (M ^ 8 * M ^ 16) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (M ^ 8), Int.mul_comm (M ^ 8) ((N : Int) ^ 8),
          Int.mul_assoc ((N : Int) ^ 8), ← Int.mul_assoc]
    rw [hre, ← Int.pow_add, ← Int.pow_add]
  rwa [hrhs_alg] at hfinal

/-- N017: Exact Constant-1 5-AP Generalized von Neumann Theorem on `Z/NZ` (WORLD-FIRST Zero-Mathlib, Choice-Free!):
    For EVERY `N > 1` with `gcd(2, N) = 1` and `gcd(3, N) = 1` and bounded `f1, f2, f3, f4`:
      `(sum5AP N f0 f1 f2 f3 f4)^16 <= N^27 * M^64 * gowersU4Z N f0`. -/
theorem n017_generalized_von_neumann_5ap {N : Nat} (hN : 1 < N)
    (hodd : Nat.gcd 2 N = 1) (hcop3 : Nat.gcd 3 N = 1)
    (M : Int) (f0 f1 f2 f3 f4 : Nat → Int)
    (hf1 : ∀ x, x < N → f1 x * f1 x ≤ M * M)
    (hf2 : ∀ x, x < N → f2 x * f2 x ≤ M * M)
    (hf3 : ∀ x, x < N → f3 x * f3 x ≤ M * M)
    (hf4 : ∀ x, x < N → f4 x * f4 x ≤ M * M) :
    (sum5AP N f0 f1 f2 f3 f4) ^ 16 ≤ (N : Int) ^ 27 * M ^ 64 * gowersU4Z N f0 := by
  have hNpos : 0 < N := by omega
  have hN_nn : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
  have hM2_nn : 0 ≤ M * M := int_sq_nonneg M
  have hcop4 : Nat.gcd 4 N = 1 := gcd4_of_gcd2 hodd
  -- Step 1: Isolate f4(u) via u = (x + 4*d) % N
  have hstep1 : sum5AP N f0 f1 f2 f3 f4 =
      sumInt N (fun u => f4 u * sumInt N (fun d =>
        f0 (subMod N u (4 * d)) * f1 (subMod N u (3 * d)) *
        f2 (subMod N u (2 * d)) * f3 (subMod N u d))) := by
    unfold sum5AP; rw [sumInt_swap]
    have hinner : ∀ d, d < N →
        sumInt N (fun x => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) *
          f3 ((x + 3 * d) % N) * f4 ((x + 4 * d) % N)) =
        sumInt N (fun u => f4 u * (f0 (subMod N u (4 * d)) * f1 (subMod N u (3 * d)) *
          f2 (subMod N u (2 * d)) * f3 (subMod N u d))) := by
      intro d _
      have hbij := sumInt_bij (N := N) (fun x => (x + 4 * d) % N) (fun u => subMod N u (4 * d))
        (fun u => f4 u * (f0 (subMod N u (4 * d)) * f1 (subMod N u (3 * d)) *
          f2 (subMod N u (2 * d)) * f3 (subMod N u d)))
        (fun _ _ => Nat.mod_lt _ hNpos) (fun j _ => subMod_lt hNpos j (4 * d))
        (fun _ hi => subMod_add_cancel hNpos hi) (fun _ hj => add_subMod_cancel hNpos hj)
      rw [← hbij]
      refine sumInt_congr (fun x hx => ?_)
      have hx0 : subMod N ((x + 4 * d) % N) (4 * d) = x := subMod_add_cancel hNpos hx
      have hx1 : subMod N ((x + 4 * d) % N) (3 * d) = (x + d) % N := by
        simpa [Nat.one_mul] using subMod_add_mul_sub (x := x) (c := 4) (k := 3) (d := d) hNpos (by omega)
      have hx2 : subMod N ((x + 4 * d) % N) (2 * d) = (x + 2 * d) % N := by
        simpa [Nat.one_mul] using subMod_add_mul_sub (x := x) (c := 4) (k := 2) (d := d) hNpos (by omega)
      have hx3 : subMod N ((x + 4 * d) % N) d = (x + 3 * d) % N := by
        simpa [Nat.one_mul] using subMod_add_mul_sub (x := x) (c := 4) (k := 1) (d := d) hNpos (by omega)
      rw [hx0, hx1, hx2, hx3, Int.mul_comm]
    rw [sumInt_congr hinner, sumInt_swap]
    exact sumInt_congr (fun u _ => sumInt_mul_left N (f4 u) _)
  -- Step 2: Cauchy-Schwarz eliminating f4
  have hcs1 := cauchy_schwarz_int N f4 (fun u => sumInt N (fun d =>
    f0 (subMod N u (4 * d)) * f1 (subMod N u (3 * d)) *
    f2 (subMod N u (2 * d)) * f3 (subMod N u d)))
  rw [← hstep1] at hcs1
  have hf4_sum : sumInt N (fun u => f4 u * f4 u) ≤ (N : Int) * (M * M) := by
    have := sumInt_le (n := N) (f := fun u => f4 u * f4 u) (g := fun _ => M * M) hf4
    rwa [sumInt_const] at this
  let innerSum := sumInt N (fun u =>
    let s := sumInt N (fun d =>
      f0 (subMod N u (4 * d)) * f1 (subMod N u (3 * d)) *
      f2 (subMod N u (2 * d)) * f3 (subMod N u d))
    s * s)
  have hinner_nn : 0 ≤ innerSum := sumInt_nonneg (fun _ _ => int_sq_nonneg _)
  have hbd1 : (sum5AP N f0 f1 f2 f3 f4) * (sum5AP N f0 f1 f2 f3 f4) ≤ ((N : Int) * (M * M)) * innerSum :=
    Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_right hf4_sum hinner_nn)
  -- Step 3: Rewrite innerSum = sum_{h1 < N} sum4AP N (g0 h1) (g1 h1) (g2 h1) (g3 h1)
  let g0 : Nat → Nat → Int := fun h1 y => f0 y * f0 ((y + (4 * h1) % N) % N)
  let g1 : Nat → Nat → Int := fun h1 y => f1 y * f1 ((y + (3 * h1) % N) % N)
  let g2 : Nat → Nat → Int := fun h1 y => f2 y * f2 ((y + (2 * h1) % N) % N)
  let g3 : Nat → Nat → Int := fun h1 y => f3 y * f3 ((y + h1) % N)
  have hinner_eq : innerSum = sumInt N (fun h1 => sum4AP N (g0 h1) (g1 h1) (g2 h1) (g3 h1)) := by
    have h1 : innerSum = sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun d2 =>
        (f0 (subMod N u (4 * d1)) * f1 (subMod N u (3 * d1)) * f2 (subMod N u (2 * d1)) * f3 (subMod N u d1)) *
        (f0 (subMod N u (4 * d2)) * f1 (subMod N u (3 * d2)) * f2 (subMod N u (2 * d2)) * f3 (subMod N u d2))))) := by
      refine sumInt_congr (fun u _ => ?_)
      let su := sumInt N (fun d => f0 (subMod N u (4 * d)) * f1 (subMod N u (3 * d)) *
        f2 (subMod N u (2 * d)) * f3 (subMod N u d))
      change (sumInt N _) * su = _
      rw [← sumInt_mul_right]; exact sumInt_congr (fun d1 _ => (sumInt_mul_left N _ _).symm)
    rw [h1]
    have h2 : sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun d2 =>
        (f0 (subMod N u (4 * d1)) * f1 (subMod N u (3 * d1)) * f2 (subMod N u (2 * d1)) * f3 (subMod N u d1)) *
        (f0 (subMod N u (4 * d2)) * f1 (subMod N u (3 * d2)) * f2 (subMod N u (2 * d2)) * f3 (subMod N u d2))))) =
        sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun h1 =>
        g0 h1 (subMod N u (4 * d1)) * g1 h1 (subMod N u (3 * d1)) *
        g2 h1 (subMod N u (2 * d1)) * g3 h1 (subMod N u d1)))) := by
      refine sumInt_congr (fun u _ => sumInt_congr (fun d1 _ => ?_))
      have hbij := sumInt_bij (N := N) (fun h1 => subMod N d1 h1) (fun d2 => subMod N d1 d2)
        (fun d2 => (f0 (subMod N u (4 * d1)) * f1 (subMod N u (3 * d1)) * f2 (subMod N u (2 * d1)) * f3 (subMod N u d1)) *
                   (f0 (subMod N u (4 * d2)) * f1 (subMod N u (3 * d2)) * f2 (subMod N u (2 * d2)) * f3 (subMod N u d2)))
        (fun i _ => subMod_lt hNpos d1 i) (fun j _ => subMod_lt hNpos d1 j)
        (fun _ hi => subMod_inv_invol hNpos hi) (fun _ hj => subMod_inv_invol hNpos hj)
      rw [← hbij]
      refine sumInt_congr (fun h1 _ => ?_)
      have hm1 : subMod N u (subMod N d1 h1) = (subMod N u d1 + h1) % N := by
        simpa [Nat.one_mul] using subMod_mul_shift (u := u) (c := 1) (d1 := d1) (h1 := h1) hNpos
      have hm2 : subMod N u (2 * subMod N d1 h1) = (subMod N u (2 * d1) + (2 * h1) % N) % N := by
        rw [subMod_mul_shift hNpos]
        conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hm3 : subMod N u (3 * subMod N d1 h1) = (subMod N u (3 * d1) + (3 * h1) % N) % N := by
        rw [subMod_mul_shift hNpos]
        conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hm4 : subMod N u (4 * subMod N d1 h1) = (subMod N u (4 * d1) + (4 * h1) % N) % N := by
        rw [subMod_mul_shift hNpos]
        conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hm1, hm2, hm3, hm4]; dsimp only [g0, g1, g2, g3]
      let a0 := f0 (subMod N u (4 * d1)); let a1 := f1 (subMod N u (3 * d1))
      let a2 := f2 (subMod N u (2 * d1)); let a3 := f3 (subMod N u d1)
      let b0 := f0 ((subMod N u (4 * d1) + (4 * h1) % N) % N)
      let b1 := f1 ((subMod N u (3 * d1) + (3 * h1) % N) % N)
      let b2 := f2 ((subMod N u (2 * d1) + (2 * h1) % N) % N)
      let b3 := f3 ((subMod N u d1 + h1) % N)
      change (a0 * a1 * a2 * a3) * (b0 * b1 * b2 * b3) =
        (a0 * b0) * (a1 * b1) * (a2 * b2) * (a3 * b3)
      have hpair : ∀ x1 x2 y1 y2 : Int, (x1 * x2) * (y1 * y2) = (x1 * y1) * (x2 * y2) := by
        intro x1 x2 y1 y2
        rw [Int.mul_assoc, ← Int.mul_assoc x2 y1 y2, Int.mul_comm x2 y1, Int.mul_assoc y1 x2 y2, ← Int.mul_assoc]
      calc (a0 * a1 * a2 * a3) * (b0 * b1 * b2 * b3)
        _ = ((a0 * a1 * a2) * (b0 * b1 * b2)) * (a3 * b3) := hpair (a0 * a1 * a2) a3 (b0 * b1 * b2) b3
        _ = (((a0 * a1) * (b0 * b1)) * (a2 * b2)) * (a3 * b3) := by rw [hpair (a0 * a1) a2 (b0 * b1) b2]
        _ = (a0 * b0) * (a1 * b1) * (a2 * b2) * (a3 * b3) := by rw [hpair a0 a1 b0 b1]
    rw [h2]
    have hsw : sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun h1 =>
        g0 h1 (subMod N u (4 * d1)) * g1 h1 (subMod N u (3 * d1)) *
        g2 h1 (subMod N u (2 * d1)) * g3 h1 (subMod N u d1)))) =
        sumInt N (fun h1 => sumInt N (fun d1 => sumInt N (fun u =>
        g0 h1 (subMod N u (4 * d1)) * g1 h1 (subMod N u (3 * d1)) *
        g2 h1 (subMod N u (2 * d1)) * g3 h1 (subMod N u d1)))) := by
      rw [sumInt_swap]; rw [sumInt_congr (fun d1 _ => sumInt_swap N N _)]; rw [sumInt_swap]
    rw [hsw]
    refine sumInt_congr (fun h1 _ => ?_)
    unfold sum4AP; conv => rhs; rw [sumInt_swap]
    refine sumInt_congr (fun d1 _ => ?_)
    have hbij := sumInt_bij (N := N) (fun y => (y + 4 * d1) % N) (fun u => subMod N u (4 * d1))
      (fun u => g0 h1 (subMod N u (4 * d1)) * g1 h1 (subMod N u (3 * d1)) *
        g2 h1 (subMod N u (2 * d1)) * g3 h1 (subMod N u d1))
      (fun _ _ => Nat.mod_lt _ hNpos) (fun j _ => subMod_lt hNpos j (4 * d1))
      (fun _ hi => subMod_add_cancel hNpos hi) (fun _ hj => add_subMod_cancel hNpos hj)
    rw [← hbij]
    refine sumInt_congr (fun y hy => ?_)
    have hy0 : subMod N ((y + 4 * d1) % N) (4 * d1) = y := subMod_add_cancel hNpos hy
    have hy1 : subMod N ((y + 4 * d1) % N) (3 * d1) = (y + d1) % N := by
      simpa [Nat.one_mul] using subMod_add_mul_sub (x := y) (c := 4) (k := 3) (d := d1) hNpos (by omega)
    have hy2 : subMod N ((y + 4 * d1) % N) (2 * d1) = (y + 2 * d1) % N := by
      simpa [Nat.one_mul] using subMod_add_mul_sub (x := y) (c := 4) (k := 2) (d := d1) hNpos (by omega)
    have hy3 : subMod N ((y + 4 * d1) % N) d1 = (y + 3 * d1) % N := by
      simpa [Nat.one_mul] using subMod_add_mul_sub (x := y) (c := 4) (k := 1) (d := d1) hNpos (by omega)
    rw [hy0, hy1, hy2, hy3]
  -- Step 4: Apply sumInt_pow8_le over h1, then gvn4_exact to each slice h1, then reindex 4*h1 mod N
  have hpow8_slice := sumInt_pow8_le N (fun h1 => sum4AP N (g0 h1) (g1 h1) (g2 h1) (g3 h1))
  rw [← hinner_eq] at hpow8_slice
  have hprod_bd : ∀ (f : Nat → Int) (s : Nat), (∀ x, x < N → f x * f x ≤ M * M) →
      ∀ x, x < N → (f x * f ((x + s) % N)) * (f x * f ((x + s) % N)) ≤ (M * M) * (M * M) := by
    intro f s hf x hx
    have ha := hf x hx; have hb := hf ((x + s) % N) (Nat.mod_lt _ hNpos)
    have hmul := Int.mul_le_mul ha hb (int_sq_nonneg _) hM2_nn
    have hre : (f x * f ((x + s) % N)) * (f x * f ((x + s) % N)) =
        (f x * f x) * (f ((x + s) % N) * f ((x + s) % N)) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (f ((x + s) % N)),
          Int.mul_comm (f ((x + s) % N)) (f x), Int.mul_assoc (f x), ← Int.mul_assoc]
    rw [hre]; exact hmul
  have hslice_bd : ∀ h1, h1 < N →
      (sum4AP N (g0 h1) (g1 h1) (g2 h1) (g3 h1)) ^ 8 ≤ (N : Int) ^ 12 * (M * M) ^ 24 * gowersU3Z N (g0 h1) := by
    intro h1 _
    exact gvn4_exact hN hodd hcop3 (M * M) (g0 h1) (g1 h1) (g2 h1) (g3 h1)
      (hprod_bd f1 ((3 * h1) % N) hf1) (hprod_bd f2 ((2 * h1) % N) hf2) (hprod_bd f3 h1 hf3)
  have hsum_slices := sumInt_le hslice_bd
  rw [sumInt_mul_left] at hsum_slices
  have hu4_eq : sumInt N (fun h1 => gowersU3Z N (g0 h1)) = gowersU4Z N f0 := by
    unfold gowersU4Z
    exact sumInt_bij (N := N) (fun h1 => (4 * h1) % N) (fun k => (modInv 4 N * k) % N)
      (fun k => gowersU3Z N (fun y => f0 y * f0 ((y + k) % N)))
      (fun _ _ => Nat.mod_lt _ hNpos) (fun _ _ => Nat.mod_lt _ hNpos)
      (fun _ hi => mul_modInv_cancel hN hcop4 hi) (fun _ hj => mul_modInv_cancel_right hN hcop4 hj)
  rw [hu4_eq] at hsum_slices
  have hN7_nn : (0 : Int) ≤ (N : Int) ^ 7 := Int.pow_nonneg hN_nn
  have hinner_pow8 : innerSum ^ 8 ≤ (N : Int) ^ 19 * M ^ 48 * gowersU4Z N f0 := by
    have h1 := Int.le_trans hpow8_slice (Int.mul_le_mul_of_nonneg_left hsum_slices hN7_nn)
    have halg : (N : Int) ^ 7 * ((N : Int) ^ 12 * (M * M) ^ 24 * gowersU4Z N f0) =
        (N : Int) ^ 19 * M ^ 48 * gowersU4Z N f0 := by
      have hm48 : (M * M) ^ 24 = M ^ 48 := by rw [int_sq_eq_pow2 M, ← Int.pow_mul]
      rw [hm48, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.pow_add]
    rwa [halg] at h1
  -- Step 5: Raise hbd1 to 8th power and combine
  have hbd1_pow8 : ((sum5AP N f0 f1 f2 f3 f4) * (sum5AP N f0 f1 f2 f3 f4)) ^ 8 ≤
      (((N : Int) * (M * M)) * innerSum) ^ 8 := by
    have h0 : 0 ≤ (sum5AP N f0 f1 f2 f3 f4) * (sum5AP N f0 f1 f2 f3 f4) := int_sq_nonneg _
    have hRHS_nn : 0 ≤ ((N : Int) * (M * M)) * innerSum :=
      Int.mul_nonneg (Int.mul_nonneg hN_nn hM2_nn) hinner_nn
    have hsq := Int.mul_le_mul hbd1 hbd1 h0 hRHS_nn
    have hq := Int.mul_le_mul hsq hsq (int_sq_nonneg _) (int_sq_nonneg _)
    have ho := Int.mul_le_mul hq hq (int_sq_nonneg _) (int_sq_nonneg _)
    simpa [Int.pow_succ, Int.mul_assoc] using ho
  have hlhs16 : ((sum5AP N f0 f1 f2 f3 f4) * (sum5AP N f0 f1 f2 f3 f4)) ^ 8 =
      (sum5AP N f0 f1 f2 f3 f4) ^ 16 := by
    rw [int_sq_eq_pow2, ← Int.pow_mul]
  rw [hlhs16, Int.mul_pow] at hbd1_pow8
  have hcoeff_nn : 0 ≤ ((N : Int) * (M * M)) ^ 8 := Int.pow_nonneg (Int.mul_nonneg hN_nn hM2_nn)
  have hfinal := Int.le_trans hbd1_pow8 (Int.mul_le_mul_of_nonneg_left hinner_pow8 hcoeff_nn)
  have hrhs_alg : ((N : Int) * (M * M)) ^ 8 * ((N : Int) ^ 19 * M ^ 48 * gowersU4Z N f0) =
      (N : Int) ^ 27 * M ^ 64 * gowersU4Z N f0 := by
    rw [Int.mul_pow, int_sq_eq_pow2 M, ← Int.pow_mul, ← Int.mul_assoc]; congr 1
    have hre : ((N : Int) ^ 8 * M ^ 16) * ((N : Int) ^ 19 * M ^ 48) =
        ((N : Int) ^ 8 * (N : Int) ^ 19) * (M ^ 16 * M ^ 48) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (M ^ 16), Int.mul_comm (M ^ 16) ((N : Int) ^ 19),
          Int.mul_assoc ((N : Int) ^ 19), ← Int.mul_assoc]
    rw [hre, ← Int.pow_add, ← Int.pow_add]
  rwa [hrhs_alg] at hfinal

-- ============================================================================
-- N018, N019, N020: Gowers–Cauchy–Schwarz U^2, k-AP Diagonal Floor, U^2 = Energy
-- ============================================================================

def gowersIP2Z (N : Nat) (f00 f01 f10 f11 : Nat → Int) : Int :=
  sumInt N (fun h1 => sumInt N (fun h2 => sumInt N (fun x =>
    f00 x * f01 ((x + h1) % N) * f10 ((x + h2) % N) * f11 ((x + h1 + h2) % N))))

private theorem gowersIP2Z_split (N : Nat) (hN : 0 < N) (f00 f01 f10 f11 : Nat → Int) :
    gowersIP2Z N f00 f01 f10 f11 =
    sumInt N (fun h1 =>
      (sumInt N (fun x => f00 x * f01 ((x + h1) % N))) *
      (sumInt N (fun y => f10 y * f11 ((y + h1) % N)))) := by
  unfold gowersIP2Z
  refine sumInt_congr (fun h1 _ => ?_)
  rw [sumInt_swap]
  have hshift : sumInt N (fun x => sumInt N (fun h2 =>
      f00 x * f01 ((x + h1) % N) * f10 ((x + h2) % N) * f11 ((x + h1 + h2) % N))) =
      sumInt N (fun x => (f00 x * f01 ((x + h1) % N)) * sumInt N (fun y => f10 y * f11 ((y + h1) % N))) := by
    refine sumInt_congr (fun x _ => ?_)
    have hre : sumInt N (fun h2 =>
        f00 x * f01 ((x + h1) % N) * f10 ((x + h2) % N) * f11 ((x + h1 + h2) % N)) =
        (f00 x * f01 ((x + h1) % N)) * sumInt N (fun h2 => f10 ((x + h2) % N) * f11 (((x + h2) % N + h1) % N)) := by
      rw [← sumInt_mul_left]
      refine sumInt_congr (fun h2 _ => ?_)
      have hmod : ((x + h2) % N + h1) % N = (x + h1 + h2) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [hmod, Int.mul_assoc]
    rw [hre]; congr 1
    exact sumInt_bij (N := N) (fun h2 => (x + h2) % N) (fun y => subMod N y x)
      (fun y => f10 y * f11 ((y + h1) % N))
      (fun _ _ => Nat.mod_lt _ hN) (fun j _ => subMod_lt hN j x)
      (fun i hi => by rw [Nat.add_comm x i]; exact subMod_add_cancel hN hi)
      (fun j hj => by rw [Nat.add_comm x]; exact add_subMod_cancel hN hj)
  rw [hshift, sumInt_mul_right]

private theorem gowersIP2Z_swap (N : Nat) (f00 f01 f10 f11 : Nat → Int) :
    gowersIP2Z N f00 f01 f10 f11 = gowersIP2Z N f00 f10 f01 f11 := by
  unfold gowersIP2Z
  rw [sumInt_swap]
  refine sumInt_congr (fun h2 _ => sumInt_congr (fun h1 _ => sumInt_congr (fun x _ => ?_)))
  have hadd : x + h1 + h2 = x + h2 + h1 := by omega
  rw [hadd]
  let a := f00 x; let b := f01 ((x + h1) % N); let c := f10 ((x + h2) % N); let d := f11 ((x + h2 + h1) % N)
  change a * b * c * d = a * c * b * d
  rw [Int.mul_assoc a b c, Int.mul_comm b c, ← Int.mul_assoc a c b]

/-- N018: Exact Gowers–Cauchy–Schwarz Inequality for the `U^2` 4-Function Inner Product on `Z/NZ`:
    `(⟨f00, f01, f10, f11⟩_{U^2})^4 <= U^2(f00) * U^2(f01) * U^2(f10) * U^2(f11)`. -/
theorem n018_gowers_cauchy_schwarz_U2 (N : Nat) (hN : 0 < N) (f00 f01 f10 f11 : Nat → Int) :
    (gowersIP2Z N f00 f01 f10 f11) ^ 4 ≤
    gowersU2Z N f00 * gowersU2Z N f01 * gowersU2Z N f10 * gowersU2Z N f11 := by
  have hcs1 : (gowersIP2Z N f00 f01 f10 f11) * (gowersIP2Z N f00 f01 f10 f11) ≤
      gowersIP2Z N f00 f01 f00 f01 * gowersIP2Z N f10 f11 f10 f11 := by
    rw [gowersIP2Z_split N hN f00 f01 f10 f11, gowersIP2Z_split N hN f00 f01 f00 f01,
        gowersIP2Z_split N hN f10 f11 f10 f11]
    exact cauchy_schwarz_int N
      (fun h1 => sumInt N (fun x => f00 x * f01 ((x + h1) % N)))
      (fun h1 => sumInt N (fun y => f10 y * f11 ((y + h1) % N)))
  have hdiag : ∀ g0 g1 : Nat → Int,
      gowersIP2Z N g0 g1 g0 g1 * gowersIP2Z N g0 g1 g0 g1 ≤ gowersU2Z N g0 * gowersU2Z N g1 := by
    intro g0 g1
    rw [gowersIP2Z_swap N g0 g1 g0 g1, gowersIP2Z_split N hN g0 g0 g1 g1]
    exact cauchy_schwarz_int N
      (fun h1 => sumInt N (fun x => g0 x * g0 ((x + h1) % N)))
      (fun h1 => sumInt N (fun y => g1 y * g1 ((y + h1) % N)))
  have hnn_diag : ∀ g0 g1 : Nat → Int, 0 ≤ gowersIP2Z N g0 g1 g0 g1 := by
    intro g0 g1; rw [gowersIP2Z_split N hN g0 g1 g0 g1]
    exact sumInt_nonneg (fun _ _ => int_sq_nonneg _)
  have hsq := Int.mul_le_mul hcs1 hcs1 (int_sq_nonneg _)
    (Int.mul_nonneg (hnn_diag f00 f01) (hnn_diag f10 f11))
  have hre : (gowersIP2Z N f00 f01 f00 f01 * gowersIP2Z N f10 f11 f10 f11) *
      (gowersIP2Z N f00 f01 f00 f01 * gowersIP2Z N f10 f11 f10 f11) =
      (gowersIP2Z N f00 f01 f00 f01 * gowersIP2Z N f00 f01 f00 f01) *
      (gowersIP2Z N f10 f11 f10 f11 * gowersIP2Z N f10 f11 f10 f11) := by
    rw [Int.mul_assoc, ← Int.mul_assoc (gowersIP2Z N f10 f11 f10 f11),
        Int.mul_comm (gowersIP2Z N f10 f11 f10 f11) (gowersIP2Z N f00 f01 f00 f01),
        Int.mul_assoc (gowersIP2Z N f00 f01 f00 f01), ← Int.mul_assoc]
  rw [hre] at hsq
  have hprod := Int.mul_le_mul (hdiag f00 f01) (hdiag f10 f11)
    (int_sq_nonneg _) (Int.mul_nonneg (gowersU2_nonneg N f00) (gowersU2_nonneg N f01))
  have htr := Int.le_trans hsq hprod
  have hlhs : (gowersIP2Z N f00 f01 f10 f11) ^ 4 =
      (gowersIP2Z N f00 f01 f10 f11 * gowersIP2Z N f00 f01 f10 f11) *
      (gowersIP2Z N f00 f01 f10 f11 * gowersIP2Z N f00 f01 f10 f11) := by
    simp [Int.pow_succ, Int.mul_assoc]
  rw [← hlhs] at htr
  rw [← Int.mul_assoc] at htr
  exact htr

/-- Cyclic k-AP count on Z/NZ (including d = 0 diagonal). -/
def isCyclicKAPAt (N k : Nat) (A : Nat → Bool) (x d : Nat) : Bool :=
  (List.range k).all (fun j => A ((x + j * d) % N))

def cyclicKAPCount (N k : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun x => sumNat N (fun d => if isCyclicKAPAt N k A x d then 1 else 0))

/-- N019: Exact Cyclic `k`-AP Trivial Diagonal Floor (`|A| ≤ T_k^{cyc}(N, A)` for all `N > 0, k`). -/
theorem n019_cyclic_kap_diagonal_floor (N k : Nat) (hN : 0 < N) (A : Nat → Bool) :
    cardOn N A ≤ cyclicKAPCount N k A := by
  unfold cardOn cyclicKAPCount
  refine sumNat_le (fun x hx => ?_)
  have hd0 : (if isCyclicKAPAt N k A x 0 then 1 else 0) ≤
      sumNat N (fun d => if isCyclicKAPAt N k A x d then 1 else 0) :=
    sumNat_le_of_mem hN (fun d => if isCyclicKAPAt N k A x d then 1 else 0)
  have hdiag : (if A x then 1 else 0) ≤ (if isCyclicKAPAt N k A x 0 then 1 else 0) := by
    cases hAx : A x
    · simp
    · have hall : isCyclicKAPAt N k A x 0 = true := by
        unfold isCyclicKAPAt
        rw [List.all_eq_true]
        intro j _
        simp [Nat.mod_eq_of_lt hx, hAx]
      simp [hall]
  exact Nat.le_trans hdiag hd0

/-- Cyclic sumset representation count and cyclic additive energy on Z/NZ. -/
def repSumMod (N : Nat) (A : Nat → Bool) (s : Nat) : Nat :=
  sumNat N (fun a => if A a && A (subMod N s a) then 1 else 0)

def energyMod (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun s => repSumMod N A s * repSumMod N A s)

/-- N020: Exact Gowers `U^2_Z(1_A) = E_{Z/NZ}(A)` Cyclic Additive Energy Identity. -/
theorem n020_gowers_U2_eq_cyclic_energy (N : Nat) (hN : 0 < N) (A : Nat → Bool) :
    gowersU2Z N (fun x => if A x then 1 else 0) = (energyMod N A : Int) := by
  let f : Nat → Int := fun x => if A x then 1 else 0
  have hcast_sum : ∀ k (g : Nat → Nat), (sumNat k g : Int) = sumInt k (fun i => (g i : Int)) := by
    intro k g; induction k with
    | zero => rfl
    | succ m ih => simp [sumNat, sumInt, ih]
  -- Expand both sides as quadruples a + b ≡ c + d (mod N)!
  have hu2 : gowersU2Z N f =
      sumInt N (fun x => sumInt N (fun y => sumInt N (fun h =>
        (f x * f ((x + h) % N)) * (f y * f ((y + h) % N))))) := by
    unfold gowersU2Z
    have h1 : ∀ h, (sumInt N (fun x => f x * f ((x + h) % N))) * (sumInt N (fun y => f y * f ((y + h) % N))) =
        sumInt N (fun x => sumInt N (fun y => (f x * f ((x + h) % N)) * (f y * f ((y + h) % N)))) := by
      intro h
      rw [← sumInt_mul_right]
      exact sumInt_congr (fun x _ => (sumInt_mul_left N _ _).symm)
    rw [sumInt_congr (fun h _ => h1 h)]
    rw [sumInt_swap]
    refine sumInt_congr (fun x _ => sumInt_swap N N _)
  -- In inner sum over y and h, set s = (x + y + h) % N -> y = subMod N s ((x + h) % N)
  have hE : (energyMod N A : Int) =
      sumInt N (fun s => sumInt N (fun a => sumInt N (fun c =>
        (f a * f (subMod N s a)) * (f c * f (subMod N s c))))) := by
    unfold energyMod; rw [hcast_sum]
    refine sumInt_congr (fun s _ => ?_)
    have hr : (repSumMod N A s : Int) = sumInt N (fun a => f a * f (subMod N s a)) := by
      unfold repSumMod; rw [hcast_sum]
      refine sumInt_congr (fun a _ => ?_)
      dsimp only [f]; cases A a <;> cases A (subMod N s a) <;> rfl
    rw [Int.natCast_mul, hr, ← sumInt_mul_right]
    exact sumInt_congr (fun a _ => (sumInt_mul_left N _ _).symm)
  rw [hu2, hE]
  -- Swap outer sums on RHS: s, a, c -> a, c, s, then reindex s ↦ (a + c + h) % N -> h = subMod N (subMod N s c) a
  conv => rhs; rw [sumInt_swap]
  have hsw2 : sumInt N (fun a => sumInt N (fun s => sumInt N (fun c =>
      (f a * f (subMod N s a)) * (f c * f (subMod N s c))))) =
      sumInt N (fun a => sumInt N (fun c => sumInt N (fun s =>
      (f a * f (subMod N s a)) * (f c * f (subMod N s c))))) :=
    sumInt_congr (fun a _ => sumInt_swap N N _)
  conv => rhs; rw [hsw2]
  refine sumInt_congr (fun x hx => sumInt_congr (fun y hy => ?_))
  -- Reindex h ↦ s = (y + x + h) % N, inverse s ↦ subMod N s ((x + y) % N)
  have hbij := sumInt_bij (N := N)
    (fun h => (h + (x + y) % N) % N)
    (fun s => subMod N s ((x + y) % N))
    (fun s => (f x * f (subMod N s x)) * (f y * f (subMod N s y)))
    (fun _ _ => Nat.mod_lt _ hN) (fun s _ => subMod_lt hN s ((x + y) % N))
    (fun _ hh => subMod_add_cancel hN hh) (fun _ hs => add_subMod_cancel hN hs)
  rw [← hbij]
  refine sumInt_congr (fun h _ => ?_)
  have hsx : subMod N ((h + (x + y) % N) % N) x = (y + h) % N := by
    apply subMod_eq_of_int_emod hN
    rw [Int.natCast_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
        Int.natCast_add, Int.sub_emod, Int.add_emod, Int.natCast_emod, Int.emod_emod,
        ← Int.add_emod, ← Int.sub_emod, Int.natCast_add, Int.natCast_add]
    congr 1; omega
  have hsy : subMod N ((h + (x + y) % N) % N) y = (x + h) % N := by
    apply subMod_eq_of_int_emod hN
    rw [Int.natCast_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
        Int.natCast_add, Int.sub_emod, Int.add_emod, Int.natCast_emod, Int.emod_emod,
        ← Int.add_emod, ← Int.sub_emod, Int.natCast_add, Int.natCast_add]
    congr 1; omega
  rw [hsx, hsy]
  let a := f x; let b := f ((x + h) % N); let c := f y; let d := f ((y + h) % N)
  change (a * b) * (c * d) = (a * d) * (c * b)
  rw [Int.mul_assoc a b (c * d), Int.mul_comm b (c * d), Int.mul_assoc c d b,
      Int.mul_comm c (d * b), ← Int.mul_assoc a (d * b) c, ← Int.mul_assoc a d b,
      Int.mul_assoc (a * d) b c, Int.mul_comm b c]

end
end Frontier100.Part02
