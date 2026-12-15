module

public import Frontier100.Core

/-!
# Frontier100.Part01_SiftingIterationBounds — Pillar 1 (N001–N010)
Upgrading Winning Front A01: Raghavan 1/6 Ladder, General Contraction Escape, Dyadic L^{2^m} Hölder Tower,
Physical-Space Convolution Conservation, Balanced 3-AP Identity, Shift Variance & Almost-Periodicity.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
All theorems 100% zero-Mathlib and 100% choice-free (`[propext, Quot.sound]`).
-/

namespace Frontier100.Part01

@[expose] public section

open Frontier100

def sumPow (q T : Nat) : Nat := sumNat T (fun t => (t + 1) ^ q)
def sumGeomBase (r q m : Nat) : Nat := sumNat m (fun j => (r ^ j) ^ q)

private theorem succ_pow_le_pow_add_mul (a q : Nat) :
    (a + 1) ^ (q + 1) ≤ a ^ (q + 1) + (q + 1) * (a + 1) ^ q := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hmul : (a + 1) ^ (k + 2) = (a + 1) ^ (k + 1) * (a + 1) := by simp [Nat.pow_succ]
    rw [hmul]
    have h1 := Nat.mul_le_mul_right (a + 1) ih
    have h2 : (a ^ (k + 1) + (k + 1) * (a + 1) ^ k) * (a + 1) =
        a ^ (k + 1) * a + a ^ (k + 1) + (k + 1) * ((a + 1) ^ k * (a + 1)) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have h3 : a ^ (k + 1) ≤ (a + 1) ^ (k + 1) := nat_pow_le_pow_left (Nat.le_succ a) (k + 1)
    have h4 : a ^ (k + 1) * a = a ^ (k + 2) := by simp [Nat.pow_succ]
    have h5 : (a + 1) ^ k * (a + 1) = (a + 1) ^ (k + 1) := by simp [Nat.pow_succ]
    have h6 : (k + 2) * (a + 1) ^ (k + 1) = (k + 1) * (a + 1) ^ (k + 1) + (a + 1) ^ (k + 1) :=
      Nat.succ_mul (k + 1) ((a + 1) ^ (k + 1))
    rw [h2, h4, h5] at h1
    change (a + 1) ^ (k + 1) * (a + 1) ≤ a ^ (k + 2) + (k + 2) * (a + 1) ^ (k + 1)
    omega

/-- N001: Exact Raghavan (March 2026, q=5 ⇒ θ=1/6) Faulhaber Wall & Strict Inequality for T ≥ 1. -/
theorem n001_raghavan_q5_faulhaber_wall (T : Nat) (hT : 1 ≤ T) :
    T ^ 6 < 6 * sumPow 5 T := by
  induction T with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => decide
    | succ t' =>
      have hih := ih (by omega)
      have hstep : (t' + 1 + 1) ^ 6 ≤ (t' + 1) ^ 6 + 6 * (t' + 1 + 1) ^ 5 :=
        succ_pow_le_pow_add_mul (t' + 1) 5
      change (t' + 1 + 1) ^ 6 < 6 * (sumPow 5 (t' + 1) + (t' + 1 + 1) ^ 5)
      rw [Nat.mul_add]
      omega

/-- N002: Exact General Contraction Base r ≥ 2 Power-Law Escape: (r^q - 1) ∑ (r^j)^q + 1 = (r^m)^q. -/
theorem n002_general_base_power_law_escape (r q m : Nat) (hr : 1 ≤ r) (_hq : 1 ≤ q) :
    (r ^ q - 1) * sumGeomBase r q m + 1 = (r ^ m) ^ q := by
  induction m with
  | zero =>
    unfold sumGeomBase
    simp [sumNat]
  | succ k ih =>
    unfold sumGeomBase at ih ⊢
    simp only [sumNat, Nat.mul_add]
    have hge1 : 1 ≤ r ^ q := Nat.one_le_pow q r (by omega)
    have hpow : (r ^ (k + 1)) ^ q = r ^ q * (r ^ k) ^ q := by
      rw [Nat.pow_succ, Nat.mul_comm (r ^ k) r, mul_pow_eq]
    have hdist : (r ^ q - 1) * (r ^ k) ^ q + (r ^ k) ^ q = r ^ q * (r ^ k) ^ q := by
      rw [Nat.sub_mul, Nat.one_mul]
      have hle : (r ^ k) ^ q ≤ r ^ q * (r ^ k) ^ q := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [hpow]; omega

/-- N003: Exact Hybrid Block-Doubling Sifting Schedule (B inner micro-steps per halving epoch). -/
theorem n003_hybrid_block_doubling_cost (B q m : Nat) (hq : 1 ≤ q) :
    (2 ^ q - 1) * sumNat m (fun j => B * (2 ^ j) ^ q) + B = B * (2 ^ m) ^ q := by
  rw [sumNat_mul_left]
  have hbase := n002_general_base_power_law_escape 2 q m (by omega) hq
  unfold sumGeomBase at hbase
  have hmul := congrArg (fun x => B * x) hbase
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have hcomm : (2 ^ q - 1) * (B * sumNat m (fun j => (2 ^ j) ^ q)) =
      B * ((2 ^ q - 1) * sumNat m (fun j => (2 ^ j) ^ q)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ q - 1) B, Nat.mul_assoc]
  rw [hcomm]; exact hmul

/-- N004: Exact Dyadic L^{2^m} Integer Hölder Tower (Kelley–Meka physical-space engine for ALL m). -/
theorem n004_dyadic_holder_tower (m N : Nat) (f : Nat → Int) :
    (sumInt N f) ^ (2 ^ m) ≤ (N : Int) ^ (2 ^ m - 1) * sumInt N (fun i => (f i) ^ (2 ^ m)) := by
  induction m generalizing f with
  | zero =>
    simp only [Nat.pow_zero, Nat.sub_self, Int.pow_zero, Int.one_mul, Int.pow_one]
    exact Int.le_refl _
  | succ k ih =>
    have hcs := sumInt_sq_le N f
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2k_pos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have hnn_n : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
    have hnn_sq : 0 ≤ (sumInt N f) * (sumInt N f) := int_sq_nonneg _
    have hnn_rhs1 : 0 ≤ (N : Int) * sumInt N (fun i => f i * f i) :=
      Int.mul_nonneg hnn_n (sumInt_nonneg (fun _ _ => int_sq_nonneg _))
    -- Raise hcs to power 2^k via monotone squaring/induction on e
    have hpow_le : ∀ (e : Nat) (a b : Int), 0 ≤ a → a ≤ b → a ^ e ≤ b ^ e := by
      intro e a b ha hab
      induction e with
      | zero => simp only [Int.pow_zero]; exact Int.le_refl 1
      | succ j ihj =>
        simp only [Int.pow_succ]
        exact Int.mul_le_mul ihj hab ha (Int.pow_nonneg (Int.le_trans ha hab))
    have h1 := hpow_le (2 ^ k) _ _ hnn_sq hcs
    rw [int_sq_eq_pow2, ← Int.pow_mul, ← hpow2, Int.mul_pow] at h1
    have hih := ih (fun i => f i * f i)
    have h2 := Int.mul_le_mul_of_nonneg_left hih (Int.pow_nonneg (m := 2 ^ k) hnn_n)
    have htrans := Int.le_trans h1 h2
    have hNexp : (N : Int) ^ (2 ^ k) * (N : Int) ^ (2 ^ k - 1) = (N : Int) ^ (2 ^ (k + 1) - 1) := by
      rw [← Int.pow_add]
      congr 1; omega
    have hfn : sumInt N (fun i => (f i * f i) ^ (2 ^ k)) = sumInt N (fun i => (f i) ^ (2 ^ (k + 1))) :=
      sumInt_congr (fun i _ => by rw [int_sq_eq_pow2, ← Int.pow_mul, ← hpow2])
    rw [← Int.mul_assoc, hNexp, hfn] at htrans
    exact htrans

/-- Cyclic convolution of Boolean indicators on Z/NZ. -/
def convMod (N : Nat) (A B : Nat → Bool) (s : Nat) : Nat :=
  sumNat N (fun x => if A x && B (subMod N s x) then 1 else 0)

/-- N005: Exact Convolution-Mass Conservation & L^2 Energy Lower Bound on Z/NZ. -/
theorem n005_convolution_mass_and_l2_floor (N : Nat) (hN : 0 < N) (A B : Nat → Bool) :
    sumNat N (convMod N A B) = cardOn N A * cardOn N B ∧
    (cardOn N A * cardOn N B) * (cardOn N A * cardOn N B) ≤
      N * sumNat N (fun s => convMod N A B s * convMod N A B s) := by
  have hmass : sumNat N (convMod N A B) = cardOn N A * cardOn N B := by
    unfold convMod
    rw [sumNat_swap]
    have hinner : ∀ x, x < N →
        sumNat N (fun s => if A x && B (subMod N s x) then 1 else 0) =
        (if A x then 1 else 0) * cardOn N B := by
      intro x _
      cases hAx : A x
      · simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul]
        rw [sumNat_const]; omega
      · simp only [Bool.true_and, ite_true, Nat.one_mul]
        exact sumNat_bij (N := N) (fun s => subMod N s x) (fun y => (y + x) % N)
          (fun y => if B y then 1 else 0)
          (fun s _ => subMod_lt hN s x)
          (fun _ _ => Nat.mod_lt _ hN)
          (fun _ hs => add_subMod_cancel hN hs)
          (fun _ hy => subMod_add_cancel hN hy)
    rw [sumNat_congr hinner, sumNat_mul_right]; rfl
  refine ⟨hmass, ?_⟩
  have hcs := sumNat_sq_le N (convMod N A B)
  rwa [hmass] at hcs

/-- Cleared-denominator balanced indicator `f_A(x) = N * 1_A(x) - |A|` on `Z/NZ`. -/
def balInd (N : Nat) (A : Nat → Bool) (x : Nat) : Int :=
  (if A x then (N : Int) else 0) - (cardOn N A : Int)

/-- N006: Exact Balanced Indicator Zero-Mean & Exact L^2 Variance `N * |A| * (N - |A|)`. -/
theorem n006_balanced_indicator_zero_mean_variance (N : Nat) (A : Nat → Bool) :
    sumInt N (balInd N A) = 0 ∧
    sumInt N (fun x => balInd N A x * balInd N A x) =
      (N : Int) * (cardOn N A : Int) * ((N : Int) - (cardOn N A : Int)) := by
  have hsum_ind : sumInt N (fun x => if A x then (N : Int) else 0) = (N : Int) * (cardOn N A : Int) := by
    have hcast : ∀ k, sumInt k (fun x => if A x then (N : Int) else 0) =
        (N : Int) * (sumNat k (fun x => if A x then 1 else 0) : Int) := by
      intro k; induction k with
      | zero => simp [sumInt, sumNat]
      | succ m ih =>
        simp only [sumInt, sumNat, ih, Int.natCast_add]
        cases A m <;> simp [Int.mul_add]
    exact hcast N
  have hzero : sumInt N (balInd N A) = 0 := by
    unfold balInd
    have hsub : sumInt N (fun x => (if A x then (N : Int) else 0) - (cardOn N A : Int)) =
        sumInt N (fun x => if A x then (N : Int) else 0) + sumInt N (fun _ => -(cardOn N A : Int)) := by
      rw [← sumInt_add]
      exact sumInt_congr (fun _ _ => Int.sub_eq_add_neg)
    rw [hsub, hsum_ind, sumInt_const, Int.mul_neg]
    exact Int.add_right_neg _
  refine ⟨hzero, ?_⟩
  have hsq_term : ∀ x, balInd N A x * balInd N A x =
      (N : Int) * (if A x then (N : Int) else 0) +
      (-(2 * (cardOn N A : Int))) * (if A x then (N : Int) else 0) +
      (cardOn N A : Int) * (cardOn N A : Int) := by
    intro x
    unfold balInd
    cases A x <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · rw [Int.zero_sub, Int.neg_mul_neg, Int.mul_zero, Int.mul_zero, Int.zero_add, Int.zero_add]
    · rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.two_mul, Int.add_mul,
          Int.mul_comm (cardOn N A : Int) (N : Int)]
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      rw [Int.add_assoc ((N : Int) * (N : Int)), ← Int.add_assoc (-((N : Int) * (cardOn N A : Int))),
          Int.add_comm (-((N : Int) * (cardOn N A : Int)) + -((N : Int) * (cardOn N A : Int))),
          ← Int.add_assoc ((N : Int) * (N : Int))]
      rw [Int.add_assoc ((N : Int) * (N : Int)),
          Int.add_comm ((cardOn N A : Int) * (cardOn N A : Int)), ← Int.add_assoc, ← Int.neg_add]
  rw [sumInt_congr (fun x _ => hsq_term x), sumInt_add, sumInt_add,
      sumInt_mul_left, sumInt_mul_left, hsum_ind, sumInt_const]
  let nI : Int := (N : Int)
  let cI : Int := (cardOn N A : Int)
  change nI * (nI * cI) + (-(2 * cI)) * (nI * cI) + nI * (cI * cI) = nI * cI * (nI - cI)
  rw [Int.mul_sub, Int.neg_mul, Int.two_mul, Int.add_mul, Int.neg_add]
  have h1 : nI * (nI * cI) = nI * cI * nI := Int.mul_comm nI (nI * cI)
  have h2 : cI * (nI * cI) = nI * cI * cI := by
    rw [Int.mul_comm cI (nI * cI)]
  have h3 : nI * (cI * cI) = nI * cI * cI := by rw [← Int.mul_assoc]
  rw [h1, h2, h3, Int.sub_eq_add_neg]
  rw [Int.add_assoc (nI * cI * nI), Int.add_assoc (-(nI * cI * cI)),
      Int.add_left_neg (nI * cI * cI), Int.add_zero]

/-- Unnormalized cyclic 3-AP count of a subset `A` and multilinear 3-AP form on `Z/NZ`. -/
def ap3CountZ (N : Nat) (A : Nat → Bool) : Int :=
  sumInt N (fun x => sumInt N (fun d =>
    if A x && A ((x + d) % N) && A ((x + 2 * d) % N) then 1 else 0))

def ap3FormZ (N : Nat) (f0 f1 f2 : Nat → Int) : Int :=
  sumInt N (fun x => sumInt N (fun d =>
    f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N)))

private theorem ap3FormZ_zero_of_sum0_right (N : Nat) (hN : 0 < N) (f0 f1 : Nat → Int)
    (h1 : sumInt N f1 = 0) :
    sumInt N (fun x => sumInt N (fun d => f0 x * f1 ((x + d) % N))) = 0 := by
  have hinner : ∀ x, x < N → sumInt N (fun d => f0 x * f1 ((x + d) % N)) = 0 := by
    intro x _
    rw [sumInt_mul_left]
    have hbij : sumInt N (fun d => f1 ((x + d) % N)) = sumInt N f1 := by
      have hcomm : sumInt N (fun d => f1 ((x + d) % N)) = sumInt N (fun d => f1 ((d + x) % N)) :=
        sumInt_congr (fun d _ => by rw [Nat.add_comm])
      rw [hcomm]
      exact sumInt_bij (N := N) (fun d => (d + x) % N) (fun y => subMod N y x) f1
        (fun _ _ => Nat.mod_lt _ hN) (fun y _ => subMod_lt hN y x)
        (fun _ hd => subMod_add_cancel hN hd) (fun _ hy => add_subMod_cancel hN hy)
    rw [hbij, h1, Int.mul_zero]
  rw [sumInt_congr hinner, sumInt_const, Int.mul_zero]

private theorem ap3FormZ_zero_of_sum0_two (N : Nat) (hN : 1 < N) (hodd : Nat.gcd 2 N = 1)
    (f0 f2 : Nat → Int) (h2 : sumInt N f2 = 0) :
    sumInt N (fun x => sumInt N (fun d => f0 x * f2 ((x + 2 * d) % N))) = 0 := by
  have hNpos : 0 < N := by omega
  have hinner : ∀ x, x < N → sumInt N (fun d => f0 x * f2 ((x + 2 * d) % N)) = 0 := by
    intro x _
    rw [sumInt_mul_left]
    have hbij : sumInt N (fun d => f2 ((x + 2 * d) % N)) = sumInt N f2 := by
      have hstep1 : sumInt N (fun d => f2 ((x + 2 * d) % N)) =
          sumInt N (fun d => f2 ((x + (2 * d) % N) % N)) :=
        sumInt_congr (fun d _ => by rw [Nat.add_mod x (2 * d), Nat.add_mod x ((2 * d) % N), Nat.mod_mod])
      rw [hstep1]
      have hstep2 : sumInt N (fun d => f2 ((x + (2 * d) % N) % N)) =
          sumInt N (fun y => f2 ((x + y) % N)) :=
        sumInt_bij (N := N) (fun d => (2 * d) % N) (fun y => (modInv 2 N * y) % N)
          (fun y => f2 ((x + y) % N))
          (fun _ _ => Nat.mod_lt _ hNpos) (fun _ _ => Nat.mod_lt _ hNpos)
          (fun _ hd => mul_modInv_cancel hN hodd hd)
          (fun _ hy => mul_modInv_cancel_right hN hodd hy)
      rw [hstep2]
      have hcomm : sumInt N (fun y => f2 ((x + y) % N)) = sumInt N (fun y => f2 ((y + x) % N)) :=
        sumInt_congr (fun y _ => by rw [Nat.add_comm])
      rw [hcomm]
      exact sumInt_bij (N := N) (fun y => (y + x) % N) (fun z => subMod N z x) f2
        (fun _ _ => Nat.mod_lt _ hNpos) (fun z _ => subMod_lt hNpos z x)
        (fun _ hy => subMod_add_cancel hNpos hy) (fun _ hz => add_subMod_cancel hNpos hz)
    rw [hbij, h2, Int.mul_zero]
  rw [sumInt_congr hinner, sumInt_const, Int.mul_zero]

/-- N007: Exact Balanced 3-AP Deviation Identity on Z/NZ for ALL odd N > 1:
    `N^3 * T_3(A) = N^2 * |A|^3 + S_3(f_A)` (all 6 linear & quadratic cross-terms vanish identically!). -/
theorem n007_balanced_3ap_exact_identity (N : Nat) (hN : 1 < N) (hodd : Nat.gcd 2 N = 1)
    (A : Nat → Bool) :
    (N : Int) ^ 3 * ap3CountZ N A =
      (N : Int) ^ 2 * (cardOn N A : Int) ^ 3 + ap3FormZ N (balInd N A) (balInd N A) (balInd N A) := by
  have hNpos : 0 < N := by omega
  let f := balInd N A
  let c : Int := (cardOn N A : Int)
  have hf0 : sumInt N f = 0 := (n006_balanced_indicator_zero_mean_variance N A).1
  -- Rewrite LHS as sum_{x,d} (f x + c) * (f (x+d) + c) * (f (x+2d) + c)
  have hpt : ∀ x d,
      (N : Int) ^ 3 * (if A x && A ((x + d) % N) && A ((x + 2 * d) % N) then (1 : Int) else 0) =
      (f x + c) * (f ((x + d) % N) + c) * (f ((x + 2 * d) % N) + c) := by
    intro x d
    have hfc : ∀ u, f u + c = if A u then (N : Int) else 0 := by
      intro u; dsimp only [f, c]; unfold balInd; rw [Int.sub_add_cancel]
    rw [hfc, hfc, hfc]
    cases A x <;> cases A ((x + d) % N) <;> cases A ((x + 2 * d) % N) <;>
      simp [Int.pow_succ, Int.mul_assoc]
  have hlhs : (N : Int) ^ 3 * ap3CountZ N A =
      sumInt N (fun x => sumInt N (fun d => (f x + c) * (f ((x + d) % N) + c) * (f ((x + 2 * d) % N) + c))) := by
    unfold ap3CountZ
    rw [← sumInt_mul_left]
    refine sumInt_congr (fun x _ => ?_)
    rw [← sumInt_mul_left]
    exact sumInt_congr (fun d _ => hpt x d)
  rw [hlhs]
  -- Expand (a + c)(b + c)(g + c) = a*b*g + c*(a*b) + c*(a*g) + c*(b*g) + c^2*a + c^2*b + c^2*g + c^3
  have hexp : ∀ a b g : Int,
      (a + c) * (b + c) * (g + c) =
      (((((((a * b * g + c * (a * b)) + c * (a * g)) + c * (b * g)) +
        (c * c) * a) + (c * c) * b) + (c * c) * g) + c * c * c) := by
    intro a b g
    simp only [Int.add_mul, Int.mul_add]
    have h1 : a * b * c = c * (a * b) := Int.mul_comm _ _
    have h2 : a * c * g = c * (a * g) := by
      rw [Int.mul_assoc, Int.mul_comm c g, ← Int.mul_assoc, Int.mul_comm (a * g) c]
    have h3 : c * b * g = c * (b * g) := Int.mul_assoc c b g
    have h4 : a * c * c = (c * c) * a := by rw [Int.mul_assoc, Int.mul_comm a (c * c)]
    have h5 : c * b * c = (c * c) * b := by rw [Int.mul_comm c b, Int.mul_assoc, Int.mul_comm b (c * c)]
    rw [h1, h2, h3, h4, h5]
    omega
  rw [sumInt_congr (fun x _ => sumInt_congr (fun d _ => hexp (f x) (f ((x + d) % N)) (f ((x + 2 * d) % N))))]
  simp only [sumInt_add]
  have hp1 : sumInt N (fun x => sumInt N (fun d => c * (f x * f ((x + d) % N)))) =
      c * sumInt N (fun x => sumInt N (fun d => f x * f ((x + d) % N))) := by
    rw [← sumInt_mul_left]; exact sumInt_congr (fun x _ => sumInt_mul_left N c _)
  have hp2 : sumInt N (fun x => sumInt N (fun d => c * (f x * f ((x + 2 * d) % N)))) =
      c * sumInt N (fun x => sumInt N (fun d => f x * f ((x + 2 * d) % N))) := by
    rw [← sumInt_mul_left]; exact sumInt_congr (fun x _ => sumInt_mul_left N c _)
  have hp3 : sumInt N (fun x => sumInt N (fun d => c * (f ((x + d) % N) * f ((x + 2 * d) % N)))) =
      c * sumInt N (fun x => sumInt N (fun d => f ((x + d) % N) * f ((x + 2 * d) % N))) := by
    rw [← sumInt_mul_left]; exact sumInt_congr (fun x _ => sumInt_mul_left N c _)
  have hp4 : sumInt N (fun x => sumInt N (fun _ => c * c * f x)) =
      (c * c) * sumInt N (fun x => sumInt N (fun _ => f x)) := by
    rw [← sumInt_mul_left]; exact sumInt_congr (fun x _ => sumInt_mul_left N (c * c) _)
  have hp5 : sumInt N (fun x => sumInt N (fun d => c * c * f ((x + d) % N))) =
      (c * c) * sumInt N (fun x => sumInt N (fun d => f ((x + d) % N))) := by
    rw [← sumInt_mul_left]; exact sumInt_congr (fun x _ => sumInt_mul_left N (c * c) _)
  have hp6 : sumInt N (fun x => sumInt N (fun d => c * c * f ((x + 2 * d) % N))) =
      (c * c) * sumInt N (fun x => sumInt N (fun d => f ((x + 2 * d) % N))) := by
    rw [← sumInt_mul_left]; exact sumInt_congr (fun x _ => sumInt_mul_left N (c * c) _)
  rw [hp1, hp2, hp3, hp4, hp5, hp6]
  -- All 6 cross-terms vanish identically!
  have hz1 : sumInt N (fun x => sumInt N (fun d => f x * f ((x + d) % N))) = 0 :=
    ap3FormZ_zero_of_sum0_right N hNpos f f hf0
  have hz2 : sumInt N (fun x => sumInt N (fun d => f x * f ((x + 2 * d) % N))) = 0 :=
    ap3FormZ_zero_of_sum0_two N hN hodd f f hf0
  have hz3 : sumInt N (fun x => sumInt N (fun d => f ((x + d) % N) * f ((x + 2 * d) % N))) = 0 := by
    rw [sumInt_swap]
    have hslice : ∀ d, d < N →
        sumInt N (fun x => f ((x + d) % N) * f ((x + 2 * d) % N)) =
        sumInt N (fun y => f y * f ((y + d) % N)) := by
      intro d _
      have hre : ∀ x, (x + 2 * d) % N = ((x + d) % N + d) % N := by
        intro x
        rw [Nat.add_mod ((x + d) % N), Nat.mod_mod, ← Nat.add_mod]
        have : x + d + d = x + 2 * d := by omega
        rw [this]
      rw [sumInt_congr (fun x _ => by rw [hre x])]
      exact sumInt_bij (N := N) (fun x => (x + d) % N) (fun y => subMod N y d)
        (fun y => f y * f ((y + d) % N))
        (fun _ _ => Nat.mod_lt _ hNpos) (fun y _ => subMod_lt hNpos y d)
        (fun _ hx => subMod_add_cancel hNpos hx) (fun _ hy => add_subMod_cancel hNpos hy)
    rw [sumInt_congr hslice, sumInt_swap]
    exact ap3FormZ_zero_of_sum0_right N hNpos f f hf0
  have hz4 : sumInt N (fun x => sumInt N (fun _ => f x)) = 0 := by
    rw [sumInt_congr (fun x _ => sumInt_const N (f x)), sumInt_mul_left, hf0, Int.mul_zero]
  have hz5 : sumInt N (fun x => sumInt N (fun d => f ((x + d) % N))) = 0 := by
    have h1 := ap3FormZ_zero_of_sum0_right N hNpos (fun _ => 1) f hf0
    simpa [Int.one_mul] using h1
  have hz6 : sumInt N (fun x => sumInt N (fun d => f ((x + 2 * d) % N))) = 0 := by
    have h1 := ap3FormZ_zero_of_sum0_two N hN hodd (fun _ => 1) f hf0
    simpa [Int.one_mul] using h1
  have hconst : sumInt N (fun _ => sumInt N (fun _ => c * c * c)) = (N : Int) ^ 2 * c ^ 3 := by
    rw [sumInt_congr (fun _ _ => sumInt_const N (c * c * c)), sumInt_const]
    rw [← Int.mul_assoc, int_sq_eq_pow2]
    congr 1; simp [Int.pow_succ, Int.mul_assoc]
  rw [hz1, hz2, hz3, hz4, hz5, hz6, hconst]
  simp only [Int.mul_zero, Int.add_zero]
  rw [Int.add_comm]
  rfl

/-- N008: Exact Physical-Space Shift-Difference Variance Identity for Zero-Mean Functions:
    `∑_{t,x} (f(x+t) - f(x))^2 = 2 * N * ∑_x f(x)^2`. -/
theorem n008_shift_difference_variance (N : Nat) (hN : 0 < N) (f : Nat → Int)
    (hmean : sumInt N f = 0) :
    sumInt N (fun t => sumInt N (fun x =>
      (f ((x + t) % N) - f x) * (f ((x + t) % N) - f x))) =
    2 * (N : Int) * sumInt N (fun x => f x * f x) := by
  have hexp : ∀ a b : Int, (a - b) * (a - b) = a * a + b * b + (-2) * (a * b) := by
    intro a b
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  rw [sumInt_congr (fun t _ => sumInt_congr (fun x _ => hexp (f ((x + t) % N)) (f x)))]
  simp only [sumInt_add, sumInt_mul_left]
  have h1 : sumInt N (fun t => sumInt N (fun x => f ((x + t) % N) * f ((x + t) % N))) =
      (N : Int) * sumInt N (fun x => f x * f x) := by
    have hslice : ∀ t, t < N →
        sumInt N (fun x => f ((x + t) % N) * f ((x + t) % N)) = sumInt N (fun x => f x * f x) := by
      intro t _
      exact sumInt_bij (N := N) (fun x => (x + t) % N) (fun y => subMod N y t)
        (fun y => f y * f y)
        (fun _ _ => Nat.mod_lt _ hN) (fun y _ => subMod_lt hN y t)
        (fun _ hx => subMod_add_cancel hN hx) (fun _ hy => add_subMod_cancel hN hy)
    rw [sumInt_congr hslice, sumInt_const]
  have h2 : sumInt N (fun _ => sumInt N (fun x => f x * f x)) =
      (N : Int) * sumInt N (fun x => f x * f x) := sumInt_const N _
  have h3 : sumInt N (fun t => sumInt N (fun x => f ((x + t) % N) * f x)) = 0 := by
    rw [sumInt_swap]
    have hcomm := sumInt_congr (n := N) (f := fun x => sumInt N (fun t => f ((x + t) % N) * f x))
      (g := fun x => sumInt N (fun t => f x * f ((x + t) % N)))
      (fun x _ => sumInt_congr (fun t _ => Int.mul_comm _ _))
    rw [hcomm]
    exact ap3FormZ_zero_of_sum0_right N hN f f hmean
  rw [h1, h2, h3, Int.mul_zero, Int.add_zero]
  rw [Int.two_mul, Int.add_mul]

/-- N009: Exact Croot–Sisask Almost-Periodicity Additive Triangle Inequality in Integer L^2. -/
theorem n009_almost_periodicity_l2_stability (N t1 t2 : Nat) (hN : 0 < N) (f : Nat → Int) :
    sumInt N (fun x => (f ((x + t1 + t2) % N) - f x) * (f ((x + t1 + t2) % N) - f x)) ≤
    2 * sumInt N (fun x => (f ((x + t1) % N) - f x) * (f ((x + t1) % N) - f x)) +
    2 * sumInt N (fun x => (f ((x + t2) % N) - f x) * (f ((x + t2) % N) - f x)) := by
  have hsq2 : ∀ a b : Int, (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
    intro a b
    have hnn := int_sq_nonneg (a - b)
    have h1 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
    have h2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    rw [h1] at hnn; rw [h2]; omega
  have hpt : ∀ x, x < N →
      (f ((x + t1 + t2) % N) - f x) * (f ((x + t1 + t2) % N) - f x) ≤
      2 * ((f ((x + t1 + t2) % N) - f ((x + t1) % N)) * (f ((x + t1 + t2) % N) - f ((x + t1) % N))) +
      2 * ((f ((x + t1) % N) - f x) * (f ((x + t1) % N) - f x)) := by
    intro x _
    have hdecomp : f ((x + t1 + t2) % N) - f x =
        (f ((x + t1 + t2) % N) - f ((x + t1) % N)) + (f ((x + t1) % N) - f x) := by omega
    rw [hdecomp]
    exact hsq2 _ _
  have hsum := sumInt_le hpt
  rw [sumInt_add, sumInt_mul_left, sumInt_mul_left] at hsum
  have hshift : sumInt N (fun x => (f ((x + t1 + t2) % N) - f ((x + t1) % N)) *
        (f ((x + t1 + t2) % N) - f ((x + t1) % N))) =
      sumInt N (fun y => (f ((y + t2) % N) - f y) * (f ((y + t2) % N) - f y)) := by
    have hre : ∀ x, (x + t1 + t2) % N = ((x + t1) % N + t2) % N := by
      intro x; rw [Nat.add_mod ((x + t1) % N), Nat.mod_mod, ← Nat.add_mod]
    rw [sumInt_congr (fun x _ => by rw [hre x])]
    exact sumInt_bij (N := N) (fun x => (x + t1) % N) (fun y => subMod N y t1)
      (fun y => (f ((y + t2) % N) - f y) * (f ((y + t2) % N) - f y))
      (fun _ _ => Nat.mod_lt _ hN) (fun y _ => subMod_lt hN y t1)
      (fun _ hx => subMod_add_cancel hN hx) (fun _ hy => add_subMod_cancel hN hy)
  rw [hshift, Int.add_comm] at hsum
  exact hsum

/-- N010: Exact Multiplicative Density-Increment Termination Ceiling:
    If `a_0 / N_0` grows by factor `(m+1)/m` for `T` steps while staying `≤ 1`, then `(m+1)^T * a_0 ≤ m^T * N_0`. -/
theorem n010_density_increment_termination (m T : Nat) (a N : Nat → Nat)
    (hstep : ∀ t, t < T → (m + 1) * a t * N (t + 1) ≤ m * a (t + 1) * N t)
    (hcap : a T ≤ N T) (hpos : ∀ t, t ≤ T → 0 < N t) :
    (m + 1) ^ T * a 0 ≤ m ^ T * N 0 := by
  have hchain : ∀ k, k ≤ T → (m + 1) ^ k * a 0 * N k ≤ m ^ k * a k * N 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul]
      exact Nat.le_refl _
    | succ j ih =>
      have hih := ih (by omega)
      have hs := hstep j (by omega)
      have hmul1 : (m + 1) * ((m + 1) ^ j * a 0 * N j) * N (j + 1) ≤
          (m + 1) * (m ^ j * a j * N 0) * N (j + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (m + 1) hih)
      have hmul2 : m ^ j * N 0 * ((m + 1) * a j * N (j + 1)) ≤
          m ^ j * N 0 * (m * a (j + 1) * N j) :=
        Nat.mul_le_mul_left _ hs
      have hmid : (m + 1) * (m ^ j * a j * N 0) * N (j + 1) =
          m ^ j * N 0 * ((m + 1) * a j * N (j + 1)) := by
        calc (m + 1) * (m ^ j * a j * N 0) * N (j + 1)
          _ = ((m + 1) * (m ^ j * a j)) * N 0 * N (j + 1) := by rw [← Nat.mul_assoc (m + 1)]
          _ = (m ^ j * ((m + 1) * a j)) * N 0 * N (j + 1) := by
              rw [← Nat.mul_assoc (m + 1), Nat.mul_comm (m + 1) (m ^ j), Nat.mul_assoc (m ^ j)]
          _ = (m ^ j * N 0) * ((m + 1) * a j) * N (j + 1) := by
              rw [Nat.mul_assoc (m ^ j), Nat.mul_comm ((m + 1) * a j) (N 0), ← Nat.mul_assoc (m ^ j)]
          _ = m ^ j * N 0 * ((m + 1) * a j * N (j + 1)) := by rw [Nat.mul_assoc]
      have htr := Nat.le_trans hmul1 (by rw [hmid]; exact hmul2)
      have hL : (m + 1) * ((m + 1) ^ j * a 0 * N j) * N (j + 1) =
          N j * ((m + 1) ^ (j + 1) * a 0 * N (j + 1)) := by
        rw [Nat.pow_succ]
        calc (m + 1) * ((m + 1) ^ j * a 0 * N j) * N (j + 1)
          _ = ((m + 1) * (m + 1) ^ j * a 0) * N j * N (j + 1) := by
              rw [← Nat.mul_assoc (m + 1), ← Nat.mul_assoc (m + 1)]
          _ = ((m + 1) ^ j * (m + 1) * a 0) * N j * N (j + 1) := by
              rw [Nat.mul_comm (m + 1) ((m + 1) ^ j)]
          _ = N j * ((m + 1) ^ j * (m + 1) * a 0 * N (j + 1)) := by
              rw [Nat.mul_comm _ (N j), Nat.mul_assoc (N j)]
      have hR : m ^ j * N 0 * (m * a (j + 1) * N j) =
          N j * (m ^ (j + 1) * a (j + 1) * N 0) := by
        rw [Nat.pow_succ]
        calc m ^ j * N 0 * (m * a (j + 1) * N j)
          _ = (m ^ j * N 0 * (m * a (j + 1))) * N j := by rw [← Nat.mul_assoc]
          _ = N j * (m ^ j * N 0 * (m * a (j + 1))) := Nat.mul_comm _ _
          _ = N j * (m ^ j * m * a (j + 1) * N 0) := by
              congr 1
              rw [Nat.mul_assoc (m ^ j) (N 0), Nat.mul_comm (N 0) (m * a (j + 1)),
                  ← Nat.mul_assoc (m ^ j), ← Nat.mul_assoc (m ^ j)]
      rw [hL, hR] at htr
      exact Nat.le_of_mul_le_mul_left htr (hpos j (by omega))
  have hT := hchain T (Nat.le_refl T)
  have hfin : m ^ T * a T * N 0 ≤ m ^ T * N T * N 0 :=
    Nat.mul_le_mul_right (N 0) (Nat.mul_le_mul_left (m ^ T) hcap)
  have hle := Nat.le_trans hT hfin
  have hL : (m + 1) ^ T * a 0 * N T = N T * ((m + 1) ^ T * a 0) := Nat.mul_comm _ _
  have hR : m ^ T * N T * N 0 = N T * (m ^ T * N 0) := by
    rw [Nat.mul_comm (m ^ T) (N T), Nat.mul_assoc]
  rw [hL, hR] at hle
  exact Nat.le_of_mul_le_mul_left hle (hpos T (Nat.le_refl T))

end
end Frontier100.Part01
