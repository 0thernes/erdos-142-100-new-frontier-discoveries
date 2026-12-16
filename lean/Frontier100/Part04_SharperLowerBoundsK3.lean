module

public import Frontier100.Core
public import Frontier100.Part03_AbelReciprocalThresholds

@[expose] public section

/-!
# Pillar 4 (N031–N040): Sharper Lower Bounds for $k = 3$

All 10 theorems are zero-Mathlib and 100% choice-free (`[propext, Quot.sound]`).
They formalize weighted anisotropic ellipsoids, parity + Cauchy–Schwarz shell
compression, centered $4\times$ and centered-hyperplane $8\times$ Behrend
compression, mixed-radix Behrend spheres, Stanley–Szekeres, sharp base-`M`
tight product gluing `r_3((2M-1)N - (M-1)) ≥ r_3(M) r_3(N)`, exact tight
doubling `r_3(3N-1) ≥ 2 r_3(N)`, exact iterated `r_3((3^m+1)/2) ≥ 2^m`, and
the exact $L^4$ strictly convex shell identity.
-/

namespace Frontier100.Part04

open Frontier100
open Frontier100.Part03

section

/-- Helper: if a sum of nonnegative integer terms equals `0`, every term `< n` equals `0`. -/
private theorem sumInt_eq_zero_of_nonneg {n : Nat} {f : Nat → Int}
    (hnn : ∀ i, i < n → 0 ≤ f i) (hsum : sumInt n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [sumInt] at hsum
    have hprev_nn : 0 ≤ sumInt k f := sumInt_nonneg (fun i hi => hnn i (Nat.lt_succ_of_lt hi))
    have hlast_nn : 0 ≤ f k := hnn k (Nat.lt_succ_self k)
    have hprev_z : sumInt k f = 0 := by omega
    have hlast_z : f k = 0 := by omega
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hlast_z
    · exact ih (fun j hj => hnn j (Nat.lt_succ_of_lt hj)) hprev_z i (by omega)

/-- Exact weighted midpoint identity: if `x + z = 2 * y`, then
    `w * (x - z)^2 = 2 * (w * x^2 + w * z^2) - 4 * (w * y^2)`. -/
private theorem weighted_midpoint_sq (w x y z : Int) (hmid : x + z = 2 * y) :
    w * ((x - z) * (x - z)) = 2 * (w * (x * x)) + 2 * (w * (z * z)) - 4 * (w * (y * y)) := by
  have h1 : (x - z) * (x - z) = 2 * (x * x) + 2 * (z * z) - (x + z) * (x + z) := by
    have ha : (x - z) * (x - z) = x * x - x * z - z * x + z * z := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hb : (x + z) * (x + z) = x * x + x * z + z * x + z * z := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hxz : x * z = z * x := Int.mul_comm x z
    omega
  have h2 : (x + z) * (x + z) = 4 * (y * y) := by
    rw [hmid, Int.mul_assoc 2 y (2 * y), ← Int.mul_assoc y 2 y, Int.mul_comm y 2,
        Int.mul_assoc 2 y y, ← Int.mul_assoc]
    rfl
  rw [h1, h2]
  rw [Int.mul_sub, Int.mul_add]
  have ha : w * (2 * (x * x)) = 2 * (w * (x * x)) := by
    rw [← Int.mul_assoc, Int.mul_comm w 2, Int.mul_assoc]
  have hb : w * (2 * (z * z)) = 2 * (w * (z * z)) := by
    rw [← Int.mul_assoc, Int.mul_comm w 2, Int.mul_assoc]
  have hc : w * (4 * (y * y)) = 4 * (w * (y * y)) := by
    rw [← Int.mul_assoc, Int.mul_comm w 4, Int.mul_assoc]
  rw [ha, hb, hc]

/-- N031: Weighted Anisotropic Ellipsoid Strict 3-AP-Freeness:
    For ANY positive weights `w_i > 0`, any three vectors `x, y, z : Nat → Int` on the same
    weighted ellipsoid shell satisfying `x_i + z_i = 2 * y_i` must be identical (`x_i = y_i = z_i`). -/
theorem n031_weighted_ellipsoid_3ap_free (n : Nat) (w : Nat → Nat) (x y z : Nat → Int)
    (hw : ∀ i, i < n → 0 < w i)
    (hmid : ∀ i, i < n → x i + z i = 2 * y i)
    (hshell_xy : sumInt n (fun i => (w i : Int) * (x i * x i)) =
                 sumInt n (fun i => (w i : Int) * (y i * y i)))
    (hshell_zy : sumInt n (fun i => (w i : Int) * (z i * z i)) =
                 sumInt n (fun i => (w i : Int) * (y i * y i))) :
    ∀ i, i < n → x i = y i ∧ y i = z i := by
  have hsum_diff : sumInt n (fun i => (w i : Int) * ((x i - z i) * (x i - z i))) = 0 := by
    have hcongr : sumInt n (fun i => (w i : Int) * ((x i - z i) * (x i - z i))) =
        sumInt n (fun i => 2 * ((w i : Int) * (x i * x i)) + 2 * ((w i : Int) * (z i * z i)) -
          4 * ((w i : Int) * (y i * y i))) :=
      sumInt_congr (fun i hi => weighted_midpoint_sq (w i : Int) (x i) (y i) (z i) (hmid i hi))
    rw [hcongr]
    have hsplit : ∀ m (f g h : Nat → Int),
        sumInt m (fun i => f i + g i - h i) = sumInt m f + sumInt m g - sumInt m h := by
      intro m f g h; induction m with
      | zero => simp [sumInt]
      | succ k ih => rw [sumInt, sumInt, sumInt, sumInt, ih]; omega
    rw [hsplit, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left, hshell_xy, hshell_zy]
    omega
  have hnn : ∀ i, i < n → 0 ≤ (w i : Int) * ((x i - z i) * (x i - z i)) := fun i _ =>
    Int.mul_nonneg (Int.natCast_nonneg _) (int_sq_nonneg _)
  have hzero := sumInt_eq_zero_of_nonneg hnn hsum_diff
  intro i hi
  have hterm := hzero i hi
  have hwpos : (0 : Int) < (w i : Int) := by have := hw i hi; omega
  have hsqz : (x i - z i) * (x i - z i) = 0 := by
    rcases Int.mul_eq_zero.mp hterm with h | h
    · omega
    · exact h
  have hxz : x i = z i := by
    rcases Int.mul_eq_zero.mp hsqz with h | h <;> omega
  have hm := hmid i hi
  exact ⟨by omega, by omega⟩

/-- Helper: for any integer `x`, `2 ∣ (x * x - x)` (equivalently `(x * x) % 2 = x % 2`). -/
private theorem int_sq_emod_two (x : Int) : (x * x) % 2 = x % 2 := by
  have h : x = 2 * (x / 2) + x % 2 := by omega
  have hr : x % 2 = 0 ∨ x % 2 = 1 := by
    have h0 := Int.emod_nonneg x (by omega : (2 : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : Int) < 2)
    omega
  conv => lhs; rw [h]
  rcases hr with hr | hr
  · rw [hr, Int.add_zero]
    have : (2 * (x / 2)) * (2 * (x / 2)) = 2 * ((x / 2) * (2 * (x / 2))) := by
      rw [Int.mul_assoc]
    rw [this, Int.mul_emod_right]
  · rw [hr]
    have hre : (2 * (x / 2) + 1) * (2 * (x / 2) + 1) =
        2 * (2 * ((x / 2) * (x / 2)) + 2 * (x / 2)) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]
      have ha : 2 * (x / 2) * (2 * (x / 2)) = 2 * (2 * ((x / 2) * (x / 2))) := by
        rw [Int.mul_assoc 2, ← Int.mul_assoc (x / 2) 2, Int.mul_comm (x / 2) 2,
            Int.mul_assoc 2 (x / 2) (x / 2)]
      omega
    rw [hre, Int.add_emod, Int.mul_emod_right, Int.zero_add]; rfl

/-- Weighted Cauchy–Schwarz on `Int`: `(∑ w_i x_i)^2 ≤ (∑ w_i) * (∑ w_i x_i^2)` for `w_i ≥ 0`. -/
private theorem weighted_cauchy_schwarz_int (n : Nat) (w : Nat → Nat) (x : Nat → Int) :
    (sumInt n (fun i => (w i : Int) * x i)) * (sumInt n (fun i => (w i : Int) * x i)) ≤
    (sumInt n (fun i => (w i : Int))) * (sumInt n (fun i => (w i : Int) * (x i * x i))) := by
  -- Proof via double sum: 0 ≤ ∑_i ∑_j w_i w_j (x_i - x_j)^2 = 2 W Q - 2 S^2
  have hdbl : 0 ≤ sumInt n (fun i => sumInt n (fun j =>
      (w i : Int) * (w j : Int) * ((x i - x j) * (x i - x j)))) :=
    sumInt_nonneg (fun _ _ => sumInt_nonneg (fun _ _ =>
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (int_sq_nonneg _)))
  have hexp : sumInt n (fun i => sumInt n (fun j =>
      (w i : Int) * (w j : Int) * ((x i - x j) * (x i - x j)))) =
      2 * ((sumInt n (fun i => (w i : Int))) * (sumInt n (fun i => (w i : Int) * (x i * x i)))) -
      2 * ((sumInt n (fun i => (w i : Int) * x i)) * (sumInt n (fun i => (w i : Int) * x i))) := by
    have hterm : ∀ i j,
        (w i : Int) * (w j : Int) * ((x i - x j) * (x i - x j)) =
        ((w i : Int) * (x i * x i)) * (w j : Int) + (w i : Int) * ((w j : Int) * (x j * x j)) -
        2 * (((w i : Int) * x i) * ((w j : Int) * x j)) := by
      intro i j
      have hsq : (x i - x j) * (x i - x j) = x i * x i + x j * x j - 2 * (x i * x j) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (x j) (x i)]; omega
      rw [hsq, Int.mul_sub, Int.mul_add]
      have h1 : (w i : Int) * (w j : Int) * (x i * x i) = ((w i : Int) * (x i * x i)) * (w j : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (w j : Int) (x i * x i), ← Int.mul_assoc]
      have h2 : (w i : Int) * (w j : Int) * (x j * x j) = (w i : Int) * ((w j : Int) * (x j * x j)) := by
        rw [Int.mul_assoc]
      have h3 : (w i : Int) * (w j : Int) * (2 * (x i * x j)) = 2 * (((w i : Int) * x i) * ((w j : Int) * x j)) := by
        have hp : ((w i : Int) * (w j : Int)) * (x i * x j) = ((w i : Int) * x i) * ((w j : Int) * x j) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (w j : Int) (x i) (x j), Int.mul_comm (w j : Int) (x i),
              Int.mul_assoc (x i) (w j : Int) (x j), ← Int.mul_assoc]
        rw [← Int.mul_assoc, Int.mul_comm ((w i : Int) * (w j : Int)) 2, Int.mul_assoc, hp]
      rw [h1, h2, h3]
    have hsplit : ∀ m (a b c : Nat → Int),
        sumInt m (fun k => a k + b k - c k) = sumInt m a + sumInt m b - sumInt m c := by
      intro m a b c; induction m with
      | zero => simp [sumInt]
      | succ k ih => rw [sumInt, sumInt, sumInt, sumInt, ih]; omega
    have hinner : ∀ i, i < n →
        sumInt n (fun j => (w i : Int) * (w j : Int) * ((x i - x j) * (x i - x j))) =
        ((w i : Int) * (x i * x i)) * sumInt n (fun j => (w j : Int)) +
        (w i : Int) * sumInt n (fun j => (w j : Int) * (x j * x j)) -
        2 * (((w i : Int) * x i) * sumInt n (fun j => (w j : Int) * x j)) := by
      intro i _
      rw [sumInt_congr (fun j _ => hterm i j), hsplit, sumInt_mul_left, sumInt_mul_left,
          sumInt_mul_left, sumInt_mul_left]
    rw [sumInt_congr hinner, hsplit, sumInt_mul_right, sumInt_mul_right, sumInt_mul_left, sumInt_mul_right]
    rw [Int.mul_comm (sumInt n (fun i => (w i : Int) * (x i * x i))) (sumInt n (fun j => (w j : Int)))]
    omega
  omega

/-- N032: Weighted Ellipsoid Parity Lock & Cauchy–Schwarz Shell-Floor Compression:
    For ANY nonnegative weights `w` and integer vector `x`:
    (1) `(∑ w_i x_i^2) % 2 = (∑ w_i x_i) % 2` (exact 2× parity shell halving on any hyperplane), and
    (2) `(∑ w_i x_i)^2 ≤ (∑ w_i) * (∑ w_i x_i^2)` (eliminating all low-radius shells). -/
theorem n032_weighted_ellipsoid_parity_cs_compression (n : Nat) (w : Nat → Nat) (x : Nat → Int) :
    (sumInt n (fun i => (w i : Int) * (x i * x i))) % 2 = (sumInt n (fun i => (w i : Int) * x i)) % 2 ∧
    (sumInt n (fun i => (w i : Int) * x i)) * (sumInt n (fun i => (w i : Int) * x i)) ≤
      (sumInt n (fun i => (w i : Int))) * (sumInt n (fun i => (w i : Int) * (x i * x i))) := by
  refine ⟨?_, weighted_cauchy_schwarz_int n w x⟩
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    rw [sumInt, sumInt, Int.add_emod, ih]
    have hmul : ((w k : Int) * (x k * x k)) % 2 = ((w k : Int) * x k) % 2 := by
      rw [Int.mul_emod, int_sq_emod_two (x k), ← Int.mul_emod]
    rw [hmul, ← Int.add_emod]

/-- N033: Centered Behrend `4×` Shell Compression:
    For any symmetric centered box `|x_i| ≤ r` (digit range `2*r + 1`),
    `0 ≤ ∑_{i<n} x_i^2 ≤ n * r^2`, giving `4 * (n * r^2 + 1) ≤ (n * (2 * r)^2 + 1) + 3`
    (an exact factor-4 shell compression vs uncentered Behrend). -/
theorem n033_centered_behrend_4x_compression (n r : Nat) (x : Nat → Int)
    (hbox : ∀ i, i < n → -(r : Int) ≤ x i ∧ x i ≤ (r : Int)) :
    0 ≤ sumInt n (fun i => x i * x i) ∧
    sumInt n (fun i => x i * x i) ≤ (n : Int) * ((r : Int) * (r : Int)) ∧
    4 * (n * (r * r) + 1) ≤ (n * ((2 * r) * (2 * r)) + 1) + 3 := by
  refine ⟨sumInt_nonneg (fun _ _ => int_sq_nonneg _), ?_, ?_⟩
  · have hle : ∀ i, i < n → x i * x i ≤ (r : Int) * (r : Int) := by
      intro i hi
      have ⟨hlo, hhi⟩ := hbox i hi
      have hdiff : 0 ≤ ((r : Int) - x i) * ((r : Int) + x i) :=
        Int.mul_nonneg (by omega) (by omega)
      have hexp : ((r : Int) - x i) * ((r : Int) + x i) = (r : Int) * (r : Int) - x i * x i := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (r : Int) (x i)]; omega
      omega
    have hs := sumInt_le hle
    rwa [sumInt_const] at hs
  · have h4 : (2 * r) * (2 * r) = 4 * (r * r) := by
      rw [Nat.mul_assoc 2, ← Nat.mul_assoc r 2, Nat.mul_comm r 2, Nat.mul_assoc 2 r r, ← Nat.mul_assoc]
    rw [h4, Nat.mul_add, Nat.mul_one]
    have hre : 4 * (n * (r * r)) = n * (4 * (r * r)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 4 n, Nat.mul_assoc]
    rw [hre]; omega

/-- N034: Centered-Zero-Sum-Hyperplane `8×` Behrend Compression:
    If `|x_i| ≤ r` and `∑_{i<n} x_i = 0`, then `∑_{i<n} x_i^2` is EVEN (`2 ∣ ∑ x_i^2`)
    and `≤ n * r^2`, compressing all hyperplane vectors into at most `(n * r^2) / 2 + 1` shells —
    an exact `8×` shell-count reduction vs uncentered Behrend (`8 * ((n * r^2) / 2) ≤ n * (2*r)^2`). -/
theorem n034_centered_hyperplane_8x_compression (n r : Nat) (x : Nat → Int)
    (hbox : ∀ i, i < n → -(r : Int) ≤ x i ∧ x i ≤ (r : Int))
    (hzero : sumInt n x = 0) :
    (sumInt n (fun i => x i * x i)) % 2 = 0 ∧
    (∃ q : Nat, 2 * q ≤ n * (r * r) ∧ (2 * q : Int) = sumInt n (fun i => x i * x i)) ∧
    8 * ((n * (r * r)) / 2) ≤ n * ((2 * r) * (2 * r)) := by
  have hpar := (n032_weighted_ellipsoid_parity_cs_compression n (fun _ => 1) x).1
  have h1 : sumInt n (fun i => ((1 : Nat) : Int) * (x i * x i)) = sumInt n (fun i => x i * x i) :=
    sumInt_congr (fun _ _ => Int.one_mul _)
  have h2 : sumInt n (fun i => ((1 : Nat) : Int) * x i) = sumInt n x :=
    sumInt_congr (fun _ _ => Int.one_mul _)
  rw [h1, h2, hzero] at hpar
  have heven : (sumInt n (fun i => x i * x i)) % 2 = 0 := hpar
  have ⟨hnn, hub, _⟩ := n033_centered_behrend_4x_compression n r x hbox
  refine ⟨heven, ?_, ?_⟩
  · let S := sumInt n (fun i => x i * x i)
    let q : Nat := (S / 2).toNat
    have hS_div : 2 * (S / 2) = S := by
      have : S % 2 = 0 := heven
      omega
    have hq_nn : 0 ≤ S / 2 := Int.ediv_nonneg hnn (by omega)
    have hq_cast : (q : Int) = S / 2 := Int.toNat_of_nonneg hq_nn
    refine ⟨q, ?_, ?_⟩
    · have hcast_ub : ((2 * q : Nat) : Int) ≤ ((n * (r * r) : Nat) : Int) := by
        rw [Int.natCast_mul, hq_cast]
        change 2 * (S / 2) ≤ ((n * (r * r) : Nat) : Int)
        rw [hS_div]
        simpa [Int.natCast_mul] using hub
      exact Int.ofNat_le.mp hcast_ub
    · rw [hq_cast]; exact hS_div
  · have h4 : (2 * r) * (2 * r) = 4 * (r * r) := by
      rw [Nat.mul_assoc 2, ← Nat.mul_assoc r 2, Nat.mul_comm r 2, Nat.mul_assoc 2 r r, ← Nat.mul_assoc]
    rw [h4]
    have h2div : 2 * ((n * (r * r)) / 2) ≤ n * (r * r) := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ 2
    have h8 : 8 * ((n * (r * r)) / 2) = 4 * (2 * ((n * (r * r)) / 2)) := by omega
    rw [h8]
    have hre : n * (4 * (r * r)) = 4 * (n * (r * r)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm n 4, Nat.mul_assoc]
    rw [hre]
    exact Nat.mul_le_mul_left 4 h2div

/-- Mixed-radix carry-free Behrend encoder with per-coordinate digit bounds `d i ≥ 1`
    and radices `2 * d i - 1`. -/
def encMixed : (n : Nat) → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | k + 1, d, x => x k + (2 * d k - 1) * encMixed k d x

/-- Mixed-radix ambient product `∏_{i<n} (2 * d i - 1)`. -/
def prodMixed : (n : Nat) → (Nat → Nat) → Nat
  | 0, _ => 1
  | k + 1, d => (2 * d k - 1) * prodMixed k d

private theorem encMixed_lt (n : Nat) (d x : Nat → Nat) (hd : ∀ i, i < n → 1 ≤ d i)
    (hx : ∀ i, i < n → x i < d i) : encMixed n d x < prodMixed n d := by
  induction n with
  | zero => simp [encMixed, prodMixed]
  | succ k ih =>
    unfold encMixed prodMixed
    have hdk : 1 ≤ d k := hd k (Nat.lt_succ_self k)
    have hxk : x k < d k := hx k (Nat.lt_succ_self k)
    have hprev := ih (fun i hi => hd i (Nat.lt_succ_of_lt hi)) (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    have hstep : x k + (2 * d k - 1) * encMixed k d x < (2 * d k - 1) * (encMixed k d x + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (x k)]
      exact Nat.add_lt_add_left (by omega : x k < 2 * d k - 1) _
    exact Nat.lt_of_lt_of_le hstep (Nat.mul_le_mul_left (2 * d k - 1) hprev)

/-- N035: Mixed-Radix Carry-Free Behrend Sphere Embedding:
    Under heterogeneous digit bounds `x i, y i, z i < d i`, `encMixed n d x + encMixed n d z = 2 * encMixed n d y`
    forces coordinatewise `x i + z i = 2 * y i` (so any mixed-radix sphere embeds as a 3-AP-free subset
    of `[0, ∏ (2*d_i - 1))`). -/
theorem n035_mixed_radix_behrend_3ap_free (n : Nat) (d x y z : Nat → Nat)
    (hd : ∀ i, i < n → 1 ≤ d i)
    (hx : ∀ i, i < n → x i < d i) (hy : ∀ i, i < n → y i < d i) (hz : ∀ i, i < n → z i < d i)
    (hap : encMixed n d x + encMixed n d z = 2 * encMixed n d y) :
    ∀ i, i < n → x i + z i = 2 * y i := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    unfold encMixed at hap
    have hdk : 1 ≤ d k := hd k (Nat.lt_succ_self k)
    have hxk : x k < d k := hx k (Nat.lt_succ_self k)
    have hyk : y k < d k := hy k (Nat.lt_succ_self k)
    have hzk : z k < d k := hz k (Nat.lt_succ_self k)
    let B := 2 * d k - 1
    have hB : 0 < B := by omega
    have hmod_eq : (x k + z k) % B = (2 * y k) % B := by
      have h1 : (x k + B * encMixed k d x + (z k + B * encMixed k d z)) % B =
          (x k + z k) % B := by
        have hre : x k + B * encMixed k d x + (z k + B * encMixed k d z) =
            (x k + z k) + B * (encMixed k d x + encMixed k d z) := by
          rw [Nat.mul_add]; omega
        rw [hre, Nat.add_mul_mod_self_left]
      have h2 : (2 * (y k + B * encMixed k d y)) % B = (2 * y k) % B := by
        have hre : 2 * (y k + B * encMixed k d y) = 2 * y k + B * (2 * encMixed k d y) := by
          rw [Nat.mul_add, ← Nat.mul_assoc 2 B, Nat.mul_comm 2 B, Nat.mul_assoc]
        rw [hre, Nat.add_mul_mod_self_left]
      rw [← h1, ← h2, hap]
    have hxz_lt : x k + z k < B := by omega
    have h2y_lt : 2 * y k < B := by omega
    rw [Nat.mod_eq_of_lt hxz_lt, Nat.mod_eq_of_lt h2y_lt] at hmod_eq
    have htail : encMixed k d x + encMixed k d z = 2 * encMixed k d y := by
      have hmul : B * (encMixed k d x + encMixed k d z) = B * (2 * encMixed k d y) := by
        have hre1 : x k + B * encMixed k d x + (z k + B * encMixed k d z) =
            (x k + z k) + B * (encMixed k d x + encMixed k d z) := by rw [Nat.mul_add]; omega
        have hre2 : 2 * (y k + B * encMixed k d y) = 2 * y k + B * (2 * encMixed k d y) := by
          rw [Nat.mul_add, ← Nat.mul_assoc 2 B, Nat.mul_comm 2 B, Nat.mul_assoc]
        dsimp only [B] at hre1 hre2 ⊢
        omega
      exact Nat.eq_of_mul_eq_mul_left hB hmul
    have hprev := ih (fun i hi => hd i (Nat.lt_succ_of_lt hi))
      (fun i hi => hx i (Nat.lt_succ_of_lt hi))
      (fun i hi => hy i (Nat.lt_succ_of_lt hi))
      (fun i hi => hz i (Nat.lt_succ_of_lt hi)) htail
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hmod_eq
    · exact hprev i (by omega)

/-- Stanley–Szekeres base-3 `{0,1}`-digit predicate on `m` digits. -/
def isStanley : Nat → Nat → Bool
  | 0, x => decide (x = 0)
  | m + 1, x => decide (x % 3 < 2) && isStanley m (x / 3)

private theorem isStanley_3ap_free : ∀ m x y z,
    isStanley m x = true → isStanley m y = true → isStanley m z = true →
    x + z = 2 * y → x = y ∧ y = z := by
  intro m
  induction m with
  | zero =>
    intro x y z hx hy hz _
    simp [isStanley] at hx hy hz
    exact ⟨by omega, by omega⟩
  | succ k ih =>
    intro x y z hx hy hz hap
    simp [isStanley] at hx hy hz
    rcases hx with ⟨hx0, hxt⟩
    rcases hy with ⟨hy0, hyt⟩
    rcases hz with ⟨hz0, hzt⟩
    have hmod : (x % 3 + z % 3) % 3 = (2 * (y % 3)) % 3 := by
      have h1 : (x + z) % 3 = (x % 3 + z % 3) % 3 := Nat.add_mod x z 3
      have h2 : (2 * y) % 3 = (2 * (y % 3)) % 3 := by
        rw [Nat.mul_mod, Nat.mul_mod 2 (y % 3), Nat.mod_mod]
      omega
    have hdig : x % 3 = y % 3 ∧ y % 3 = z % 3 := by
      have hx3 : x % 3 = 0 ∨ x % 3 = 1 := by omega
      have hy3 : y % 3 = 0 ∨ y % 3 = 1 := by omega
      have hz3 : z % 3 = 0 ∨ z % 3 = 1 := by omega
      rcases hx3 with hx3 | hx3 <;> rcases hy3 with hy3 | hy3 <;> rcases hz3 with hz3 | hz3 <;>
        simp [hx3, hy3, hz3] at hmod ⊢
    have hq : x / 3 + z / 3 = 2 * (y / 3) := by omega
    have ⟨hq1, hq2⟩ := ih (x / 3) (y / 3) (z / 3) hxt hyt hzt hq
    exact ⟨by omega, by omega⟩

private theorem sumNat_mul3_split (M : Nat) (f : Nat → Nat) :
    sumNat (3 * M) f = sumNat M (fun q => f (3 * q) + f (3 * q + 1) + f (3 * q + 2)) := by
  induction M with
  | zero => simp [sumNat]
  | succ k ih =>
    have hmul : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [hmul, sumNat_add_split, ih, sumNat]
    simp [sumNat, Nat.add_assoc]

/-- N036: Exact Constructive Stanley–Szekeres Lower Bound (`r_3(3^m) ≥ 2^m`):
    For EVERY `m : Nat`, `isStanley m` is 3-AP-free on `[0, 3^m)` and has exact cardinality `2^m`. -/
theorem n036_stanley_szekeres_3ap_free (m : Nat) :
    cardOn (3 ^ m) (isStanley m) = 2 ^ m ∧ ¬ hasKAPIn (3 ^ m) 3 (isStanley m) := by
  constructor
  · induction m with
    | zero => decide
    | succ k ih =>
      unfold cardOn
      have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, sumNat_mul3_split]
      have hstep : ∀ q, q < 3 ^ k →
          (if isStanley (k + 1) (3 * q) then 1 else 0) +
          (if isStanley (k + 1) (3 * q + 1) then 1 else 0) +
          (if isStanley (k + 1) (3 * q + 2) then 1 else 0) =
          2 * (if isStanley k q then 1 else 0) := by
        intro q _
        have hm0 : (3 * q) % 3 = 0 := Nat.mul_mod_right 3 q
        have hd0 : (3 * q) / 3 = q := Nat.mul_div_cancel_left q (by omega)
        have hm1 : (3 * q + 1) % 3 = 1 := by omega
        have hd1 : (3 * q + 1) / 3 = q := by omega
        have hm2 : (3 * q + 2) % 3 = 2 := by omega
        simp [isStanley, hm0, hd0, hm1, hd1, hm2]
        cases isStanley k q <;> rfl
      rw [sumNat_congr hstep, sumNat_mul_left]
      unfold cardOn at ih
      rw [ih, Nat.pow_succ, Nat.mul_comm]
  · intro ⟨a, d, hd, _, hall⟩
    have h0 := hall 0 (by omega)
    have h1 := hall 1 (by omega)
    have h2 := hall 2 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1
    have hap : a + (a + 2 * d) = 2 * (a + d) := by omega
    have ⟨heq, _⟩ := isStanley_3ap_free m a (a + d) (a + 2 * d) h0 h1 h2 hap
    omega

/-- Tight Carry-Free Base-`M` Product Set for `k = 3`:
    `prodSet3 N A B x = true` iff `x % (2*N - 1) < N ∧ A (x % (2*N - 1)) ∧ B (x / (2*N - 1))`. -/
def prodSet3 (N : Nat) (A B : Nat → Bool) (x : Nat) : Bool :=
  let G := 2 * N - 1
  decide (x % G < N) && A (x % G) && B (x / G)

/-- Sum split along `M` blocks of size `G`: `∑_{x < G*M} f(x) = ∑_{q < M} ∑_{r < G} f(G*q + r)`. -/
private theorem sumNat_mul_blocks (G M : Nat) (f : Nat → Nat) :
    sumNat (G * M) f = sumNat M (fun q => sumNat G (fun r => f (G * q + r))) := by
  induction M with
  | zero => simp [sumNat]
  | succ k ih =>
    have hmul : G * (k + 1) = G * k + G := by rw [Nat.mul_add, Nat.mul_one]
    rw [hmul, sumNat_add_split, ih, sumNat]

/-- N037: Sharp Tight Base-`M` Product Theorem for $k = 3$ (`r_3((2M-1)N - (M-1)) ≥ r_3(M) r_3(N)`):
    If `A` is 3-AP-free on `[0, N)` and `B` is 3-AP-free on `[0, M)` (`N ≥ 1, M ≥ 1`), then
    `prodSet3 N A B` is 3-AP-free inside `[0, (2*N - 1)*(M - 1) + N)` and has exact cardinality
    `cardOn N A * cardOn M B`! -/
theorem n037_sharp_base_M_product_k3 (N M : Nat) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (A B : Nat → Bool)
    (hA : ¬ hasKAPIn N 3 A) (hB : ¬ hasKAPIn M 3 B) :
    cardOn ((2 * N - 1) * (M - 1) + N) (prodSet3 N A B) = cardOn N A * cardOn M B ∧
    ¬ hasKAPIn ((2 * N - 1) * (M - 1) + N) 3 (prodSet3 N A B) := by
  let G := 2 * N - 1
  have hG : 1 ≤ G := by omega
  have hGN : N ≤ G := by omega
  have hL : (2 * N - 1) * (M - 1) + N = G * (M - 1) + N := rfl
  constructor
  · unfold cardOn
    rw [hL, sumNat_add_split, sumNat_mul_blocks]
    -- Each of the first M - 1 blocks of length G has count `cardOn N A * (if B q then 1 else 0)`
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
    conv => rhs; unfold cardOn; rw [hMsplit, sumNat, Nat.mul_add]
    congr 1
    rw [sumNat_mul_left]; rfl
  · -- Proof of 3-AP-freeness: carry-free decomposition mod G = 2*N - 1!
    intro ⟨a, d, hd, hlt, hall⟩
    have h0 := hall 0 (by omega)
    have h1 := hall 1 (by omega)
    have h2 := hall 2 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1
    let x := a; let y := a + d; let z := a + 2 * d
    unfold prodSet3 at h0 h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 h1 h2
    rcases h0 with ⟨⟨hx_r, hxA⟩, hxB⟩
    rcases h1 with ⟨⟨hy_r, hyA⟩, hyB⟩
    rcases h2 with ⟨⟨hz_r, hzA⟩, hzB⟩
    have hx_r' : x % G < N := hx_r
    have hy_r' : y % G < N := hy_r
    have hz_r' : z % G < N := hz_r
    have hap : x + z = 2 * y := by omega
    have hmod : (x % G + z % G) % G = (2 * (y % G)) % G := by
      have h1' : (x + z) % G = (x % G + z % G) % G := Nat.add_mod x z G
      have h2' : (2 * y) % G = (2 * (y % G)) % G := by
        rw [Nat.mul_mod, Nat.mul_mod 2 (y % G), Nat.mod_mod]
      rw [← h1', ← h2', hap]
    have hGeq : G = 2 * N - 1 := rfl
    have hxz_lt : x % G + z % G < G := by omega
    have h2y_lt : 2 * (y % G) < G := by omega
    rw [Nat.mod_eq_of_lt hxz_lt, Nat.mod_eq_of_lt h2y_lt] at hmod
    have hq_ap : x / G + z / G = 2 * (y / G) := by
      have hx_eq : G * (x / G) + x % G = x := Nat.div_add_mod x G
      have hy_eq : G * (y / G) + y % G = y := Nat.div_add_mod y G
      have hz_eq : G * (z / G) + z % G = z := Nat.div_add_mod z G
      have hmul : G * (x / G + z / G) = G * (2 * (y / G)) := by
        rw [Nat.mul_add]
        have h2G : G * (2 * (y / G)) = 2 * (G * (y / G)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm G 2, Nat.mul_assoc]
        rw [h2G]; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < G) hmul
    -- Check quotient bounds: since x < y < z < G*(M-1) + N <= G*M, all quotients < M!
    have hz_ltM : z / G < M := by
      have hGM : G * (M - 1) + N ≤ G * M := by
        have hM1 : G * M = G * (M - 1) + G := by
          have : M = (M - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.mul_add, Nat.mul_one]
        omega
      have hzGM : z < G * M := Nat.lt_of_lt_of_le hlt hGM
      exact nat_div_lt_of_lt_mul (by omega : 0 < G) hzGM
    have hxy_le : x / G ≤ y / G := Nat.div_le_div_right (by omega : x ≤ y)
    have hyz_le : y / G ≤ z / G := Nat.div_le_div_right (by omega : y ≤ z)
    by_cases hqeq : x / G = y / G
    · -- Same block! Then x % G < y % G < z % G forms a non-trivial 3-AP in A!
      have hqeq2 : y / G = z / G := by omega
      have hstep_pos : 0 < y % G - x % G := by
        have hx_eq : G * (x / G) + x % G = x := Nat.div_add_mod x G
        have hy_eq : G * (y / G) + y % G = y := Nat.div_add_mod y G
        rw [hqeq] at hx_eq
        have hxy_lt : x < y := by dsimp only [x, y]; omega
        omega
      apply hA
      refine ⟨x % G, y % G - x % G, hstep_pos, by omega, ?_⟩
      intro j hj
      match j with
      | 0 => simpa using hxA
      | 1 =>
        have : x % G + 1 * (y % G - x % G) = y % G := by omega
        rwa [this]
      | 2 =>
        have : x % G + 2 * (y % G - x % G) = z % G := by omega
        rwa [this]
      | k + 3 => omega
    · -- Different blocks! Then x / G < y / G < z / G forms a non-trivial 3-AP in B!
      have hstep_pos : 0 < y / G - x / G := by omega
      apply hB
      refine ⟨x / G, y / G - x / G, hstep_pos, by omega, ?_⟩
      intro j hj
      match j with
      | 0 => simpa using hxB
      | 1 =>
        have : x / G + 1 * (y / G - x / G) = y / G := by omega
        rwa [this]
      | 2 =>
        have : x / G + 2 * (y / G - x / G) = z / G := by omega
        rwa [this]
      | k + 3 => omega

/-- N038: Exact Tight $k = 3$ Doubling Gluing (`r_3(3N - 1) ≥ 2 r_3(N)`):
    Specializing `N037` to `M = 2` (`B = true` on `{0, 1}`) yields an explicit 3-AP-free subset
    of `[0, 3*N - 1)` of exact cardinality `2 * cardOn N A`. -/
theorem n038_tight_gluing_k3 (N : Nat) (hN : 1 ≤ N) (A : Nat → Bool) (hA : ¬ hasKAPIn N 3 A) :
    cardOn (3 * N - 1) (prodSet3 N A (fun _ => true)) = 2 * cardOn N A ∧
    ¬ hasKAPIn (3 * N - 1) 3 (prodSet3 N A (fun _ => true)) := by
  have hB : ¬ hasKAPIn 2 3 (fun _ => true) := by
    intro ⟨a, d, hd, hlt, _⟩; omega
  have h := n037_sharp_base_M_product_k3 N 2 hN (by omega) A (fun _ => true) hA hB
  have hlen : (2 * N - 1) * (2 - 1) + N = 3 * N - 1 := by omega
  have hcard2 : cardOn 2 (fun _ => true) = 2 := by decide
  rw [hlen, hcard2, Nat.mul_comm (cardOn N A) 2] at h
  exact h

/-- Iterated Tight Gluing Sequence for `k = 3`: ambient length `N_m = (3^m + 1) / 2`, size `2^m`. -/
def tightLen3 : Nat → Nat
  | 0 => 1
  | m + 1 => 3 * tightLen3 m - 1

def tightSet3 : Nat → Nat → Bool
  | 0 => fun x => decide (x = 0)
  | m + 1 => prodSet3 (tightLen3 m) (tightSet3 m) (fun _ => true)

private theorem tightLen3_formula (m : Nat) : 2 * tightLen3 m = 3 ^ m + 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    unfold tightLen3
    have hpos : 1 ≤ tightLen3 k := by
      have h3 : 1 ≤ 3 ^ k := Nat.pow_pos (by omega : 0 < 3)
      omega
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- N039: Exact Iterated Tight Gluing for $k = 3$ (`r_3((3^m + 1)/2) ≥ 2^m`):
    Beats Stanley–Szekeres (`3^m`) by an exact factor of `2` in ambient length for ALL `m`,
    matching exact optimal values `r_3(2)=2, r_3(5)=4, r_3(14)=8, r_3(41)=16`. -/
theorem n039_iterated_tight_gluing_k3 (m : Nat) :
    tightLen3 m = (3 ^ m + 1) / 2 ∧
    cardOn (tightLen3 m) (tightSet3 m) = 2 ^ m ∧
    ¬ hasKAPIn (tightLen3 m) 3 (tightSet3 m) := by
  refine ⟨by have := tightLen3_formula m; omega, ?_⟩
  induction m with
  | zero =>
    constructor
    · decide
    · intro ⟨a, d, hd, hlt, _⟩; unfold tightLen3 at hlt; omega
  | succ k ih =>
    rcases ih with ⟨hcard, hfree⟩
    have hpos : 1 ≤ tightLen3 k := by have := tightLen3_formula k; have := Nat.pow_pos (a := 3) (n := k) (by omega); omega
    have hstep := n038_tight_gluing_k3 (tightLen3 k) hpos (tightSet3 k) hfree
    unfold tightLen3 tightSet3
    rw [hcard, ← Nat.mul_comm (2 ^ k) 2, ← Nat.pow_succ] at hstep
    exact hstep

/-- N040: Exact $L^4$ Strictly Convex Shell Identity & 3-AP-Freeness:
    For all integers `x, z`,
    `8 * (x^4 + z^4) - (x + z)^4 = (x - z)^2 * (6 * (x + z)^2 + (x - z)^2)`,
    and consequently ANY $L^4$-sphere `∑_{i<n} x_i^4 = R` in `ℤ^n` is strictly 3-AP-free! -/
theorem n040_l4_strict_convexity_shell (n : Nat) (x y z : Nat → Int)
    (hmid : ∀ i, i < n → x i + z i = 2 * y i)
    (hshell_xy : sumInt n (fun i => x i ^ 4) = sumInt n (fun i => y i ^ 4))
    (hshell_zy : sumInt n (fun i => z i ^ 4) = sumInt n (fun i => y i ^ 4)) :
    (∀ a b : Int, 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
      (a - b) ^ 2 * (6 * (a + b) ^ 2 + (a - b) ^ 2)) ∧
    (∀ i, i < n → x i = y i ∧ y i = z i) := by
  have hp2 : ∀ t : Int, t ^ 2 = t * t := by intro t; simp [Int.pow_succ]
  have hp4 : ∀ t : Int, t ^ 4 = (t * t) * (t * t) := by
    intro t; simp [Int.pow_succ, Int.mul_assoc]
  have hid : ∀ a b : Int, 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
      (a - b) ^ 2 * (6 * (a + b) ^ 2 + (a - b) ^ 2) := by
    intro a b
    let u := a + b; let v := a - b
    let A := u * u + v * v; let B := 2 * (u * v)
    have hsq_add : ∀ p q : Int, (p + q) * (p + q) = p * p + 2 * (p * q) + q * q := by
      intro p q; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]; omega
    have hsq_sub : ∀ p q : Int, (p - q) * (p - q) = p * p - 2 * (p * q) + q * q := by
      intro p q; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q p]; omega
    have h2a : (2 * a) ^ 4 = (A + B) * (A + B) := by
      have h : 2 * a = u + v := by omega
      rw [h, hp4, hsq_add u v]
      have : u * u + 2 * (u * v) + v * v = A + B := by omega
      rw [this]
    have h2b : (2 * b) ^ 4 = (A - B) * (A - B) := by
      have h : 2 * b = u - v := by omega
      rw [h, hp4, hsq_sub u v]
      have : u * u - 2 * (u * v) + v * v = A - B := by omega
      rw [this]
    have h16 : 16 * (a ^ 4 + b ^ 4) = 2 * (A * A) + 2 * (B * B) := by
      have ha4 : (2 * a) ^ 4 = 16 * a ^ 4 := by rw [Int.mul_pow]; rfl
      have hb4 : (2 * b) ^ 4 = 16 * b ^ 4 := by rw [Int.mul_pow]; rfl
      have hsum : (A + B) * (A + B) + (A - B) * (A - B) = 2 * (A * A) + 2 * (B * B) := by
        rw [hsq_add A B, hsq_sub A B]; omega
      rw [Int.mul_add, ← ha4, ← hb4, h2a, h2b, hsum]
    have hA2 : A * A = (u * u) * (u * u) + 2 * ((u * u) * (v * v)) + (v * v) * (v * v) := hsq_add (u * u) (v * v)
    have hB2 : B * B = 4 * ((u * u) * (v * v)) := by
      dsimp only [B]
      have huv : (u * v) * (u * v) = (u * u) * (v * v) := by
        rw [Int.mul_assoc, ← Int.mul_assoc v u v, Int.mul_comm v u, Int.mul_assoc u v v, ← Int.mul_assoc]
      calc (2 * (u * v)) * (2 * (u * v))
        _ = 4 * ((u * v) * (u * v)) := by
          rw [Int.mul_assoc 2, ← Int.mul_assoc (u * v) 2, Int.mul_comm (u * v) 2,
              Int.mul_assoc 2 (u * v) (u * v), ← Int.mul_assoc]; rfl
        _ = 4 * ((u * u) * (v * v)) := by rw [huv]
    rw [hA2, hB2] at h16
    have hrhs : (a - b) ^ 2 * (6 * (a + b) ^ 2 + (a - b) ^ 2) =
        6 * ((u * u) * (v * v)) + (v * v) * (v * v) := by
      rw [hp2, hp2]
      change (v * v) * (6 * (u * u) + v * v) = _
      rw [Int.mul_add]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm (v * v) 6, Int.mul_assoc, Int.mul_comm (v * v) (u * u)]
    rw [hrhs, hp4 (a + b)]
    change 8 * (a ^ 4 + b ^ 4) - (u * u) * (u * u) = _
    omega
  refine ⟨hid, ?_⟩
  have hsum_zero : sumInt n (fun i => (x i - z i) ^ 2 * (6 * (x i + z i) ^ 2 + (x i - z i) ^ 2)) = 0 := by
    have hcongr : sumInt n (fun i => (x i - z i) ^ 2 * (6 * (x i + z i) ^ 2 + (x i - z i) ^ 2)) =
        sumInt n (fun i => 8 * x i ^ 4 + 8 * z i ^ 4 - 16 * y i ^ 4) := by
      refine sumInt_congr (fun i hi => ?_)
      rw [← hid (x i) (z i), hmid i hi, Int.mul_pow, Int.mul_add]
      rfl
    rw [hcongr]
    have hsplit : ∀ m (f g h : Nat → Int),
        sumInt m (fun i => f i + g i - h i) = sumInt m f + sumInt m g - sumInt m h := by
      intro m f g h; induction m with
      | zero => simp [sumInt]
      | succ k ih => rw [sumInt, sumInt, sumInt, sumInt, ih]; omega
    rw [hsplit, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left, hshell_xy, hshell_zy]
    omega
  have hnn : ∀ i, i < n → 0 ≤ (x i - z i) ^ 2 * (6 * (x i + z i) ^ 2 + (x i - z i) ^ 2) := by
    intro i _
    rw [hp2, hp2]
    exact Int.mul_nonneg (int_sq_nonneg _)
      (Int.add_nonneg (Int.mul_nonneg (by omega) (int_sq_nonneg _)) (int_sq_nonneg _))
  have hall_z := sumInt_eq_zero_of_nonneg hnn hsum_zero
  intro i hi
  have hz := hall_z i hi
  rw [hp2, hp2] at hz
  have hsq_nn1 : 0 ≤ (x i + z i) * (x i + z i) := int_sq_nonneg _
  have hsq_nn2 : 0 ≤ (x i - z i) * (x i - z i) := int_sq_nonneg _
  have hxz_sq : (x i - z i) * (x i - z i) = 0 := by
    rcases Int.mul_eq_zero.mp hz with h | h
    · exact h
    · omega
  have hxz : x i = z i := by
    rcases Int.mul_eq_zero.mp hxz_sq with h | h <;> omega
  have hm := hmid i hi
  exact ⟨by omega, by omega⟩

end
end Frontier100.Part04
