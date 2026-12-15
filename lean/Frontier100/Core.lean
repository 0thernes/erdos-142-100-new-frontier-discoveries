module

/-!
# Frontier100.Core — Zero-Mathlib, Zero-Classical.choice Foundation for Erdős #142 Strategic Analysis

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Provides choice-free finite sums (`sumNat`, `sumInt`), Cauchy–Schwarz inequalities,
modular inverses via extended GCD, cyclic/integer progression predicates, and exact
integer Gowers `U^2` / `U^3` norms on `Z/NZ` and `F_2^{2n}`.
-/

namespace Frontier100

@[expose] public section

-- ============================================================================
-- 1. Core Arithmetic Progression Predicates & Finite Cardinality
-- ============================================================================

def IsKAPFree (k : Nat) (A : Nat → Prop) : Prop :=
  ∀ a d : Nat, 0 < d → ¬(∀ j : Nat, j < k → A (a + j * d))

def Is3APFree (A : Nat → Prop) : Prop :=
  ∀ x y z : Nat, A x → A y → A z → x + z = 2 * y → x = z

def IsCyclicKAPFree (N k : Nat) (A : Nat → Prop) : Prop :=
  ∀ a d : Nat, 0 < d → d < N → ¬(∀ j : Nat, j < k → A ((a + j * d) % N))

def IsCyclic3APFree (N : Nat) (A : Nat → Prop) : Prop :=
  ∀ x y z : Nat, x < N → y < N → z < N → A x → A y → A z →
    (x + z) % N = (2 * y) % N → x = z

-- ============================================================================
-- 2. Choice-Free Finite Summations (`sumNat`, `sumInt`)
-- ============================================================================

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

def cardOn (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun i => if A i then 1 else 0)

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih]; omega

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.succ_mul]

theorem sumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_mul_right (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.add_mul]

theorem sumNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumNat]
    induction n with
    | zero => rfl
    | succ k ih => simp only [sumNat, ← ih]
  | succ m ih =>
    simp only [sumNat, ih, sumNat_add]

theorem sumNat_le_of_mem {n i : Nat} (hi : i < n) (f : Nat → Nat) :
    f i ≤ sumNat n f := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases h : i = m
    · subst h; omega
    · have := ih (by omega); omega

theorem sumNat_single {n k : Nat} (hk : k < n) (v : Nat) :
    sumNat n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases h : m = k
    · subst h
      have hz : sumNat m (fun i => if i = m then v else 0) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun i hi => by simp [Nat.ne_of_lt hi])]
        rw [sumNat_const]; omega
      simp [hz]
    · have := ih (by omega)
      simp [h, this]

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumInt, ih]; omega

theorem sumInt_const (n : Nat) (c : Int) : sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt, ih, Int.natCast_add, Int.natCast_one]
    rw [Int.add_mul, Int.one_mul]

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih => simp only [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih => simp only [sumInt, ih, Int.add_mul]

theorem sumInt_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega

theorem sumInt_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega

theorem sumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumInt]
    induction n with
    | zero => rfl
    | succ k ih => simp only [sumInt, ← ih]; omega
  | succ m ih =>
    simp only [sumInt, ih, sumInt_add]

theorem sumInt_single {n k : Nat} (hk : k < n) (v : Int) :
    sumInt n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumInt]
    by_cases h : m = k
    · subst h
      have hz : sumInt m (fun i => if i = m then v else 0) = 0 := by
        rw [sumInt_congr (g := fun _ => 0) (fun i hi => by simp [Nat.ne_of_lt hi])]
        rw [sumInt_const]; simp
      simp [hz]
    · have := ih (by omega)
      simp [h, this]

-- ============================================================================
-- 3. Choice-Free Order / Division Helpers & Exact Cauchy–Schwarz
-- ============================================================================

theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : c * a < c * b) : a < b := by
  cases Nat.decLt a b with
  | isTrue hlt => exact hlt
  | isFalse hge =>
    have hba : b ≤ a := Nat.le_of_not_lt hge
    have hle : c * b ≤ c * a := Nat.mul_le_mul_left c hba
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hle))

theorem nat_div_lt_of_lt_mul {a b c : Nat} (_hc : 0 < c) (h : a < c * b) : a / c < b := by
  have h1 : c * (a / c) ≤ a := by
    have hdm := Nat.div_add_mod a c
    omega
  exact nat_lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 h)

theorem int_mul_le_mul_of_nat (m : Nat) {a b : Int} (h : a ≤ b) :
    (m : Int) * a ≤ (m : Int) * b := by
  induction m with
  | zero =>
    change (0 : Int) * a ≤ (0 : Int) * b
    rw [Int.zero_mul, Int.zero_mul]
    exact Int.le_refl 0
  | succ k ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
    omega

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := rfl
    rw [this]
    exact Int.natCast_nonneg _

theorem int_two_mul_le_sum_sq (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  omega

theorem cauchy_schwarz_int (n : Nat) (a b : Nat → Int) :
    (sumInt n (fun i => a i * b i)) * (sumInt n (fun i => a i * b i)) ≤
    (sumInt n (fun i => a i * a i)) * (sumInt n (fun i => b i * b i)) := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumInt]
    let S := sumInt m (fun i => a i * b i)
    let A := sumInt m (fun i => a i * a i)
    let B := sumInt m (fun i => b i * b i)
    let x := a m
    let y := b m
    have hdiff : 0 ≤ sumInt m (fun i => (a i * y - b i * x) * (a i * y - b i * x)) :=
      sumInt_nonneg (fun i _ => int_sq_nonneg _)
    have hexp : sumInt m (fun i => (a i * y - b i * x) * (a i * y - b i * x)) =
        A * (y * y) + B * (x * x) - 2 * (S * (x * y)) := by
      have hterm : ∀ i, (a i * y - b i * x) * (a i * y - b i * x) =
          a i * a i * (y * y) + b i * b i * (x * x) + (-(2 * (x * y))) * (a i * b i) := by
        intro i
        let p := a i * y
        let q := b i * x
        have h1 : (p - q) * (p - q) = p * p + q * q + (-(2 * (p * q))) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q p]
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
              Int.neg_add, Int.neg_neg, Int.two_mul, Int.neg_add]
          rw [Int.add_assoc (p * p), ← Int.add_assoc (-(p * q)),
              Int.add_comm (-(p * q) + -(p * q)) (q * q), ← Int.add_assoc (p * p)]
        have h2 : p * p = a i * a i * (y * y) := by
          dsimp only [p]
          rw [Int.mul_assoc, ← Int.mul_assoc y, Int.mul_comm y (a i), Int.mul_assoc (a i), ← Int.mul_assoc]
        have h3 : q * q = b i * b i * (x * x) := by
          dsimp only [q]
          rw [Int.mul_assoc, ← Int.mul_assoc x, Int.mul_comm x (b i), Int.mul_assoc (b i), ← Int.mul_assoc]
        have h4 : p * q = (x * y) * (a i * b i) := by
          dsimp only [p, q]
          rw [Int.mul_assoc, ← Int.mul_assoc y (b i) x, Int.mul_comm y (b i),
              Int.mul_assoc (b i) y x, Int.mul_comm y x, ← Int.mul_assoc (a i) (b i) (x * y),
              Int.mul_comm (a i * b i) (x * y)]
        have h5 : (-(2 * (x * y))) * (a i * b i) = -(2 * ((x * y) * (a i * b i))) := by
          rw [Int.neg_mul, Int.mul_assoc]
        change (p - q) * (p - q) = _
        rw [h1, h2, h3, h4, h5]
      rw [sumInt_congr (fun i _ => hterm i)]
      rw [sumInt_add, sumInt_add, sumInt_mul_right, sumInt_mul_right, sumInt_mul_left]
      have hneg : (-(2 * (x * y))) * S = -(2 * (S * (x * y))) := by
        rw [Int.neg_mul, Int.mul_assoc, Int.mul_comm (x * y) S]
      change A * (y * y) + B * (x * x) + (-(2 * (x * y))) * S = _
      rw [hneg, Int.sub_eq_add_neg]
    rw [hexp] at hdiff
    have hcross : 2 * (S * (x * y)) ≤ A * (y * y) + B * (x * x) := Int.sub_nonneg.mp hdiff
    have hlhs : (S + x * y) * (S + x * y) = S * S + 2 * (S * (x * y)) + (x * y) * (x * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (x * y) S, Int.two_mul]
      rw [← Int.add_assoc, ← Int.add_assoc, Int.add_assoc (S * S)]
    have hrhs : (A + x * x) * (B + y * y) = A * B + (A * (y * y) + B * (x * x)) + (x * y) * (x * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hxy : (x * x) * (y * y) = (x * y) * (x * y) := by
        rw [Int.mul_assoc, ← Int.mul_assoc x y y, Int.mul_comm x y, Int.mul_assoc y x y, ← Int.mul_assoc, Int.mul_comm y x]
      rw [Int.mul_comm (x * x) B, hxy, ← Int.add_assoc, Int.add_assoc (A * B)]
    change (S + x * y) * (S + x * y) ≤ (A + x * x) * (B + y * y)
    rw [hlhs, hrhs]
    exact Int.add_le_add_right (Int.add_le_add ih hcross) ((x * y) * (x * y))

theorem sumInt_sq_le (n : Nat) (f : Nat → Int) :
    (sumInt n f) * (sumInt n f) ≤ (n : Int) * sumInt n (fun i => f i * f i) := by
  have h := cauchy_schwarz_int n (fun _ => 1) f
  have h1 : sumInt n (fun i => (1 : Int) * f i) = sumInt n f :=
    sumInt_congr (fun i _ => Int.one_mul _)
  have h2 : sumInt n (fun _ => (1 : Int) * 1) = (n : Int) := by
    rw [sumInt_const]; simp
  rw [h1, h2] at h
  exact h

theorem sumNat_sq_le (n : Nat) (f : Nat → Nat) :
    (sumNat n f) * (sumNat n f) ≤ n * sumNat n (fun i => f i * f i) := by
  have hcast : ∀ k (g : Nat → Nat), (sumNat k g : Int) = sumInt k (fun i => (g i : Int)) := by
    intro k g
    induction k with
    | zero => rfl
    | succ m ih => simp [sumNat, sumInt, ih]
  have hcs := sumInt_sq_le n (fun i => (f i : Int))
  rw [← hcast] at hcs
  have hsq : sumInt n (fun i => (f i : Int) * (f i : Int)) = (sumNat n (fun i => f i * f i) : Int) := by
    rw [hcast]
    exact sumInt_congr (fun i _ => by simp)
  rw [hsq] at hcs
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using hcs)

theorem sumInt_pow4_le (n : Nat) (f : Nat → Int) :
    (sumInt n f) ^ 4 ≤ (n : Int) ^ 3 * sumInt n (fun i => (f i) ^ 4) := by
  have h1 := sumInt_sq_le n f
  have h2 := sumInt_sq_le n (fun i => f i * f i)
  have hnn_n : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  have hnn_s2 : 0 ≤ sumInt n (fun i => f i * f i) := sumInt_nonneg (fun i _ => int_sq_nonneg _)
  have hnn_lhs : 0 ≤ (sumInt n f) * (sumInt n f) := int_sq_nonneg _
  have hsq1 : ((sumInt n f) * (sumInt n f)) * ((sumInt n f) * (sumInt n f)) ≤
      ((n : Int) * sumInt n (fun i => f i * f i)) * ((n : Int) * sumInt n (fun i => f i * f i)) :=
    Int.mul_le_mul h1 h1 hnn_lhs (Int.mul_nonneg hnn_n hnn_s2)
  have hre : ((n : Int) * sumInt n (fun i => f i * f i)) * ((n : Int) * sumInt n (fun i => f i * f i)) =
      ((n : Int) * (n : Int)) * ((sumInt n (fun i => f i * f i)) * (sumInt n (fun i => f i * f i))) := by
    rw [Int.mul_assoc, ← Int.mul_assoc (sumInt n _) (n : Int), Int.mul_comm (sumInt n _) (n : Int),
        Int.mul_assoc (n : Int), ← Int.mul_assoc]
  rw [hre] at hsq1
  have hmul2 : ((n : Int) * (n : Int)) * ((sumInt n (fun i => f i * f i)) * (sumInt n (fun i => f i * f i))) ≤
      ((n : Int) * (n : Int)) * ((n : Int) * sumInt n (fun i => (f i * f i) * (f i * f i))) :=
    Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hnn_n hnn_n)
  have htrans := Int.le_trans hsq1 hmul2
  have hp4_lhs : (sumInt n f) ^ 4 = ((sumInt n f) * (sumInt n f)) * ((sumInt n f) * (sumInt n f)) := by
    simp [Int.pow_succ, Int.mul_assoc]
  have hp4_n : (n : Int) ^ 3 * sumInt n (fun i => (f i) ^ 4) =
      ((n : Int) * (n : Int)) * ((n : Int) * sumInt n (fun i => (f i * f i) * (f i * f i))) := by
    have hfn : sumInt n (fun i => (f i) ^ 4) = sumInt n (fun i => (f i * f i) * (f i * f i)) :=
      sumInt_congr (fun i _ => by simp [Int.pow_succ, Int.mul_assoc])
    rw [hfn]; simp [Int.pow_succ, Int.mul_assoc]
  rw [hp4_lhs, hp4_n]
  exact htrans

-- ============================================================================
-- 4. Modular Bijection Reindexing & Extended GCD Inverse (Choice-Free)
-- ============================================================================

theorem sumInt_bij {N : Nat} (π πinv : Nat → Nat) (f : Nat → Int)
    (hπ : ∀ i, i < N → π i < N)
    (hinv : ∀ j, j < N → πinv j < N)
    (hl : ∀ i, i < N → πinv (π i) = i)
    (hr : ∀ j, j < N → π (πinv j) = j) :
    sumInt N (fun i => f (π i)) = sumInt N f := by
  have h1 : sumInt N (fun i => f (π i)) =
      sumInt N (fun i => sumInt N (fun j => if j = π i then f j else 0)) := by
    refine sumInt_congr (fun i hi => ?_)
    have hs := (sumInt_single (hπ i hi) (f (π i))).symm
    rw [hs]
    refine sumInt_congr (fun j _ => ?_)
    by_cases hji : j = π i
    · simp only [hji, ite_true]
    · simp only [hji, ite_false]
  rw [h1, sumInt_swap]
  refine sumInt_congr (fun j hj => ?_)
  have h2 : sumInt N (fun i => if j = π i then f j else 0) =
      sumInt N (fun i => if i = πinv j then f j else 0) := by
    refine sumInt_congr (fun i hi => ?_)
    split <;> split
    · rfl
    · next hji hne => exact absurd (by rw [hji, hl i hi]) hne
    · next hne him => exact absurd (by rw [him, hr j hj]) hne
    · rfl
  rw [h2, sumInt_single (hinv j hj)]

theorem sumNat_bij {N : Nat} (π πinv : Nat → Nat) (f : Nat → Nat)
    (hπ : ∀ i, i < N → π i < N)
    (hinv : ∀ j, j < N → πinv j < N)
    (hl : ∀ i, i < N → πinv (π i) = i)
    (hr : ∀ j, j < N → π (πinv j) = j) :
    sumNat N (fun i => f (π i)) = sumNat N f := by
  have h1 : sumNat N (fun i => f (π i)) =
      sumNat N (fun i => sumNat N (fun j => if j = π i then f j else 0)) := by
    refine sumNat_congr (fun i hi => ?_)
    have hs := (sumNat_single (hπ i hi) (f (π i))).symm
    rw [hs]
    refine sumNat_congr (fun j _ => ?_)
    by_cases hji : j = π i
    · simp only [hji, ite_true]
    · simp only [hji, ite_false]
  rw [h1, sumNat_swap]
  refine sumNat_congr (fun j hj => ?_)
  have h2 : sumNat N (fun i => if j = π i then f j else 0) =
      sumNat N (fun i => if i = πinv j then f j else 0) := by
    refine sumNat_congr (fun i hi => ?_)
    split <;> split
    · rfl
    · next hji hne => exact absurd (by rw [hji, hl i hi]) hne
    · next hne him => exact absurd (by rw [him, hr j hj]) hne
    · rfl
  rw [h2, sumNat_single (hinv j hj)]

/-- Extended Euclidean algorithm returning `(g, u, v)` with `a * u + b * v = g`. -/
def extGcd (a b : Nat) : Nat × Int × Int :=
  if h : b = 0 then (a, 1, 0)
  else
    have : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    let (g, u, v) := extGcd b (a % b)
    (g, v, u - ((a / b : Nat) : Int) * v)
termination_by b

theorem extGcd_spec (a b : Nat) :
    let r := extGcd a b
    r.1 = Nat.gcd a b ∧ (a : Int) * r.2.1 + (b : Int) * r.2.2 = (r.1 : Int) := by
  unfold extGcd
  split
  · next hb => subst hb; simp
  · next hb =>
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have ih := extGcd_spec b (a % b)
    dsimp only at ih ⊢
    constructor
    · rw [ih.1, Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
    · have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
        have := Nat.div_add_mod a b
        have h' : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := congrArg Int.ofNat this
        simp only [Int.natCast_add, Int.natCast_mul] at h'
        omega
      have hlin := ih.2
      rw [Int.mul_sub]
      have hmul : (a : Int) * (extGcd b (a % b)).snd.snd =
          (b : Int) * (((a / b : Nat) : Int) * (extGcd b (a % b)).snd.snd) +
          ((a % b : Nat) : Int) * (extGcd b (a % b)).snd.snd := by
        rw [hdiv, Int.add_mul, Int.mul_assoc]
      change (a : Int) * (extGcd b (a % b)).snd.snd +
          ((b : Int) * (extGcd b (a % b)).snd.fst - (b : Int) * (((a / b : Nat) : Int) * (extGcd b (a % b)).snd.snd)) =
          ((extGcd b (a % b)).fst : Int)
      rw [hmul]
      omega
termination_by b

def modInv (a N : Nat) : Nat :=
  let u := (extGcd a N).2.1
  Int.toNat (((u % (N : Int)) + (N : Int)) % (N : Int))

theorem modInv_mul_mod {a N : Nat} (hN : 1 < N) (hcop : Nat.gcd a N = 1) :
    (a * modInv a N) % N = 1 := by
  have hspec := extGcd_spec a N
  dsimp only at hspec
  rw [hcop] at hspec
  let u := (extGcd a N).2.1
  let v := (extGcd a N).2.2
  have hbez : (a : Int) * u + (N : Int) * v = 1 := by
    have h1 := hspec.2
    rw [hspec.1] at h1
    exact h1
  have hrem_nn : 0 ≤ ((u % (N : Int)) + (N : Int)) % (N : Int) :=
    Int.emod_nonneg _ (by omega)
  have hcast : ((modInv a N : Nat) : Int) = ((u % (N : Int)) + (N : Int)) % (N : Int) := by
    unfold modInv
    exact Int.toNat_of_nonneg hrem_nn
  have hcong : (((a * modInv a N : Nat) : Int)) % (N : Int) = 1 % (N : Int) := by
    rw [Int.natCast_mul, hcast]
    have hmod_u : (((u % (N : Int)) + (N : Int)) % (N : Int)) % (N : Int) = u % (N : Int) := by
      rw [Int.emod_emod, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod, Int.emod_emod]
    rw [Int.mul_emod, hmod_u, ← Int.mul_emod]
    have h1 : (a : Int) * u = 1 + (N : Int) * (-v) := by
      rw [Int.mul_neg]; omega
    rw [h1, Int.add_mul_emod_self_left]
  have h1mod : (1 : Int) % (N : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1mod] at hcong
  have hnat : ((a * modInv a N % N : Nat) : Int) = 1 := by
    rw [Int.natCast_emod]; exact hcong
  exact Int.ofNat.inj hnat

theorem mul_modInv_cancel {a N x : Nat} (hN : 1 < N) (hcop : Nat.gcd a N = 1) (hx : x < N) :
    (modInv a N * ((a * x) % N)) % N = x := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm (modInv a N) a]
  rw [Nat.mul_mod, modInv_mul_mod hN hcop, Nat.one_mul, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hx

theorem mul_modInv_cancel_right {a N x : Nat} (hN : 1 < N) (hcop : Nat.gcd a N = 1) (hx : x < N) :
    (a * ((modInv a N * x) % N)) % N = x := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
  rw [Nat.mul_mod, modInv_mul_mod hN hcop, Nat.one_mul, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hx

-- ============================================================================
-- 5. Exact Integer Gowers U^2 and U^3 Norms on Z/NZ and F_2^{2n}
-- ============================================================================

def gowersU2Z (N : Nat) (f : Nat → Int) : Int :=
  sumInt N (fun h =>
    let s := sumInt N (fun x => f x * f ((x + h) % N))
    s * s)

def gowersU3Z (N : Nat) (f : Nat → Int) : Int :=
  sumInt N (fun h1 =>
    gowersU2Z N (fun x => f x * f ((x + h1) % N)))

def gowersU2Xor (M : Nat) (f : Nat → Int) : Int :=
  sumInt M (fun h =>
    let s := sumInt M (fun x => f x * f (x ^^^ h))
    s * s)

def gowersU3Xor (M : Nat) (f : Nat → Int) : Int :=
  sumInt M (fun h1 =>
    gowersU2Xor M (fun x => f x * f (x ^^^ h1)))

-- ============================================================================
-- 6. Extended Choice-Free Toolkit (subMod, U^4, Pow-8, Split Sums, Nat Powers)
-- ============================================================================

theorem int_sq_eq_pow2 (x : Int) : x * x = x ^ 2 := by
  simp [Int.pow_succ]

def subMod (N a b : Nat) : Nat := (a + (N - b % N)) % N

theorem subMod_lt {N : Nat} (hN : 0 < N) (a b : Nat) : subMod N a b < N :=
  Nat.mod_lt _ hN

theorem int_subMod_emod {N : Nat} (hN : 0 < N) (a b : Nat) :
    ((subMod N a b : Nat) : Int) % (N : Int) = ((a : Int) - (b : Int)) % (N : Int) := by
  unfold subMod
  have hbm : b % N < N := Nat.mod_lt b hN
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_add, Int.natCast_sub (Nat.le_of_lt hbm), Int.natCast_emod]
  have h1 : (((a : Int) + ((N : Int) - (b : Int) % (N : Int))) % (N : Int)) =
      (((a : Int) - (b : Int) % (N : Int)) + (N : Int) * 1) % (N : Int) := by
    congr 1; omega
  rw [h1, Int.add_mul_emod_self_left, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

theorem mod_eq_of_int_emod_eq {N a b : Nat}
    (h : (a : Int) % (N : Int) = (b : Int) % (N : Int)) : a % N = b % N := by
  have h1 : ((a % N : Nat) : Int) = ((b % N : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_emod]; exact h
  exact Int.ofNat.inj h1

theorem subMod_eq_of_int_emod {N a b c : Nat} (hN : 0 < N)
    (h : ((a : Int) - (b : Int)) % (N : Int) = (c : Int) % (N : Int)) :
    subMod N a b = c % N := by
  have hlt : subMod N a b < N := subMod_lt hN a b
  rw [← Nat.mod_eq_of_lt hlt]
  apply mod_eq_of_int_emod_eq
  rw [int_subMod_emod hN a b]
  exact h

theorem subMod_add_cancel {N a b : Nat} (hN : 0 < N) (ha : a < N) :
    subMod N ((a + b) % N) b = a := by
  have h := subMod_eq_of_int_emod hN (a := (a + b) % N) (b := b) (c := a) (by
    rw [Int.natCast_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, Int.natCast_add]
    congr 1; omega)
  rwa [Nat.mod_eq_of_lt ha] at h

theorem add_subMod_cancel {N a b : Nat} (hN : 0 < N) (ha : a < N) :
    (subMod N a b + b) % N = a := by
  have h : (subMod N a b + b) % N = a % N := by
    apply mod_eq_of_int_emod_eq
    rw [Int.natCast_add, Int.add_emod, int_subMod_emod hN a b, ← Int.add_emod]
    congr 1; omega
  rwa [Nat.mod_eq_of_lt ha] at h

theorem subMod_inv_invol {N d i : Nat} (hN : 0 < N) (hi : i < N) :
    subMod N d (subMod N d i) = i := by
  have h := subMod_eq_of_int_emod hN (a := d) (b := subMod N d i) (c := i) (by
    rw [Int.sub_emod, int_subMod_emod hN d i, ← Int.sub_emod]
    congr 1; omega)
  rwa [Nat.mod_eq_of_lt hi] at h

theorem subMod_mul_shift {N u c d1 h1 : Nat} (hN : 0 < N) :
    subMod N u (c * subMod N d1 h1) = (subMod N u (c * d1) + c * h1) % N := by
  apply subMod_eq_of_int_emod hN
  rw [Int.natCast_add, Int.add_emod, int_subMod_emod hN u (c * d1), ← Int.add_emod]
  rw [Int.natCast_mul, Int.sub_emod, Int.mul_emod, int_subMod_emod hN d1 h1, ← Int.mul_emod, ← Int.sub_emod]
  rw [Int.natCast_mul, Int.natCast_mul, Int.mul_sub]
  congr 1; omega

theorem subMod_add_mul_sub {N x c k d : Nat} (hN : 0 < N) (hck : k ≤ c) :
    subMod N ((x + c * d) % N) (k * d) = (x + (c - k) * d) % N := by
  apply subMod_eq_of_int_emod hN
  rw [Int.natCast_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_sub hck, Int.sub_mul]
  congr 1; omega

def gowersU4Z (N : Nat) (f : Nat → Int) : Int :=
  sumInt N (fun h1 =>
    gowersU3Z N (fun x => f x * f ((x + h1) % N)))

def gowersU4Xor (M : Nat) (f : Nat → Int) : Int :=
  sumInt M (fun h1 =>
    gowersU3Xor M (fun x => f x * f (x ^^^ h1)))

theorem sumNat_add_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumNat]
  | succ k ih =>
    have : a + (k + 1) = (a + k) + 1 := by omega
    rw [this]; simp only [sumNat, ih]; omega

theorem sumInt_add_split (a b : Nat) (f : Nat → Int) :
    sumInt (a + b) f = sumInt a f + sumInt b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumInt]
  | succ k ih =>
    have : a + (k + 1) = (a + k) + 1 := by omega
    rw [this]; simp only [sumInt, ih, Int.add_assoc]

theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) (q : Nat) : a ^ q ≤ b ^ q := by
  induction q with
  | zero => exact Nat.le_refl 1
  | succ k ih => simp only [Nat.pow_succ]; exact Nat.mul_le_mul ih h

theorem mul_pow_eq (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.pow_succ, ih]
    rw [Nat.mul_assoc, ← Nat.mul_assoc (b ^ k) a b, Nat.mul_comm (b ^ k) a,
        Nat.mul_assoc a (b ^ k) b, ← Nat.mul_assoc]

theorem sumInt_pow8_le (n : Nat) (f : Nat → Int) :
    (sumInt n f) ^ 8 ≤ (n : Int) ^ 7 * sumInt n (fun i => (f i) ^ 8) := by
  have h1 := sumInt_pow4_le n f
  have h2 := sumInt_sq_le n (fun i => (f i) ^ 4)
  have hnn_n : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  have hnn_n3 : (0 : Int) ≤ (n : Int) ^ 3 := Int.pow_nonneg hnn_n
  have hnn_s4 : 0 ≤ sumInt n (fun i => (f i) ^ 4) := sumInt_nonneg (fun i _ => by
    have : (f i) ^ 4 = ((f i) * (f i)) * ((f i) * (f i)) := by simp [Int.pow_succ, Int.mul_assoc]
    rw [this]; exact int_sq_nonneg _)
  have hnn_lhs : 0 ≤ (sumInt n f) ^ 4 := by
    have : (sumInt n f) ^ 4 = ((sumInt n f) * (sumInt n f)) * ((sumInt n f) * (sumInt n f)) := by
      simp [Int.pow_succ, Int.mul_assoc]
    rw [this]; exact int_sq_nonneg _
  have hsq1 := Int.mul_le_mul h1 h1 hnn_lhs (Int.mul_nonneg hnn_n3 hnn_s4)
  have hre : ((n : Int) ^ 3 * sumInt n (fun i => (f i) ^ 4)) * ((n : Int) ^ 3 * sumInt n (fun i => (f i) ^ 4)) =
      ((n : Int) ^ 3 * (n : Int) ^ 3) * ((sumInt n (fun i => (f i) ^ 4)) * (sumInt n (fun i => (f i) ^ 4))) := by
    rw [Int.mul_assoc, ← Int.mul_assoc (sumInt n _) ((n : Int) ^ 3),
        Int.mul_comm (sumInt n _) ((n : Int) ^ 3), Int.mul_assoc ((n : Int) ^ 3), ← Int.mul_assoc]
  rw [hre] at hsq1
  have hmul2 := Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hnn_n3 hnn_n3)
  have htrans := Int.le_trans hsq1 hmul2
  have hlhs8 : (sumInt n f) ^ 8 = (sumInt n f) ^ 4 * (sumInt n f) ^ 4 := by
    rw [← Int.pow_add]
  have hrhs8 : (n : Int) ^ 7 * sumInt n (fun i => (f i) ^ 8) =
      ((n : Int) ^ 3 * (n : Int) ^ 3) * ((n : Int) * sumInt n (fun i => (f i) ^ 4 * (f i) ^ 4)) := by
    have hfn : sumInt n (fun i => (f i) ^ 8) = sumInt n (fun i => (f i) ^ 4 * (f i) ^ 4) :=
      sumInt_congr (fun i _ => by rw [← Int.pow_add])
    rw [hfn, ← Int.mul_assoc, ← Int.pow_add, ← Int.pow_succ]
  rw [hlhs8, hrhs8]
  exact htrans

theorem sumNat_filtered_sq_le (n : Nat) (P : Nat → Bool) (f : Nat → Nat) :
    (sumNat n (fun i => if P i then f i else 0)) * (sumNat n (fun i => if P i then f i else 0)) ≤
    sumNat n (fun i => if P i then 1 else 0) * sumNat n (fun i => if P i then f i * f i else 0) := by
  have hcast : ∀ k (g : Nat → Nat), (sumNat k g : Int) = sumInt k (fun i => (g i : Int)) := by
    intro k g; induction k with
    | zero => rfl
    | succ m ih => simp [sumNat, sumInt, ih]
  have hcs := cauchy_schwarz_int n (fun i => if P i then (1 : Int) else 0) (fun i => if P i then (f i : Int) else 0)
  have h1 : sumInt n (fun i => (if P i then (1 : Int) else 0) * (if P i then (f i : Int) else 0)) =
      (sumNat n (fun i => if P i then f i else 0) : Int) := by
    rw [hcast]; refine sumInt_congr (fun i _ => ?_); cases P i <;> simp
  have h2 : sumInt n (fun i => (if P i then (1 : Int) else 0) * (if P i then (1 : Int) else 0)) =
      (sumNat n (fun i => if P i then 1 else 0) : Int) := by
    rw [hcast]; refine sumInt_congr (fun i _ => ?_); cases P i <;> simp
  have h3 : sumInt n (fun i => (if P i then (f i : Int) else 0) * (if P i then (f i : Int) else 0)) =
      (sumNat n (fun i => if P i then f i * f i else 0) : Int) := by
    rw [hcast]; refine sumInt_congr (fun i _ => ?_); cases P i <;> simp
  rw [h1, h2, h3] at hcs
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using hcs)

end
end Frontier100
