module

public import Frontier100

@[expose] public section

/-!
# Challenge — Auditable Formal Specification for Erdős Problem #142 (100 New Frontier Discoveries N001–N100)

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA

Concise auditable specification module (Challenge) defining the exact propositions
N001_Spec through N100_Spec proved in Solution.N001 through Solution.N100
with zero Mathlib and zero Classical.choice (permitted_axioms = [propext, Quot.sound]).

Honest boundary statement: Erdős Problem #142 remains OPEN.
-/

namespace Challenge

open Frontier100
open Frontier100.Part01 Frontier100.Part02 Frontier100.Part03 Frontier100.Part04 Frontier100.Part05
open Frontier100.Part06 Frontier100.Part07 Frontier100.Part08 Frontier100.Part09 Frontier100.Part10

def N001_Spec : Prop :=
  ∀ (T : Nat), (1 ≤ T) → T ^ 6 < 6 * sumPow 5 T

def N002_Spec : Prop :=
  ∀ (r q m : Nat), (1 ≤ r) → (1 ≤ q) → (r ^ q - 1) * sumGeomBase r q m + 1 = (r ^ m) ^ q

def N003_Spec : Prop :=
  ∀ (B q m : Nat), (1 ≤ q) → (2 ^ q - 1) * sumNat m (fun j => B * (2 ^ j) ^ q) + B = B * (2 ^ m) ^ q

def N004_Spec : Prop :=
  ∀ (m N : Nat) (f : Nat → Int), (sumInt N f) ^ (2 ^ m) ≤ (N : Int) ^ (2 ^ m - 1) * sumInt N (fun i => (f i) ^ (2 ^ m))

def N005_Spec : Prop :=
  ∀ (N : Nat), (0 < N) → ∀ (A B : Nat → Bool), sumNat N (convMod N A B) = cardOn N A * cardOn N B ∧ (cardOn N A * cardOn N B) * (cardOn N A * cardOn N B) ≤ N * sumNat N (fun s => convMod N A B s * convMod N A B s)

def N006_Spec : Prop :=
  ∀ (N : Nat) (A : Nat → Bool), sumInt N (balInd N A) = 0 ∧ sumInt N (fun x => balInd N A x * balInd N A x) = (N : Int) * (cardOn N A : Int) * ((N : Int) - (cardOn N A : Int))

def N007_Spec : Prop :=
  ∀ (N : Nat), (1 < N) → (Nat.gcd 2 N = 1) → ∀ (A : Nat → Bool), (N : Int) ^ 3 * ap3CountZ N A = (N : Int) ^ 2 * (cardOn N A : Int) ^ 3 + ap3FormZ N (balInd N A) (balInd N A) (balInd N A)

def N008_Spec : Prop :=
  ∀ (N : Nat), (0 < N) → ∀ (f : Nat → Int), (sumInt N f = 0) → sumInt N (fun t => sumInt N (fun x => (f ((x + t) % N) - f x) * (f ((x + t) % N) - f x))) = 2 * (N : Int) * sumInt N (fun x => f x * f x)

def N009_Spec : Prop :=
  ∀ (N t1 t2 : Nat), (0 < N) → ∀ (f : Nat → Int), sumInt N (fun x => (f ((x + t1 + t2) % N) - f x) * (f ((x + t1 + t2) % N) - f x)) ≤ 2 * sumInt N (fun x => (f ((x + t1) % N) - f x) * (f ((x + t1) % N) - f x)) + 2 * sumInt N (fun x => (f ((x + t2) % N) - f x) * (f ((x + t2) % N) - f x))

def N010_Spec : Prop :=
  ∀ (m T : Nat) (a N : Nat → Nat), (∀ t, t < T → (m + 1) * a t * N (t + 1) ≤ m * a (t + 1) * N t) → (a T ≤ N T) → (∀ t, t ≤ T → 0 < N t) → (m + 1) ^ T * a 0 ≤ m ^ T * N 0

def N011_Spec : Prop :=
  ∀ (N : Nat) (f : Nat → Int), 0 ≤ gowersU4Z N f

def N012_Spec : Prop :=
  ∀ (N : Nat), (0 < N) → ∀ (f : Nat → Int), (gowersU3Z N f) * (gowersU3Z N f) ≤ (N : Int) ^ 3 * gowersU4Z N f

def N013_Spec : Prop :=
  ∀ (N a : Nat), (0 < N) → ∀ (f : Nat → Int), gowersU2Z N (fun x => f ((x + a) % N)) = gowersU2Z N f ∧ gowersU3Z N (fun x => f ((x + a) % N)) = gowersU3Z N f ∧ gowersU4Z N (fun x => f ((x + a) % N)) = gowersU4Z N f

def N014_Spec : Prop :=
  ∀ (N : Nat) (c : Int) (f : Nat → Int), gowersU2Z N (fun x => c * f x) = c ^ 4 * gowersU2Z N f ∧ gowersU3Z N (fun x => c * f x) = c ^ 8 * gowersU3Z N f ∧ gowersU4Z N (fun x => c * f x) = c ^ 16 * gowersU4Z N f

def N015_Spec : Prop :=
  ∀ (M : Nat) (f chi q : Nat → Int), (isLinearCharXor chi) → (isQuadraticPhaseXor q) → gowersU2Xor M (fun x => chi x * f x) = gowersU2Xor M f ∧ gowersU3Xor M (fun x => q x * f x) = gowersU3Xor M f

def N016_Spec : Prop :=
  ∀ (n : Nat), gowersU3Xor (8 ^ n) (cubicFn n) = (1408 : Int) ^ n ∧ gowersU4Xor (8 ^ n) (cubicFn n) = ((8 ^ n : Nat) : Int) ^ 5

def N017_Spec : Prop :=
  ∀ (N : Nat), (1 < N) → (Nat.gcd 2 N = 1) → (Nat.gcd 3 N = 1) → ∀ (M : Int) (f0 f1 f2 f3 f4 : Nat → Int), (∀ x, x < N → f1 x * f1 x ≤ M * M) → (∀ x, x < N → f2 x * f2 x ≤ M * M) → (∀ x, x < N → f3 x * f3 x ≤ M * M) → (∀ x, x < N → f4 x * f4 x ≤ M * M) → (sum5AP N f0 f1 f2 f3 f4) ^ 16 ≤ (N : Int) ^ 27 * M ^ 64 * gowersU4Z N f0

def N018_Spec : Prop :=
  ∀ (N : Nat), (0 < N) → ∀ (f00 f01 f10 f11 : Nat → Int), (gowersIP2Z N f00 f01 f10 f11) ^ 4 ≤ gowersU2Z N f00 * gowersU2Z N f01 * gowersU2Z N f10 * gowersU2Z N f11

def N019_Spec : Prop :=
  ∀ (N k : Nat), (0 < N) → ∀ (A : Nat → Bool), cardOn N A ≤ cyclicKAPCount N k A

def N020_Spec : Prop :=
  ∀ (N : Nat), (0 < N) → ∀ (A : Nat → Bool), gowersU2Z N (fun x => if A x then 1 else 0) = (energyMod N A : Int)

def N021_Spec : Prop :=
  ∀ (J D : Nat), (∀ j, j < J → (j + 1) * (j + 2) * (j + 3) ∣ D) → 2 * sumNat J (fun j => D / ((j + 1) * (j + 2) * (j + 3))) + D / ((J + 1) * (J + 2)) = D / 2

def N022_Spec : Prop :=
  ∀ (J D : Nat) (A : Nat → Bool), scaledRecipSum J D A ≤ sumNat J (fun j => dyadicCount A j * (D / 2 ^ j))

def N023_Spec : Prop :=
  ∀ (J D : Nat) (A : Nat → Bool), sumNat J (fun j => dyadicCount A j * (D / 2 ^ (j + 1))) ≤ scaledRecipSum J D A

def N024_Spec : Prop :=
  ∀ (J D : Nat), (∀ j, j < J → (j + 1) * (j + 2) ∣ D) → sumNat J (fun j => D / ((j + 1) * (j + 1))) + 2 * (D / (J + 1)) ≤ 2 * D

def N025_Spec : Prop :=
  ∀ (M D : Nat), (∀ k, k < M → (k + 1) * (k + 2) ∣ D) → sumNat M (fun k => (2 ^ k) * (D / (2 ^ k * ((k + 1) * (k + 2))))) + D / (M + 1) ≤ D

def N026_Spec : Prop :=
  ∀ (m D : Nat), (2 ^ m ∣ D) → D + m * (D / 2) ≤ sumNat (2 ^ m) (fun k => D / (k + 1))

def N027_Spec : Prop :=
  ∀ (q L D : Nat), (2 ≤ q) → (1 ≤ L) → (L ∣ D) → ∀ (u : Nat → Nat), (∀ j, j < L ^ q → 0 < u j) → (∀ j, j < L ^ q → u j ^ q ≤ j + 1) → L ^ (q - 1) * D ≤ sumNat (L ^ q) (fun j => D / u j)

def N028_Spec : Prop :=
  (5 + 1) ^ 2 ≥ 2 ^ 5 ∧ ∀ m, 6 ≤ m → (m + 1) ^ 2 < 2 ^ m

def N029_Spec : Prop :=
  51 ^ 9 ≥ 2 ^ 51 ∧ ∀ T, 52 ≤ T → T ^ 9 < 2 ^ T

def N030_Spec : Prop :=
  ∀ (r k N B : Nat), (2 ≤ k) → (∀ A : Nat → Bool, ¬ hasKAPIn N k A → cardOn N A ≤ B) → (r * B < N) → ∀ (col : Nat → Nat), (∀ x, x < N → col x < r) → ∃ c, c < r ∧ hasKAPIn N k (fun x => decide (col x = c))

def N031_Spec : Prop :=
  ∀ (n : Nat) (w : Nat → Nat) (x y z : Nat → Int), (∀ i, i < n → 0 < w i) → (∀ i, i < n → x i + z i = 2 * y i) → (sumInt n (fun i => (w i : Int) * (x i * x i)) =
                 sumInt n (fun i => (w i : Int) * (y i * y i))) → (sumInt n (fun i => (w i : Int) * (z i * z i)) =
                 sumInt n (fun i => (w i : Int) * (y i * y i))) → ∀ i, i < n → x i = y i ∧ y i = z i

def N032_Spec : Prop :=
  ∀ (n : Nat) (w : Nat → Nat) (x : Nat → Int), (sumInt n (fun i => (w i : Int) * (x i * x i))) % 2 = (sumInt n (fun i => (w i : Int) * x i)) % 2 ∧ (sumInt n (fun i => (w i : Int) * x i)) * (sumInt n (fun i => (w i : Int) * x i)) ≤ (sumInt n (fun i => (w i : Int))) * (sumInt n (fun i => (w i : Int) * (x i * x i)))

def N033_Spec : Prop :=
  ∀ (n r : Nat) (x : Nat → Int), (∀ i, i < n → -(r : Int) ≤ x i ∧ x i ≤ (r : Int)) → 0 ≤ sumInt n (fun i => x i * x i) ∧ sumInt n (fun i => x i * x i) ≤ (n : Int) * ((r : Int) * (r : Int)) ∧ 4 * (n * (r * r) + 1) ≤ (n * ((2 * r) * (2 * r)) + 1) + 3

def N034_Spec : Prop :=
  ∀ (n r : Nat) (x : Nat → Int), (∀ i, i < n → -(r : Int) ≤ x i ∧ x i ≤ (r : Int)) → (sumInt n x = 0) → (sumInt n (fun i => x i * x i)) % 2 = 0 ∧ (∃ q : Nat, 2 * q ≤ n * (r * r) ∧ (2 * q : Int) = sumInt n (fun i => x i * x i)) ∧ 8 * ((n * (r * r)) / 2) ≤ n * ((2 * r) * (2 * r))

def N035_Spec : Prop :=
  ∀ (n : Nat) (d x y z : Nat → Nat), (∀ i, i < n → 1 ≤ d i) → (∀ i, i < n → x i < d i) → (∀ i, i < n → y i < d i) → (∀ i, i < n → z i < d i) → (encMixed n d x + encMixed n d z = 2 * encMixed n d y) → ∀ i, i < n → x i + z i = 2 * y i

def N036_Spec : Prop :=
  ∀ (m : Nat), cardOn (3 ^ m) (isStanley m) = 2 ^ m ∧ ¬ hasKAPIn (3 ^ m) 3 (isStanley m)

def N037_Spec : Prop :=
  ∀ (N M : Nat), (1 ≤ N) → (1 ≤ M) → ∀ (A B : Nat → Bool), (¬ hasKAPIn N 3 A) → (¬ hasKAPIn M 3 B) → cardOn ((2 * N - 1) * (M - 1) + N) (prodSet3 N A B) = cardOn N A * cardOn M B ∧ ¬ hasKAPIn ((2 * N - 1) * (M - 1) + N) 3 (prodSet3 N A B)

def N038_Spec : Prop :=
  ∀ (N : Nat), (1 ≤ N) → ∀ (A : Nat → Bool), (¬ hasKAPIn N 3 A) → cardOn (3 * N - 1) (prodSet3 N A (fun _ => true)) = 2 * cardOn N A ∧ ¬ hasKAPIn (3 * N - 1) 3 (prodSet3 N A (fun _ => true))

def N039_Spec : Prop :=
  ∀ (m : Nat), tightLen3 m = (3 ^ m + 1) / 2 ∧ cardOn (tightLen3 m) (tightSet3 m) = 2 ^ m ∧ ¬ hasKAPIn (tightLen3 m) 3 (tightSet3 m)

def N040_Spec : Prop :=
  ∀ (n : Nat) (x y z : Nat → Int), (∀ i, i < n → x i + z i = 2 * y i) → (sumInt n (fun i => x i ^ 4) = sumInt n (fun i => y i ^ 4)) → (sumInt n (fun i => z i ^ 4) = sumInt n (fun i => y i ^ 4)) → (∀ a b : Int, 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 = (a - b) ^ 2 * (6 * (a + b) ^ 2 + (a - b) ^ 2)) ∧ (∀ i, i < n → x i = y i ∧ y i = z i)

def N041_Spec : Prop :=
  ∀ (k N : Nat), (3 ≤ k) → (1 ≤ N) → ∀ (A : Nat → Bool), (¬ hasKAPIn N k A) → cardOn ((2 * k - 3) * N - (k - 2)) (prodSetK N A (fun _ => true)) = (k - 1) * cardOn N A ∧ ¬ hasKAPIn ((2 * k - 3) * N - (k - 2)) k (prodSetK N A (fun _ => true))

def N042_Spec : Prop :=
  ∀ (k m : Nat), (3 ≤ k) → tightLenK k m = ((2 * k - 3) ^ m + 1) / 2 ∧ cardOn (tightLenK k m) (tightSetK k m) = (k - 1) ^ m ∧ ¬ hasKAPIn (tightLenK k m) k (tightSetK k m)

def N043_Spec : Prop :=
  ∀ (p m : Nat), (2 ≤ p) → (∀ r, 0 < r → r < p → Nat.gcd r p = 1) → cardOn (p ^ m) (omitDigit p m) = (p - 1) ^ m ∧ ¬ hasKAPIn (p ^ m) p (omitDigit p m)

def N044_Spec : Prop :=
  ∀ (N k1 k2 : Nat), (k1 ≤ k2) → ∀ (A : Nat → Bool), (¬ hasKAPIn N k1 A) → ¬ hasKAPIn N k2 A

def N045_Spec : Prop :=
  ∀ (n : Nat) (a v : Nat → Int), (sumInt n v = 0) → (∃ i, i < n ∧ v i ≠ 0) → (quadAlongAP n a v 0 + quadAlongAP n a v 3 - quadAlongAP n a v 1 - quadAlongAP n a v 2 = 4 * sumInt n (fun i => v i * v i)) ∧ (8 ≤ quadAlongAP n a v 0 + quadAlongAP n a v 3 - quadAlongAP n a v 1 - quadAlongAP n a v 2) ∧ (∀ R : Int, ¬ (R ≤ quadAlongAP n a v 0 ∧ quadAlongAP n a v 0 < R + 4 ∧ R ≤ quadAlongAP n a v 1 ∧ quadAlongAP n a v 1 < R + 4 ∧ R ≤ quadAlongAP n a v 2 ∧ quadAlongAP n a v 2 < R + 4 ∧ R ≤ quadAlongAP n a v 3 ∧ quadAlongAP n a v 3 < R + 4))

def N046_Spec : Prop :=
  ∀ (n m : Nat), (1 ≤ m) → ∀ (a v : Nat → Int), (sumInt n v = 0) → (∃ i, i < n ∧ v i ≠ 0) → (quadAlongAP n a v 0 + quadAlongAP n a v (2 * (m : Int)) - 2 * quadAlongAP n a v (m : Int) = 2 * ((m : Int) * (m : Int)) * sumInt n (fun i => v i * v i)) ∧ (∀ R : Int, ¬ (R ≤ quadAlongAP n a v 0 ∧ quadAlongAP n a v 0 < R + 2 * ((m : Int) * (m : Int)) ∧ R ≤ quadAlongAP n a v (m : Int) ∧ quadAlongAP n a v (m : Int) < R + 2 * ((m : Int) * (m : Int)) ∧ R ≤ quadAlongAP n a v (2 * (m : Int)) ∧ quadAlongAP n a v (2 * (m : Int)) < R + 2 * ((m : Int) * (m : Int))))

def N047_Spec : Prop :=
  ∀ (n m : Nat) (a v R : Nat → Int), (0 < sumInt n (fun i => v i * v i)) → (∀ j, j < 2 * m + 1 → ∃ t, t < m ∧ quadAlongAP n a v (j : Int) = R t) → False

def N048_Spec : Prop :=
  ∀ (k n d : Nat), (1 ≤ d) → ∀ (x : Nat → Nat → Nat), (∀ j, j < k → ∀ i, i < n → x j i < d) → (∀ j, j + 2 < k →
      encMixed n (fun _ => d) (x j) + encMixed n (fun _ => d) (x (j + 2)) =
      2 * encMixed n (fun _ => d) (x (j + 1))) → ∀ j, j + 2 < k → ∀ i, i < n → x j i + x (j + 2) i = 2 * x (j + 1) i

def N049_Spec : Prop :=
  ∀ (n : Nat) (a v : Nat → Int), quarticAlongAP n a v 0 - 4 * quarticAlongAP n a v 1 + 6 * quarticAlongAP n a v 2 - 4 * quarticAlongAP n a v 3 + quarticAlongAP n a v 4 = 24 * sumInt n (fun i => v i ^ 4)

def N050_Spec : Prop :=
  ∀ (k N M : Nat), (3 ≤ k) → (1 ≤ N) → (1 ≤ M) → ∀ (A B : Nat → Bool), (¬ hasKAPIn N k A) → (¬ hasKAPIn M k B) → cardOn ((2 * N - 1) * (M - 1) + N) (prodSetK N A B) = cardOn N A * cardOn M B ∧ ¬ hasKAPIn ((2 * N - 1) * (M - 1) + N) k (prodSetK N A B)

def N051_Spec : Prop :=
  ∀ (m Q k : Nat) (A : Nat → Bool), cardOn (m * Q) A = sumNat m (fun r => cardOn Q (fun q => A (m * q + r))) ∧ (¬ hasKAPIn (m * Q) k A → ∀ r, r < m → ¬ hasKAPIn Q k (fun q => A (m * q + r)))

def N052_Spec : Prop :=
  ∀ (M B k : Nat), (∀ S : Nat → Bool, ¬ hasKAPIn M k S → cardOn M S ≤ B) → ∀ (N : Nat) (A : Nat → Bool), (¬ hasKAPIn N k A) → cardOn N A ≤ (N / M) * B + (N % M)

def N053_Spec : Prop :=
  ∀ (N : Nat) (A : Nat → Bool), (¬ hasKAPIn N 3 A) → cardOn N A ≤ (N / 19) * 8 + (N % 19) ∧ 19 * cardOn N A ≤ 8 * N + 11 * (N % 19)

def N054_Spec : Prop :=
  ∀ (N : Nat) (A : Nat → Bool), (¬ hasKAPIn N 4 A) → cardOn N A ≤ (N / 16) * 10 + (N % 16) ∧ 8 * cardOn N A ≤ 5 * N + 3 * (N % 16)

def N055_Spec : Prop :=
  ∀ (N : Nat) (A : Nat → Bool), (¬ hasKAPIn N 5 A) → cardOn N A ≤ (N / 22) * 16 + (N % 22) ∧ 11 * cardOn N A ≤ 8 * N + 3 * (N % 22)

def N056_Spec : Prop :=
  ∀ (N k : Nat), (2 ≤ k) → ∀ (A : Nat → Bool), cardOn N (fun x => A (N - 1 - x)) = cardOn N A ∧ (¬ hasKAPIn N k A → ¬ hasKAPIn N k (fun x => A (N - 1 - x)))

def N057_Spec : Prop :=
  ∀ (N d : Nat), (0 < d) → (2 * d ≤ N) → ∀ (A : Nat → Bool), (¬ hasKAPIn N 3 A) → cardOn (N - 2 * d) A + cardOn (N - 2 * d) (fun x => A (x + d)) + cardOn (N - 2 * d) (fun x => A (x + 2 * d)) ≤ 2 * (N - 2 * d)

def N058_Spec : Prop :=
  ∀ (N k d : Nat), (2 ≤ k) → (0 < d) → ((k - 1) * d ≤ N) → ∀ (A : Nat → Bool), (¬ hasKAPIn N k A) → sumNat k (fun j => cardOn (N - (k - 1) * d) (fun x => A (x + j * d))) ≤ (k - 1) * (N - (k - 1) * d)

def N059_Spec : Prop :=
  ∀ (N d : Nat) (lam : Int), (0 ≤ lam) → ∀ (adj : Nat → Nat → Bool), (∀ x y, x < N → y < N → adj x y = adj y x) → (∀ x, x < N → sumNat N (fun y => if adj x y then 1 else 0) = d) → (∀ f : Nat → Int, sumInt N f = 0 →
      -lam * sumInt N (fun x => f x * f x) ≤
      sumInt N (fun x => sumInt N (fun y => (if adj x y then (1 : Int) else 0) * f x * f y))) → ∀ (A : Nat → Bool), (∀ x y, x < N → y < N → A x = true → A y = true → adj x y = false) → ((d : Int) + lam) * (cardOn N A : Int) ≤ lam * (N : Int)

def N060_Spec : Prop :=
  ∀ (M B k Q : Nat), (2 ≤ k) → (B ≤ M) → (∀ S : Nat → Bool, ¬ hasKAPIn M k S → cardOn M S ≤ B) → ∀ (A : Nat → Bool), cardOn (Q * M) A ≤ Q * B + (M - B) * sumNat Q (fun q => if blockHasKAP M k A q then 1 else 0)

def N061_Spec : Prop :=
  ∀ (N : Nat) (A B C : Nat → Bool), cardOn N B * cardOn (2 * N) (diffSet N A C) ≤ cardOn (2 * N) (diffSet N A B) * cardOn (2 * N) (diffSet N B C)

def N062_Spec : Prop :=
  ∀ (N : Nat) (A : Nat → Bool), energyAdd N A = energyDiff N A

def N063_Spec : Prop :=
  ∀ (N : Nat) (A : Nat → Bool), (cardOn N A * cardOn N A - cardOn N A) * (cardOn N A * cardOn N A - cardOn N A) ≤ (cardOn (2 * N) (diffSet N A A) - 1) * (energyDiff N A - cardOn N A * cardOn N A)

def N064_Spec : Prop :=
  ∀ (N : Nat) (A : Nat → Bool), (¬ hasKAPIn N 3 A) → cardOn (2 * N) (sumSet N A A) = cardOn N A + cardOn (2 * N) (restrictedSumSet N A) ∧ (cardOn N A * cardOn N A - cardOn N A) * (cardOn N A * cardOn N A - cardOn N A) ≤ (cardOn (2 * N) (sumSet N A A) - cardOn N A) * (energyAdd N A - cardOn N A)

def N065_Spec : Prop :=
  ∀ (N : Nat) (A : Nat → Bool), cardOn N A ^ 6 ≤ cardOn (2 * N) (sumSet N A A) ^ 2 * energy3Add N A

def N066_Spec : Prop :=
  ∀ (N : Nat) (A B : Nat → Bool), crossEnergy N A B * crossEnergy N A B ≤ energyDiff N A * energyDiff N B

def N067_Spec : Prop :=
  ∀ (N M : Nat) (A : Nat → Bool) (pi : Nat → Nat), (∀ x, x < N → pi x < M) → cardOn N A * cardOn N A ≤ cardOn M (imgIndicator N A pi) * sumNat M (fun y => fiberSize N A pi y * fiberSize N A pi y)

def N068_Spec : Prop :=
  ∀ (N m : Nat), (0 < m) → ∀ (A : Nat → Bool), cardOn N A ^ 4 ≤ m * sumNat m (fun s => modResidueConv N m A s * modResidueConv N m A s)

def N069_Spec : Prop :=
  ∀ (N d : Nat), (0 < d) → (3 * d ≤ N) → ∀ (A : Nat → Bool), (¬ hasKAPIn N 4 A) → cardOn (N - 3 * d) (fun x => A x && A (x + d)) + cardOn (N - 3 * d) (fun x => A (x + 2 * d) && A (x + 3 * d)) ≤ N - 3 * d

def N070_Spec : Prop :=
  ∀ (N : Nat) (A : Nat → Bool), (¬ hasKAPIn N 3 A) → (cardOn N A * cardOn N A - cardOn N A) ^ 4 ≤ (cardOn (2 * N) (sumSet N A A) - cardOn N A) * (cardOn (2 * N) (diffSet N A A) - 1) * (energyAdd N A - cardOn N A) * (energyAdd N A - cardOn N A * cardOn N A)

def N071_Spec : Prop :=
  ∀ (p : Nat), (3 ≤ p) → (∀ r, 0 < r → r < p → (r ^ (p - 1)) % p = 1) → ∀ (x y z : Nat),
    let delta := (x + z + (p - 2) * y) % p
    ((delta ^ (p - 1)) % p = 0 ↔ (x + z) % p = (2 * y) % p) ∧ ((x + z) % p ≠ (2 * y) % p → (delta ^ (p - 1)) % p = 1)

def N072_Spec : Prop :=
  ∀ (n : Nat), (sumNat (3 ^ n) (fun x => if 4 * n ≤ 3 * digitSum3 n x then 1 else 0) = trinomM3 n) ∧ (trinomM3 3 = 10) ∧ (3 * trinomM3 4 = 45 ∧ 45 < 3 ^ 4)

def N073_Spec : Prop :=
  ∀ (p : Nat), (5 ≤ p) → (∀ r, 0 < r → r < p → (r ^ (p - 1)) % p = 1) → ∀ (x0 x1 x2 x3 : Nat),
    let u := (x0 + x2 + (p - 2) * x1) % p
    let v := (x1 + x3 + (p - 2) * x2) % p
    let ind4 := ((p + 1 - (u ^ (p - 1)) % p) * (p + 1 - (v ^ (p - 1)) % p)) % p
    (ind4 = 1 ↔ (x0 + x2) % p = (2 * x1) % p ∧ (x1 + x3) % p = (2 * x2) % p) ∧
    (¬ ((x0 + x2) % p = (2 * x1) % p ∧ (x1 + x3) % p = (2 * x2) % p) → ind4 = 0)

def N074_Spec : Prop :=
  ∀ r N : Nat, ∀ D : Nat → Nat → Int, ∀ u v : Nat → Nat → Int, (∀ i, i < N → D i i ≠ 0) → (∀ i j, i < N → j < N → i ≠ j → D i j = 0) → (∀ i j, i < N → j < N → D i j = sumInt r (fun t => u t i * v t j)) → N ≤ r

def N075_Spec : Prop :=
  ∀ (p : Nat), (3 ≤ p) → (∀ a b, (a * b) % p = 0 → a % p = 0 ∨ b % p = 0) → ∀ d, 0 < d → valP p (2 * d) = valP p d

def N076_Spec : Prop :=
  ∀ (q b : Nat), (1 ≤ q) → ∀ n : Nat, ∀ A : Nat → Bool, (∀ level prefix_idx, level < n → sumNat q (fun c => if (List.range (q ^ level)).any (fun r => A ((q * prefix_idx + c) * q ^ level + r)) then 1 else 0) ≤ b) → cardOn (q ^ n) A ≤ b ^ n

def N077_Spec : Prop :=
  ∀ (q n : Nat), (2 ≤ q) → geomSum q (2 * n) = (q ^ n + 1) * geomSum q n

def N078_Spec : Prop :=
  ∀ (N B w c L : Nat) (A : Nat → Bool) (enc : Nat → Nat), (∀ x, x < N → A x = true → enc x < B ^ w * c ^ L) → (∀ x y, x < N → y < N → A x = true → A y = true → enc x = enc y → x = y) → cardOn N A ≤ B ^ w * c ^ L

def N079_Spec : Prop :=
  ∀ (p : Nat) (a : Nat → Int), ((∀ r, r < p → a r = a 0) → sumInt p a = (p : Int) * a 0) ∧ (∀ q : Int, (∀ r, r < p → a r % q = a 0 % q) → (sumInt p a) % q = ((p : Int) * a 0) % q)

def N080_Spec : Prop :=
  ∀ (k d n : Nat), (4 ≤ k) → (2 ≤ d) → (1 ≤ n) → (2 * d - 1) ^ n < ((k - 1) * (d - 1) + 1) ^ n

def N081_Spec : Prop :=
  ∀ (N : Nat) (A : Nat → Bool), (¬ hasSqDiffIn N A) → cardOn N A ≤ (N / 5) * 2 + (N % 5) ∧ 5 * cardOn N A ≤ 2 * N + 3 * (N % 5)

def N082_Spec : Prop :=
  cardOn 25 sarkozyP5 = 10 ∧ ¬ hasSqDiffIn 25 sarkozyP5 ∧ hasSqDiffIn 26 sarkozyP5

def N083_Spec : Prop :=
  ∀ (N : Nat) (A : Nat → Bool), (¬ hasKAPIn N 3 A) → sumNat (2 * N) (fun x => sumNat (2 * N) (fun y => if cornerLift2D N A x y then 1 else 0)) = N * cardOn N A ∧ ¬ hasCorner2D (2 * N) (cornerLift2D N A)

def N084_Spec : Prop :=
  ∀ (N k : Nat), (2 ≤ k) → ∀ (A : Nat → Bool), (¬ hasKAPIn N k A) → ∀ (v : Nat → Nat) (d : Nat), (0 < d) → (simplexProj (k - 1) v < N) → (A (simplexProj (k - 1) v) = true) → (∀ i, i < k - 1 →
      simplexProj (k - 1) (shiftCoord v i d) < N ∧ A (simplexProj (k - 1) (shiftCoord v i d)) = true) → False

def N085_Spec : Prop :=
  ∀ (N k a b : Nat), (1 < N) → (Nat.gcd a N = 1) → ∀ (A : Nat → Bool),
    let A' : Nat → Bool := fun x => A ((a * x + b) % N)
    cardOn N A' = cardOn N A ∧ cyclicKAPCount N k A' = cyclicKAPCount N k A

def N086_Spec : Prop :=
  ∀ (N M k a s : Nat), (0 < s) → (∀ t, t < M → a + t * s < N) → ∀ (A : Nat → Bool), (¬ hasKAPIn N k A) → ¬ hasKAPIn M k (fun t => A (a + t * s))

def N087_Spec : Prop :=
  ∀ (m x : Nat), (x < 3 ^ m) → (isStanley m x = false) → hasKAPIn (3 ^ m) 3 (fun y => isStanley m y || decide (y = x))

def N088_Spec : Prop :=
  ∀ (p m x : Nat), (2 ≤ p) → (x < p ^ m) → (omitDigit p m x = false) → hasKAPIn (p ^ m) p (fun y => omitDigit p m y || decide (y = x))

def N089_Spec : Prop :=
  ∀ (M Q k B : Nat), (∀ S : Nat → Bool, ¬ hasKAPIn Q k S → cardOn Q S ≤ B) → ∀ (A : Nat → Bool), (¬ hasKAPIn (M * Q) k A) → cardOn (M * Q) A ≤ M * B

def N090_Spec : Prop :=
  ∀ (M B m : Nat) (P : Nat → Nat → Nat), (∀ S : Nat → Bool, ¬ hasPolyProgIn M m P S → cardOn M S ≤ B) → ∀ (N : Nat) (A : Nat → Bool), (¬ hasPolyProgIn N m P A) → cardOn N A ≤ (N / M) * B + (N % M)

def N091_Spec : Prop :=
  ∀ (M : Nat), (0 < M) → ∀ (val : Nat → Int) (L : Int), (L ≤ sumInt M val) → ∃ i, i < M ∧ L ≤ (M : Int) * val i

def N092_Spec : Prop :=
  ∀ (N k : Nat), (2 ≤ k) → 2 * (k - 1) * kapCountAll N k ≤ N * N

def N093_Spec : Prop :=
  ∀ (N k : Nat) (A : Nat → Bool), (¬ hasKAPIn N k A) → (∀ mask, isSubmask N A mask = true → ¬ hasKAPIn N k (fun x => mask.testBit x)) ∧ sumNat (2 ^ N) (fun mask => if isSubmask N A mask then 1 else 0) = 2 ^ (cardOn N A)

def N094_Spec : Prop :=
  ∀ (N k : Nat) (H : Nat → Bool), (isKAPHittingSet N k H ↔ ¬ hasKAPIn N k (fun x => !H x)) ∧ cardOn N H + cardOn N (fun x => !H x) = N

def N095_Spec : Prop :=
  ∀ (p k D : Nat), (0 < p) → ∀ (w : Nat → Nat), (∀ x, x < p → D ≤ sumNat k (fun j => w ((x + j) % p))) → p * D ≤ k * sumNat p w

def N096_Spec : Prop :=
  (∀ k, 2 ≤ k → (k - 2) * k + 1 = (k - 1) * (k - 1)) ∧ (8 * 2 < 19 * 1 ∧ 10 * 3 < 16 * 2 ∧ 16 * 4 < 22 * 3)

def N097_Spec : Prop :=
  (∀ col : Nat → Nat, (∀ x, x < 19 → col x < 2) → ∃ c, c < 2 ∧ hasKAPIn 19 3 (fun x => decide (col x = c))) ∧ (∀ r k M B, 2 ≤ k → (∀ A, ¬ hasKAPIn M k A → cardOn M A ≤ B) → r * B < M → ∀ col : Nat → Nat, (∀ x, x < M → col x < r) → ∃ c, c < r ∧ hasKAPIn M k (fun x => decide (col x = c)))

def N098_Spec : Prop :=
  ∀ (N1 N2 k : Nat), (1 < N1) → (1 < N2) → (Nat.gcd N1 N2 = 1) → ∀ (A B : Nat → Bool), (¬ hasNonTrivCyclicKAP N1 k A) → (¬ hasNonTrivCyclicKAP N2 k B) → cardOn (N1 * N2) (crtSet N1 N2 A B) = cardOn N1 A * cardOn N2 B ∧ ¬ hasNonTrivCyclicKAP (N1 * N2) k (crtSet N1 N2 A B)

def N099_Spec : Prop :=
  ∀ (N k P : Nat) (A H : Nat → Bool) (apStart apStep : Nat → Nat), (∀ t, t < P → 0 < apStep t ∧ apStart t + (k - 1) * apStep t < N ∧
      ∀ j, j < k → A (apStart t + j * apStep t) = true) → (∀ t1 t2 j1 j2, t1 < P → t2 < P → j1 < k → j2 < k →
      apStart t1 + j1 * apStep t1 = apStart t2 + j2 * apStep t2 → t1 = t2) → (¬ hasKAPIn N k (fun x => A x && !H x)) → P ≤ cardOn N H

def N100_Spec : Prop :=
  (∀ n : Nat, gowersU3Xor (8 ^ n) (cubicFn n) = 1408 ^ n ∧ gowersU4Xor (8 ^ n) (cubicFn n) = ((8 ^ n : Nat) : Int) ^ 5) ∧ (∀ k m, 3 ≤ k → tightLenK k m = ((2 * k - 3) ^ m + 1) / 2 ∧ cardOn (tightLenK k m) (tightSetK k m) = (k - 1) ^ m ∧ ¬ hasKAPIn (tightLenK k m) k (tightSetK k m)) ∧ (∀ A, ¬ hasKAPIn 19 3 A → cardOn 19 A ≤ 8) ∧ (∀ A, ¬ hasKAPIn 16 4 A → cardOn 16 A ≤ 10) ∧ (∀ A, ¬ hasKAPIn 22 5 A → cardOn 22 A ≤ 16) ∧ (∀ N A B C, cardOn N B * cardOn (2 * N) (diffSet N A C) ≤ cardOn (2 * N) (diffSet N A B) * cardOn (2 * N) (diffSet N B C)) ∧ (cardOn 25 sarkozyP5 = 10 ∧ ¬ hasSqDiffIn 25 sarkozyP5 ∧ hasSqDiffIn 26 sarkozyP5) ∧ (∀ col : Nat → Nat, (∀ x, x < 19 → col x < 2) → ∃ c, c < 2 ∧ hasKAPIn 19 3 (fun x => decide (col x = c)))

end Challenge
