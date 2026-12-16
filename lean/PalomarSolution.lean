module

import Solution

@[expose] public section

/-!
# Palomar Solution Surface — Campaign 16: 100 Frontier Discoveries (N001–N100) & A01–A05 Bounds

Zero-`sorry`, zero-`Classical.choice` (`[propext, Quot.sound]`) proofs discharging all six
flagship theorems specified in `PalomarChallenge.lean`.
-/

namespace Frontier100.Palomar

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

def cardOn (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun i => if A i then 1 else 0)

def hasKAPIn (N k : Nat) (A : Nat → Bool) : Prop :=
  ∃ a d, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ j, j < k → A (a + j * d) = true

def sumPow (q T : Nat) : Nat :=
  sumNat T (fun t => (t + 1) ^ q)

def gowersU2Xor (M : Nat) (f : Nat → Int) : Int :=
  sumInt M (fun h =>
    let s := sumInt M (fun x => f x * f (x ^^^ h))
    s * s)

def gowersU3Xor (M : Nat) (f : Nat → Int) : Int :=
  sumInt M (fun h1 =>
    gowersU2Xor M (fun x => f x * f (x ^^^ h1)))

def gowersU4Xor (M : Nat) (f : Nat → Int) : Int :=
  sumInt M (fun h1 =>
    gowersU3Xor M (fun x => f x * f (x ^^^ h1)))

def cubicBase (u : Nat) : Int := if u % 8 == 7 then -1 else 1

def cubicFn : Nat → Nat → Int
  | 0, _ => 1
  | n + 1, x => cubicBase (x % 8) * cubicFn n (x / 8)

def quadAlongAP (n : Nat) (a v : Nat → Int) (j : Int) : Int :=
  sumInt n (fun i => (a i + j * v i) * (a i + j * v i))

def digitSum3 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x % 3) + digitSum3 n (x / 3)

def trinomM3 (n : Nat) : Nat :=
  sumNat (3 ^ n) (fun x => if 3 * digitSum3 n x ≤ 2 * n then 1 else 0)

private theorem sumNat_eq (n : Nat) (f : Nat → Nat) :
    sumNat n f = Frontier100.sumNat n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, Frontier100.sumNat, ih]

private theorem sumInt_eq (n : Nat) (f : Nat → Int) :
    sumInt n f = Frontier100.sumInt n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumInt, Frontier100.sumInt, ih]

private theorem cardOn_eq (N : Nat) (A : Nat → Bool) :
    cardOn N A = Frontier100.cardOn N A := sumNat_eq N _

private theorem hasKAPIn_iff (N k : Nat) (A : Nat → Bool) :
    hasKAPIn N k A ↔ Frontier100.Part03.hasKAPIn N k A := Iff.rfl

private theorem gowersU2Xor_eq (M : Nat) (f : Nat → Int) :
    gowersU2Xor M f = Frontier100.gowersU2Xor M f := by
  unfold gowersU2Xor Frontier100.gowersU2Xor
  rw [sumInt_eq]
  have hfn : (fun h =>
      let s := sumInt M (fun x => f x * f (x ^^^ h))
      s * s) = (fun h =>
      let s := Frontier100.sumInt M (fun x => f x * f (x ^^^ h))
      s * s) := funext fun h => by dsimp only; rw [sumInt_eq]
  rw [hfn]

private theorem gowersU3Xor_eq (M : Nat) (f : Nat → Int) :
    gowersU3Xor M f = Frontier100.gowersU3Xor M f := by
  unfold gowersU3Xor Frontier100.gowersU3Xor
  rw [sumInt_eq]
  have hfn : (fun h1 => gowersU2Xor M (fun x => f x * f (x ^^^ h1))) =
      (fun h1 => Frontier100.gowersU2Xor M (fun x => f x * f (x ^^^ h1))) :=
    funext fun h1 => gowersU2Xor_eq M _
  rw [hfn]

private theorem gowersU4Xor_eq (M : Nat) (f : Nat → Int) :
    gowersU4Xor M f = Frontier100.gowersU4Xor M f := by
  unfold gowersU4Xor Frontier100.gowersU4Xor
  rw [sumInt_eq]
  have hfn : (fun h1 => gowersU3Xor M (fun x => f x * f (x ^^^ h1))) =
      (fun h1 => Frontier100.gowersU3Xor M (fun x => f x * f (x ^^^ h1))) :=
    funext fun h1 => gowersU3Xor_eq M _
  rw [hfn]

private theorem cubicFn_eq (n : Nat) :
    cubicFn n = Frontier100.Part02.cubicFn n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    funext x
    simp only [cubicFn, Frontier100.Part02.cubicFn, cubicBase, Frontier100.Part02.cubicBase, ih]

private theorem quadAlongAP_eq (n : Nat) (a v : Nat → Int) (j : Int) :
    quadAlongAP n a v j = Frontier100.Part05.quadAlongAP n a v j :=
  sumInt_eq n _

private theorem digitSum3_eq (n x : Nat) :
    digitSum3 n x = Frontier100.Part08.digitSum3 n x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp only [digitSum3, Frontier100.Part08.digitSum3, ih]

private theorem trinomM3_eq (n : Nat) :
    trinomM3 n = Frontier100.Part08.trinomM3 n := by
  unfold trinomM3 Frontier100.Part08.trinomM3
  rw [sumNat_eq]
  have hfn : (fun x => if 3 * digitSum3 n x ≤ 2 * n then 1 else 0) =
      (fun x => if 3 * Frontier100.Part08.digitSum3 n x ≤ 2 * n then 1 else 0) :=
    funext fun x => by rw [digitSum3_eq]
  rw [hfn]

theorem n001_raghavan_q5_sifting_wall :
    ∀ T : Nat, 1 ≤ T → T ^ 6 < 6 * sumPow 5 T := by
  intro T hT
  unfold sumPow; rw [sumNat_eq]
  exact Solution.N001 T hT

theorem n016_cubic_phase_u3_u4_exponential_separation :
    ∀ n : Nat,
      gowersU3Xor (8 ^ n) (cubicFn n) = (1408 : Int) ^ n ∧
      gowersU4Xor (8 ^ n) (cubicFn n) = ((8 ^ n : Nat) : Int) ^ 5 := by
  intro n
  rw [gowersU3Xor_eq, gowersU4Xor_eq, cubicFn_eq]
  exact Solution.N016 n

theorem n034_behrend_8x_centered_hyperplane_compression :
    ∀ (n r : Nat) (x : Nat → Int),
      (∀ i, i < n → -(r : Int) ≤ x i ∧ x i ≤ (r : Int)) →
      sumInt n x = 0 →
      (sumInt n (fun i => x i * x i)) % 2 = 0 ∧
      (∃ q : Nat, 2 * q ≤ n * (r * r) ∧ (2 * q : Int) = sumInt n (fun i => x i * x i)) ∧
      8 * ((n * (r * r)) / 2) ≤ n * ((2 * r) * (2 * r)) := by
  intro n r x hx hsum
  rw [sumInt_eq] at hsum
  have h := Solution.N034 n r x hx hsum
  rw [sumInt_eq]
  exact h

theorem n045_n046_sharp_hyperplane_annuli_k4_k5 :
    (∀ (n : Nat) (a v : Nat → Int), sumInt n v = 0 → (∃ i, i < n ∧ v i ≠ 0) →
      quadAlongAP n a v 0 + quadAlongAP n a v 3 - quadAlongAP n a v 1 - quadAlongAP n a v 2 =
        4 * sumInt n (fun i => v i * v i) ∧
      ∀ R : Int, ¬ (R ≤ quadAlongAP n a v 0 ∧ quadAlongAP n a v 0 < R + 4 ∧
                    R ≤ quadAlongAP n a v 1 ∧ quadAlongAP n a v 1 < R + 4 ∧
                    R ≤ quadAlongAP n a v 2 ∧ quadAlongAP n a v 2 < R + 4 ∧
                    R ≤ quadAlongAP n a v 3 ∧ quadAlongAP n a v 3 < R + 4)) ∧
    (∀ (n m : Nat), 1 ≤ m → ∀ (a v : Nat → Int), sumInt n v = 0 → (∃ i, i < n ∧ v i ≠ 0) →
      quadAlongAP n a v 0 + quadAlongAP n a v (2 * (m : Int)) - 2 * quadAlongAP n a v (m : Int) =
        2 * ((m : Int) * (m : Int)) * sumInt n (fun i => v i * v i) ∧
      ∀ R : Int, ¬ (R ≤ quadAlongAP n a v 0 ∧ quadAlongAP n a v 0 < R + 2 * ((m : Int) * (m : Int)) ∧
                    R ≤ quadAlongAP n a v (m : Int) ∧ quadAlongAP n a v (m : Int) < R + 2 * ((m : Int) * (m : Int)) ∧
                    R ≤ quadAlongAP n a v (2 * (m : Int)) ∧ quadAlongAP n a v (2 * (m : Int)) < R + 2 * ((m : Int) * (m : Int)))) := by
  refine ⟨?_, ?_⟩
  · intro n a v hsum hne
    rw [sumInt_eq] at hsum
    have ⟨h1, _, h3⟩ := Solution.N045 n a v hsum hne
    simp only [quadAlongAP_eq, sumInt_eq]
    exact ⟨h1, h3⟩
  · intro n m hm a v hsum hne
    rw [sumInt_eq] at hsum
    have ⟨h1, h2⟩ := Solution.N046 n m hm a v hsum hne
    simp only [quadAlongAP_eq, sumInt_eq]
    exact ⟨h1, h2⟩

theorem n053_n055_exact_ceilings_k3_k4_k5 :
    (∀ (N : Nat) (A : Nat → Bool), ¬ hasKAPIn N 3 A → cardOn N A ≤ (N / 19) * 8 + (N % 19)) ∧
    (∀ (N : Nat) (A : Nat → Bool), ¬ hasKAPIn N 4 A → cardOn N A ≤ (N / 16) * 10 + (N % 16)) ∧
    (∀ (N : Nat) (A : Nat → Bool), ¬ hasKAPIn N 5 A → cardOn N A ≤ (N / 22) * 16 + (N % 22)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N A h; rw [cardOn_eq]; exact (Solution.N053 N A h).1
  · intro N A h; rw [cardOn_eq]; exact (Solution.N054 N A h).1
  · intro N A h; rw [cardOn_eq]; exact (Solution.N055 N A h).1

theorem n072_ellenberg_gijswijt_threshold_n4 :
    ∀ n : Nat,
      (sumNat (3 ^ n) (fun x => if 4 * n ≤ 3 * digitSum3 n x then 1 else 0) = trinomM3 n) ∧
      trinomM3 3 = 10 ∧
      (3 * trinomM3 4 = 45 ∧ 45 < 3 ^ 4) := by
  intro n
  have ⟨h1, h2, h3⟩ := Solution.N072 n
  rw [sumNat_eq, trinomM3_eq, trinomM3_eq, trinomM3_eq]
  have hfn : (fun x => if 4 * n ≤ 3 * digitSum3 n x then 1 else 0) =
      (fun x => if 4 * n ≤ 3 * Frontier100.Part08.digitSum3 n x then 1 else 0) :=
    funext fun x => by rw [digitSum3_eq]
  rw [hfn]
  exact ⟨h1, h2, h3⟩

end Frontier100.Palomar
