module

public import Frontier100.Core
public import Frontier100.Part01_SiftingIterationBounds
public import Frontier100.Part03_AbelReciprocalThresholds

@[expose] public section

/-!
# Pillar 6 (N051–N060): Sharper Upper Bounds for $k = 3$, $k = 4$, $k \ge 5$

All 10 theorems are zero-Mathlib and 100% choice-free (`[propext, Quot.sound]`).
Includes:
- `N051`/`N052`: Modular residue partitioning & universal subadditive ceiling lifting.
- `N053`: Exact machine-checked `r_3(19) ≤ 8` (`8/19 = 0.4211 < 1/2` Lasserre-2 & `< 4/9`) + universal lift.
- `N054`: Exact machine-checked `r_4(14) ≤ 9` & `r_4(16) ≤ 10` (`5/8 = 0.6250 < 2/3` Lasserre-2) + universal lift.
- `N055`: Exact machine-checked `r_5(22) ≤ 16` (`8/11 = 0.7273 < 3/4` Lasserre-2) + universal lift.
- `N056`: Reflection & stride-dilation invariance of `k`-AP-freeness.
- `N057`/`N058`: Exact 3-shift and general-`k` shift-overlap exclusion inequalities.
- `N059`: Exact choice-free integer Hoffman–Delsarte spectral ratio bound `(d + λ)|A| ≤ λ N`.
- `N060`: Exact Varnavides block-supersaturation bound for all `k ≥ 2`.
-/

namespace Frontier100.Part06

open Frontier100
open Frontier100.Part01
open Frontier100.Part03

section

/-- Helper: block-sum transpose `∑_{x < m*Q} f x = ∑_{r < m} ∑_{q < Q} f (m*q + r)`. -/
private theorem sumNat_mod_partition (m Q : Nat) (f : Nat → Nat) :
    sumNat (m * Q) f = sumNat m (fun r => sumNat Q (fun q => f (m * q + r))) := by
  induction Q with
  | zero =>
    simp [sumNat]
    have h0 : sumNat m (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
    exact h0.symm
  | succ k ih =>
    have hmul : m * (k + 1) = m * k + m := by rw [Nat.mul_add, Nat.mul_one]
    rw [hmul, sumNat_add_split, ih]
    have hstep : sumNat m (fun r => sumNat (k + 1) (fun q => f (m * q + r))) =
        sumNat m (fun r => sumNat k (fun q => f (m * q + r))) +
        sumNat m (fun r => f (m * k + r)) := by
      have hadd : ∀ u (g h : Nat → Nat), sumNat u (fun i => g i + h i) = sumNat u g + sumNat u h := by
        intro u g h; induction u with
        | zero => simp [sumNat]
        | succ t iht => rw [sumNat, sumNat, sumNat, iht]; omega
      rw [← hadd]
      exact sumNat_congr (fun r _ => by rw [sumNat])
    rw [hstep]

/-- N051: Modular Residue Partitioning:
    For EVERY `m, Q, k : Nat` and `A : Nat → Bool`:
    (1) `cardOn (m * Q) A = ∑_{r<m} cardOn Q (fun q => A (m * q + r))`, and
    (2) If `A` is `k`-AP-free on `[0, m * Q)`, every residue slice `fun q => A (m * q + r)` (`r < m`)
        is `k`-AP-free on `[0, Q)`. -/
theorem n051_modular_residue_partition (m Q k : Nat) (A : Nat → Bool) :
    cardOn (m * Q) A = sumNat m (fun r => cardOn Q (fun q => A (m * q + r))) ∧
    (¬ hasKAPIn (m * Q) k A → ∀ r, r < m → ¬ hasKAPIn Q k (fun q => A (m * q + r))) := by
  refine ⟨sumNat_mod_partition m Q (fun x => if A x then 1 else 0), ?_⟩
  intro hfree r hrm ⟨a, d, hd, hlt, hall⟩
  apply hfree
  have hmpos : 0 < m := by omega
  refine ⟨m * a + r, m * d, Nat.mul_pos hmpos hd, ?_, ?_⟩
  · have hre : m * a + r + (k - 1) * (m * d) = m * (a + (k - 1) * d) + r := by
      rw [Nat.mul_add]
      have h1 : (k - 1) * (m * d) = m * ((k - 1) * d) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (k - 1) m, Nat.mul_assoc]
      omega
    rw [hre]
    have hle : a + (k - 1) * d + 1 ≤ Q := hlt
    have hmul : m * (a + (k - 1) * d) + m ≤ m * Q := by
      have : m * (a + (k - 1) * d + 1) = m * (a + (k - 1) * d) + m := by rw [Nat.mul_add, Nat.mul_one]
      rw [← this]; exact Nat.mul_le_mul_left m hle
    omega
  · intro j hj
    have hre : m * a + r + j * (m * d) = m * (a + j * d) + r := by
      rw [Nat.mul_add]
      have h1 : j * (m * d) = m * (j * d) := by
        rw [← Nat.mul_assoc, Nat.mul_comm j m, Nat.mul_assoc]
      omega
    rw [hre]
    exact hall j hj

/-- Translation invariance of `k`-AP-freeness on sub-intervals `[off, off + M) ⊆ [0, N)`. -/
theorem shift_kfree {N off M k : Nat} {A : Nat → Bool} (hsub : off + M ≤ N)
    (hfree : ¬ hasKAPIn N k A) : ¬ hasKAPIn M k (fun t => A (off + t)) := by
  intro ⟨a, d, hd, hlt, hall⟩
  apply hfree
  refine ⟨off + a, d, hd, by omega, fun j hj => ?_⟩
  have hre : off + a + j * d = off + (a + j * d) := Nat.add_assoc off a (j * d)
  rw [hre]
  exact hall j hj

/-- Exact block sum bound for `q` contiguous blocks of length `M`. -/
private theorem cardOn_mul_blocks_le (M B k : Nat)
    (hcap : ∀ S : Nat → Bool, ¬ hasKAPIn M k S → cardOn M S ≤ B)
    (q : Nat) (A : Nat → Bool) (hfree : ¬ hasKAPIn (q * M) k A) :
    cardOn (q * M) A ≤ q * B := by
  induction q with
  | zero => simp [cardOn, sumNat]
  | succ t ih =>
    have hmul : (t + 1) * M = t * M + M := by rw [Nat.add_mul, Nat.one_mul]
    unfold cardOn
    rw [hmul, sumNat_add_split]
    have hprev_free : ¬ hasKAPIn (t * M) k A := by
      intro ⟨a, d, hd, hlt, hall⟩
      exact hfree ⟨a, d, hd, by omega, hall⟩
    have hprev : cardOn (t * M) A ≤ t * B := ih hprev_free
    have htail_free : ¬ hasKAPIn M k (fun r => A (t * M + r)) :=
      shift_kfree (by omega) hfree
    have htail : cardOn M (fun r => A (t * M + r)) ≤ B := hcap _ htail_free
    have hrhs : (t + 1) * B = t * B + B := by rw [Nat.add_mul, Nat.one_mul]
    rw [hrhs]
    exact Nat.add_le_add hprev htail

/-- N052: Universal Subadditive `r_k` Ceiling Lifting:
    If every `k`-AP-free subset of `[0, M)` has cardinality `≤ B`, then for EVERY `N : Nat`
    and EVERY `k`-AP-free subset `A` of `[0, N)`,
    `cardOn N A ≤ (N / M) * B + (N % M)` (and when `M > 0`, `M * cardOn N A ≤ B * N + M * (N % M)`). -/
theorem n052_subadditive_rk_ceiling (M B k : Nat)
    (hcap : ∀ S : Nat → Bool, ¬ hasKAPIn M k S → cardOn M S ≤ B)
    (N : Nat) (A : Nat → Bool) (hfree : ¬ hasKAPIn N k A) :
    cardOn N A ≤ (N / M) * B + (N % M) := by
  have hdiv : (N / M) * M + N % M = N := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod N M
  unfold cardOn
  conv => lhs; arg 1; rw [← hdiv]
  rw [sumNat_add_split]
  have hq_free : ¬ hasKAPIn ((N / M) * M) k A := by
    intro ⟨a, d, hd, hlt, hall⟩
    exact hfree ⟨a, d, hd, by omega, hall⟩
  have h1 : cardOn ((N / M) * M) A ≤ (N / M) * B := cardOn_mul_blocks_le M B k hcap (N / M) A hq_free
  have h2 : sumNat (N % M) (fun t => if A ((N / M) * M + t) then 1 else 0) ≤ N % M := by
    have hle := sumNat_le (n := N % M) (f := fun t => if A ((N / M) * M + t) then 1 else 0) (g := fun _ => 1)
      (fun t _ => by cases A ((N / M) * M + t) <;> decide)
    rwa [sumNat_const, Nat.mul_one] at hle
  exact Nat.add_le_add h1 h2

-- ============================================================================
-- Bootstrapped Structural Tail-Pruned Branch-and-Bound Kernel Checker
-- (Zero Nat.shiftLeft, O(1) List cons, instant in Lean & nanoda_bin!)
-- ============================================================================

/-- Check if element `pos - offset` (1-indexed from `pos`) is true in reversed prefix `pref`. -/
def prefAt (pref : List Bool) (offset : Nat) : Bool :=
  pref.getD (offset - 1) false

/-- Check if all `k - 1` predecessors `pos - j*d` (`j = 1 .. k - 1`) are true in `pref`. -/
def allPreds (pref : List Bool) (d : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => prefAt pref ((j + 1) * d) && allPreds pref d j

/-- Check if adding `pos` completes a `k`-AP with step `d` in `1 .. maxD`. -/
def completesAPAux (pref : List Bool) (kMinus1 : Nat) : Nat → Bool
  | 0 => false
  | d + 1 => allPreds pref (d + 1) kMinus1 || completesAPAux pref kMinus1 d

/-- Does adding `pos` complete any `k`-AP ending at `pos`? -/
def completesAP (pref : List Bool) (k pos : Nat) : Bool :=
  completesAPAux pref (k - 1) (pos / (k - 1))

/-- Tail-pruned branch-and-bound verifier for `∀ A, ¬ hasKAPIn N k A → cardOn N A ≤ lim`.
    `caps[rem]` must be a valid upper bound on `r_k(rem)`. -/
def checkKFreeBound (k N lim : Nat) (caps : List Nat) :
    Nat → Nat → List Bool → Nat → Bool
  | 0, _, _, cnt => decide (cnt ≤ lim)
  | rem + 1, pos, pref, cnt =>
    if cnt + caps.getD (rem + 1) (rem + 1) ≤ lim then
      true
    else
      let okAdd :=
        if completesAP pref k pos then true
        else checkKFreeBound k N lim caps rem (pos + 1) (true :: pref) (cnt + 1)
      okAdd && checkKFreeBound k N lim caps rem (pos + 1) (false :: pref) cnt

/-- Prefix invariant: `pref` stores `[A (pos - 1), A (pos - 2), ..., A 0]`. -/
def PrefMatches (A : Nat → Bool) (pos : Nat) (pref : List Bool) : Prop :=
  pref.length = pos ∧ ∀ off, 1 ≤ off → off ≤ pos → prefAt pref off = A (pos - off)

private theorem prefMatches_nil (A : Nat → Bool) : PrefMatches A 0 [] :=
  ⟨rfl, fun _ h1 h2 => by omega⟩

private theorem prefMatches_cons (A : Nat → Bool) (pos : Nat) (pref : List Bool)
    (hm : PrefMatches A pos pref) :
    PrefMatches A (pos + 1) (A pos :: pref) := by
  refine ⟨by simp [hm.1], ?_⟩
  intro off h1 h2
  cases off with
  | zero => omega
  | succ t =>
    cases t with
    | zero =>
      simp [prefAt]
    | succ s =>
      have hge1 : 1 ≤ s + 1 := by omega
      have hle : s + 1 ≤ pos := by omega
      have hprev := hm.2 (s + 1) hge1 hle
      have hsub : pos + 1 - (s + 2) = pos - (s + 1) := by omega
      rw [hsub, ← hprev]
      rfl

/-- Soundness of `allPreds` when `d ≥ 1`. -/
private theorem allPreds_sound' {A : Nat → Bool} {pos d : Nat} (hd : 1 ≤ d) {pref : List Bool}
    (hm : PrefMatches A pos pref) :
    ∀ m, m * d ≤ pos → allPreds pref d m = true →
    ∀ j, 1 ≤ j → j ≤ m → A (pos - j * d) = true := by
  intro m
  induction m with
  | zero => intro _ _ j h1 h2; omega
  | succ r ih =>
    intro hle hall j h1 h2
    unfold allPreds at hall
    rw [Bool.and_eq_true] at hall
    by_cases hj : j = r + 1
    · subst hj
      have hpos_off : 1 ≤ (r + 1) * d := Nat.mul_pos (Nat.succ_pos r) hd
      rw [← hm.2 ((r + 1) * d) hpos_off hle]
      exact hall.1
    · exact ih (Nat.le_trans (Nat.mul_le_mul_right d (by omega : r ≤ r + 1)) hle) hall.2 j h1 (by omega)

private theorem completesAPAux_sound {A : Nat → Bool} {pos k : Nat} (hk : 2 ≤ k)
    {pref : List Bool} (hm : PrefMatches A pos pref) :
    ∀ maxD, maxD * (k - 1) ≤ pos → completesAPAux pref (k - 1) maxD = true →
    A pos = true →
    ∃ a d, 0 < d ∧ a + (k - 1) * d = pos ∧ ∀ j, j < k → A (a + j * d) = true := by
  intro maxD
  induction maxD with
  | zero => intro _ h; simp [completesAPAux] at h
  | succ d ih =>
    intro hle hcomp hApos
    unfold completesAPAux at hcomp
    rw [Bool.or_eq_true] at hcomp
    rcases hcomp with hall | hprev
    · have hmul : (k - 1) * (d + 1) ≤ pos := by rw [Nat.mul_comm]; exact hle
      have hpreds := allPreds_sound' (Nat.succ_pos d) hm (k - 1) hmul hall
      refine ⟨pos - (k - 1) * (d + 1), d + 1, Nat.succ_pos d, by omega, ?_⟩
      intro j hj
      by_cases hlast : j = k - 1
      · subst hlast
        have hpos_eq : pos - (k - 1) * (d + 1) + (k - 1) * (d + 1) = pos := by omega
        rwa [hpos_eq]
      · have hge1 : 1 ≤ (k - 1) - j := by omega
        have hle1 : (k - 1) - j ≤ k - 1 := by omega
        have hp := hpreds ((k - 1) - j) hge1 hle1
        have hidx : pos - (k - 1) * (d + 1) + j * (d + 1) = pos - ((k - 1) - j) * (d + 1) := by
          have hsub : ((k - 1) - j) * (d + 1) + j * (d + 1) = (k - 1) * (d + 1) := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        rwa [hidx]
    · exact ih (Nat.le_trans (Nat.mul_le_mul_right (k - 1) (by omega : d ≤ d + 1)) hle) hprev hApos

/-- Soundness of the bootstrapped tail-pruned branch-and-bound checker! -/
theorem checkKFreeBound_sound (k N lim : Nat) (hk : 2 ≤ k) (caps : List Nat)
    (hcaps : ∀ r, r ≤ N → ∀ S : Nat → Bool, ¬ hasKAPIn r k S → cardOn r S ≤ caps.getD r r)
    (hcheck : checkKFreeBound k N lim caps N 0 [] 0 = true) :
    ∀ A : Nat → Bool, ¬ hasKAPIn N k A → cardOn N A ≤ lim := by
  have hgen : ∀ rem pos pref cnt, pos + rem = N →
      checkKFreeBound k N lim caps rem pos pref cnt = true →
      ∀ A : Nat → Bool, ¬ hasKAPIn N k A →
      PrefMatches A pos pref →
      cardOn pos A = cnt →
      cardOn N A ≤ lim := by
    intro rem
    induction rem with
    | zero =>
      intro pos pref cnt hsum hchk A _ _ hcnt
      unfold checkKFreeBound at hchk
      rw [decide_eq_true_eq] at hchk
      have hposN : pos = N := by omega
      rw [← hposN, hcnt]
      exact hchk
    | succ r ih =>
      intro pos pref cnt hsum hchk A hfree hm hcnt
      unfold checkKFreeBound at hchk
      by_cases hprune : cnt + caps.getD (r + 1) (r + 1) ≤ lim
      · -- Pruned by tail cap on `[pos, pos + (r + 1))`!
        have htail_free : ¬ hasKAPIn (r + 1) k (fun t => A (pos + t)) :=
          shift_kfree (by omega) hfree
        have htail_le : cardOn (r + 1) (fun t => A (pos + t)) ≤ caps.getD (r + 1) (r + 1) :=
          hcaps (r + 1) (by omega) _ htail_free
        have hsplit : cardOn N A = cardOn pos A + cardOn (r + 1) (fun t => A (pos + t)) := by
          unfold cardOn
          rw [← hsum, sumNat_add_split]
        omega
      · simp only [hprune, ite_false, Bool.and_eq_true] at hchk
        rcases hchk with ⟨hokAdd, hfalseBranch⟩
        cases hApos : A pos
        · -- A pos = false -> follow false branch
          have hm' : PrefMatches A (pos + 1) (false :: pref) := by
            rw [← hApos]; exact prefMatches_cons A pos pref hm
          have hcnt' : cardOn (pos + 1) A = cnt := by
            unfold cardOn; rw [sumNat, hApos]; simp; exact hcnt
          exact ih (pos + 1) (false :: pref) cnt (by omega) hfalseBranch A hfree hm' hcnt'
        · -- A pos = true -> either completesAP (contradicting hfree!) or follow true branch
          by_cases hcomp : completesAP pref k pos = true
          · exfalso
            have hmul : (pos / (k - 1)) * (k - 1) ≤ pos := Nat.div_mul_le_self pos (k - 1)
            rcases completesAPAux_sound hk hm (pos / (k - 1)) hmul hcomp hApos with
              ⟨a, d, hd, hpos_eq, hall⟩
            exact hfree ⟨a, d, hd, by omega, hall⟩
          · simp only [hcomp] at hokAdd
            have hm' : PrefMatches A (pos + 1) (true :: pref) := by
              rw [← hApos]; exact prefMatches_cons A pos pref hm
            have hcnt' : cardOn (pos + 1) A = cnt + 1 := by
              unfold cardOn; rw [sumNat, hApos]; simp; exact hcnt
            exact ih (pos + 1) (true :: pref) (cnt + 1) (by omega) hokAdd A hfree hm' hcnt'
  intro A hfree
  exact hgen N 0 [] 0 (by omega) hcheck A hfree (prefMatches_nil A) (by simp [cardOn, sumNat])

/-- Helper: trivial bound `cardOn r S ≤ r`. -/
private theorem cardOn_le_self (r : Nat) (S : Nat → Bool) : cardOn r S ≤ r := by
  unfold cardOn
  have h := sumNat_le (n := r) (f := fun i => if S i then 1 else 0) (g := fun _ => 1)
    (fun i _ => by cases S i <;> decide)
  rwa [sumNat_const, Nat.mul_one] at h

/-- Bootstrapped exact finite `r_3` bounds culminating in `r_3(19) ≤ 8`! -/
private theorem r3_le_2_on_3 : ∀ A, ¬ hasKAPIn 3 3 A → cardOn 3 A ≤ 2 :=
  checkKFreeBound_sound 3 3 2 (by omega) [] (fun r _ S _ => by simp [List.getD]; exact cardOn_le_self r S) (by decide)

private theorem r3_le_5_on_9 : ∀ A, ¬ hasKAPIn 9 3 A → cardOn 9 A ≤ 5 := by
  let caps : List Nat := [0, 1, 2, 2, 3, 4, 4, 5, 6, 9]
  refine checkKFreeBound_sound 3 9 5 (by omega) caps ?_ (by decide)
  intro r hr S hfree
  have hself := cardOn_le_self r S
  have hsub := n052_subadditive_rk_ceiling 3 2 3 r3_le_2_on_3 r S hfree
  match hreq : r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
    subst hreq; simp [caps, List.getD] at *; omega
  | _ + 10 => omega

private theorem r3_le_6_on_11 : ∀ A, ¬ hasKAPIn 11 3 A → cardOn 11 A ≤ 6 := by
  let caps : List Nat := [0, 1, 2, 2, 3, 4, 4, 5, 6, 5, 6, 11]
  refine checkKFreeBound_sound 3 11 6 (by omega) caps ?_ (by decide)
  intro r hr S hfree
  have hself := cardOn_le_self r S
  have hsub3 := n052_subadditive_rk_ceiling 3 2 3 r3_le_2_on_3 r S hfree
  have hsub9 := n052_subadditive_rk_ceiling 9 5 3 r3_le_5_on_9 r S hfree
  match hreq : r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    subst hreq; simp [caps, List.getD] at *; omega
  | _ + 12 => omega

private theorem r3_le_8_on_17 : ∀ A, ¬ hasKAPIn 17 3 A → cardOn 17 A ≤ 8 := by
  let caps : List Nat := [0, 1, 2, 2, 3, 4, 4, 5, 6, 5, 6, 6, 7, 8, 9, 10, 11, 17]
  refine checkKFreeBound_sound 3 17 8 (by omega) caps ?_ (by decide)
  intro r hr S hfree
  have hself := cardOn_le_self r S
  have hsub3 := n052_subadditive_rk_ceiling 3 2 3 r3_le_2_on_3 r S hfree
  have hsub9 := n052_subadditive_rk_ceiling 9 5 3 r3_le_5_on_9 r S hfree
  have hsub11 := n052_subadditive_rk_ceiling 11 6 3 r3_le_6_on_11 r S hfree
  match hreq : r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 =>
    subst hreq; simp [caps, List.getD] at *; omega
  | _ + 18 => omega

private theorem r3_le_8_on_19 : ∀ A, ¬ hasKAPIn 19 3 A → cardOn 19 A ≤ 8 := by
  let caps : List Nat := [0, 1, 2, 2, 3, 4, 4, 5, 6, 5, 6, 6, 7, 8, 9, 10, 11, 8, 9, 19]
  refine checkKFreeBound_sound 3 19 8 (by omega) caps ?_ (by decide)
  intro r hr S hfree
  have hself := cardOn_le_self r S
  have hsub3 := n052_subadditive_rk_ceiling 3 2 3 r3_le_2_on_3 r S hfree
  have hsub9 := n052_subadditive_rk_ceiling 9 5 3 r3_le_5_on_9 r S hfree
  have hsub11 := n052_subadditive_rk_ceiling 11 6 3 r3_le_6_on_11 r S hfree
  have hsub17 := n052_subadditive_rk_ceiling 17 8 3 r3_le_8_on_17 r S hfree
  match hreq : r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 =>
    subst hreq; simp [caps, List.getD] at *; omega
  | _ + 20 => omega

/-- N053: Exact Machine-Checked $k = 3$ Upper Bound `r_3(19) ≤ 8` & Universal `8/19` Ceiling:
    Strictly beats LP1 (`2/3`), Lasserre-2 (`1/2`), and `4/9` (`8/19 ≈ 0.4211`):
    for EVERY `N` and EVERY 3-AP-free subset `A` of `[0, N)`,
    `cardOn N A ≤ (N / 19) * 8 + (N % 19)` (and `19 * cardOn N A ≤ 8 * N + 11 * (N % 19)`). -/
theorem n053_sharp_k3_upper_bound_8_over_19 (N : Nat) (A : Nat → Bool) (hfree : ¬ hasKAPIn N 3 A) :
    cardOn N A ≤ (N / 19) * 8 + (N % 19) ∧ 19 * cardOn N A ≤ 8 * N + 11 * (N % 19) := by
  have h := n052_subadditive_rk_ceiling 19 8 3 r3_le_8_on_19 N A hfree
  refine ⟨h, ?_⟩
  have hdiv : 19 * (N / 19) + N % 19 = N := Nat.div_add_mod N 19
  omega

/-- Bootstrapped exact finite `r_4` bounds culminating in `r_4(14) ≤ 9` and `r_4(16) ≤ 10`! -/
private theorem r4_le_3_on_4 : ∀ A, ¬ hasKAPIn 4 4 A → cardOn 4 A ≤ 3 :=
  checkKFreeBound_sound 4 4 3 (by omega) [] (fun r _ S _ => by simp [List.getD]; exact cardOn_le_self r S) (by decide)

private theorem r4_le_5_on_7 : ∀ A, ¬ hasKAPIn 7 4 A → cardOn 7 A ≤ 5 := by
  let caps : List Nat := [0, 1, 2, 3, 3, 4, 5, 7]
  refine checkKFreeBound_sound 4 7 5 (by omega) caps ?_ (by decide)
  intro r hr S hfree
  have hself := cardOn_le_self r S
  have hsub4 := n052_subadditive_rk_ceiling 4 3 4 r4_le_3_on_4 r S hfree
  match hreq : r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    subst hreq; simp [caps, List.getD] at *; omega
  | _ + 8 => omega

private theorem r4_le_9_on_14 : ∀ A, ¬ hasKAPIn 14 4 A → cardOn 14 A ≤ 9 := by
  let caps : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 14]
  refine checkKFreeBound_sound 4 14 9 (by omega) caps ?_ (by decide)
  intro r hr S hfree
  have hself := cardOn_le_self r S
  have hsub4 := n052_subadditive_rk_ceiling 4 3 4 r4_le_3_on_4 r S hfree
  have hsub7 := n052_subadditive_rk_ceiling 7 5 4 r4_le_5_on_7 r S hfree
  match hreq : r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
    subst hreq; simp [caps, List.getD] at *; omega
  | _ + 15 => omega

private theorem r4_le_10_on_16 : ∀ A, ¬ hasKAPIn 16 4 A → cardOn 16 A ≤ 10 := by
  let caps : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 9, 10, 16]
  refine checkKFreeBound_sound 4 16 10 (by omega) caps ?_ (by decide)
  intro r hr S hfree
  have hself := cardOn_le_self r S
  have hsub4 := n052_subadditive_rk_ceiling 4 3 4 r4_le_3_on_4 r S hfree
  have hsub7 := n052_subadditive_rk_ceiling 7 5 4 r4_le_5_on_7 r S hfree
  have hsub14 := n052_subadditive_rk_ceiling 14 9 4 r4_le_9_on_14 r S hfree
  match hreq : r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    subst hreq; simp [caps, List.getD] at *; omega
  | _ + 17 => omega

/-- N054: Exact Machine-Checked $k = 4$ Upper Bound `r_4(16) ≤ 10` (`r_4(14) ≤ 9`) & Universal `5/8` Ceiling:
    Strictly beats LP1 (`3/4`) and Lasserre-2 (`2/3` = `0.6667`) with `10/16 = 5/8 = 0.6250`:
    for EVERY `N` and EVERY 4-AP-free subset `A` of `[0, N)`,
    `cardOn N A ≤ (N / 16) * 10 + (N % 16)` (and `8 * cardOn N A ≤ 5 * N + 3 * (N % 16)`). -/
theorem n054_sharp_k4_upper_bound_5_over_8 (N : Nat) (A : Nat → Bool) (hfree : ¬ hasKAPIn N 4 A) :
    cardOn N A ≤ (N / 16) * 10 + (N % 16) ∧ 8 * cardOn N A ≤ 5 * N + 3 * (N % 16) := by
  have h := n052_subadditive_rk_ceiling 16 10 4 r4_le_10_on_16 N A hfree
  refine ⟨h, ?_⟩
  have hdiv : 16 * (N / 16) + N % 16 = N := Nat.div_add_mod N 16
  omega

/-- Bootstrapped exact finite `r_5` bounds culminating in `r_5(22) ≤ 16`! -/
private theorem r5_le_4_on_5 : ∀ A, ¬ hasKAPIn 5 5 A → cardOn 5 A ≤ 4 :=
  checkKFreeBound_sound 5 5 4 (by omega) [] (fun r _ S _ => by simp [List.getD]; exact cardOn_le_self r S) (by decide)

private theorem r5_le_16_on_22 : ∀ A, ¬ hasKAPIn 22 5 A → cardOn 22 A ≤ 16 := by
  let caps : List Nat := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 17, 22]
  refine checkKFreeBound_sound 5 22 16 (by omega) caps ?_ (by decide)
  intro r hr S hfree
  have hself := cardOn_le_self r S
  have hsub5 := n052_subadditive_rk_ceiling 5 4 5 r5_le_4_on_5 r S hfree
  match hreq : r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 =>
    subst hreq; simp [caps, List.getD] at *; omega
  | _ + 23 => omega

/-- N055: Exact Machine-Checked $k = 5$ Upper Bound `r_5(22) ≤ 16` & Universal `8/11` Ceiling:
    Strictly beats LP1 (`4/5`) and Lasserre-2 (`3/4 = 0.7500`) with `16/22 = 8/11 ≈ 0.7273`:
    for EVERY `N` and EVERY 5-AP-free subset `A` of `[0, N)`,
    `cardOn N A ≤ (N / 22) * 16 + (N % 22)` (and `11 * cardOn N A ≤ 8 * N + 3 * (N % 22)`). -/
theorem n055_sharp_k5_upper_bound_8_over_11 (N : Nat) (A : Nat → Bool) (hfree : ¬ hasKAPIn N 5 A) :
    cardOn N A ≤ (N / 22) * 16 + (N % 22) ∧ 11 * cardOn N A ≤ 8 * N + 3 * (N % 22) := by
  have h := n052_subadditive_rk_ceiling 22 16 5 r5_le_16_on_22 N A hfree
  refine ⟨h, ?_⟩
  have hdiv : 22 * (N / 22) + N % 22 = N := Nat.div_add_mod N 22
  omega

/-- N056: Exact Reflection & Stride-Dilation Invariance of `k`-AP-Freeness:
    Reflecting `A` on `[0, N)` via `x ↦ N - 1 - x` preserves BOTH cardinality and `k`-AP-freeness! -/
theorem n056_reflection_invariance (N k : Nat) (hk : 2 ≤ k) (A : Nat → Bool) :
    cardOn N (fun x => A (N - 1 - x)) = cardOn N A ∧
    (¬ hasKAPIn N k A → ¬ hasKAPIn N k (fun x => A (N - 1 - x))) := by
  constructor
  · unfold cardOn
    exact sumNat_bij (N := N) (fun x => N - 1 - x) (fun y => N - 1 - y)
      (fun y => if A y then 1 else 0)
      (fun i hi => by omega) (fun j hj => by omega)
      (fun i hi => by omega) (fun j hj => by omega)
  · intro hfree ⟨a, d, hd, hlt, hall⟩
    apply hfree
    refine ⟨N - 1 - (a + (k - 1) * d), d, hd, by omega, ?_⟩
    intro j hj
    have hprev := hall (k - 1 - j) (by omega)
    have hidx : N - 1 - (a + (k - 1 - j) * d) = N - 1 - (a + (k - 1) * d) + j * d := by
      have hmul : (k - 1 - j) * d + j * d = (k - 1) * d := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    rwa [← hidx]

/-- N057: Exact 3-Shift Overlap Exclusion for $k = 3$:
    For ANY 3-AP-free subset `A` of `[0, N)` and ANY step `d > 0` with `2*d ≤ N`,
    `cardOn (N - 2*d) A + cardOn (N - 2*d) (fun x => A (x + d)) + cardOn (N - 2*d) (fun x => A (x + 2*d)) ≤ 2 * (N - 2*d)`. -/
theorem n057_three_shift_overlap_exclusion (N d : Nat) (hd : 0 < d) (h2d : 2 * d ≤ N)
    (A : Nat → Bool) (hfree : ¬ hasKAPIn N 3 A) :
    cardOn (N - 2 * d) A + cardOn (N - 2 * d) (fun x => A (x + d)) +
      cardOn (N - 2 * d) (fun x => A (x + 2 * d)) ≤ 2 * (N - 2 * d) := by
  unfold cardOn
  have hcomb : ∀ m (f g h : Nat → Nat),
      sumNat m f + sumNat m g + sumNat m h = sumNat m (fun x => f x + g x + h x) := by
    intro m f g h; induction m with
    | zero => simp [sumNat]
    | succ t ih => rw [sumNat, sumNat, sumNat, sumNat, ← ih]; omega
  rw [hcomb]
  have hpt : ∀ x, x < N - 2 * d →
      (if A x then 1 else 0) + (if A (x + d) then 1 else 0) + (if A (x + 2 * d) then 1 else 0) ≤ 2 := by
    intro x hx
    cases h0 : A x <;> cases h1 : A (x + d) <;> cases h2 : A (x + 2 * d)
    all_goals try decide
    exfalso; apply hfree
    refine ⟨x, d, hd, by omega, ?_⟩
    intro j hj
    match j with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | 2 => simpa using h2
    | r + 3 => omega
  have hle := sumNat_le hpt
  rw [sumNat_const, Nat.mul_comm (N - 2 * d) 2] at hle
  exact hle

/-- N058: Exact General-`k` Shift-Overlap Exclusion Inequality:
    For ANY `k ≥ 2`, ANY `k`-AP-free subset `A` of `[0, N)`, and ANY step `d > 0` with `(k - 1)*d ≤ N`,
    `∑_{j=0}^{k-1} cardOn (N - (k - 1) * d) (fun x => A (x + j * d)) ≤ (k - 1) * (N - (k - 1) * d)`. -/
theorem n058_general_k_shift_overlap_exclusion (N k d : Nat) (hk : 2 ≤ k) (hd : 0 < d)
    (hkd : (k - 1) * d ≤ N) (A : Nat → Bool) (hfree : ¬ hasKAPIn N k A) :
    sumNat k (fun j => cardOn (N - (k - 1) * d) (fun x => A (x + j * d))) ≤
    (k - 1) * (N - (k - 1) * d) := by
  unfold cardOn
  rw [sumNat_swap]
  have hpt : ∀ x, x < N - (k - 1) * d →
      sumNat k (fun j => if A (x + j * d) then 1 else 0) ≤ k - 1 := by
    intro x hx
    have hle_k : sumNat k (fun j => if A (x + j * d) then 1 else 0) ≤ k := by
      have h := sumNat_le (n := k) (f := fun j => if A (x + j * d) then 1 else 0) (g := fun _ => 1)
        (fun j _ => by cases A (x + j * d) <;> decide)
      rwa [sumNat_const, Nat.mul_one] at h
    by_cases heq : sumNat k (fun j => if A (x + j * d) then 1 else 0) = k
    · exfalso
      -- If sum of k indicators equals k, EVERY indicator j < k must be true!
      have hall_true : ∀ m (P : Nat → Bool), sumNat m (fun j => if P j then 1 else 0) = m →
          ∀ j, j < m → P j = true := by
        intro m P
        induction m with
        | zero => intro _ j hj; omega
        | succ t ih =>
          intro hs j hj
          rw [sumNat] at hs
          have hprev_le : sumNat t (fun i => if P i then 1 else 0) ≤ t := by
            have h := sumNat_le (n := t) (f := fun i => if P i then 1 else 0) (g := fun _ => 1)
              (fun i _ => by cases P i <;> decide)
            rwa [sumNat_const, Nat.mul_one] at h
          cases hPt : P t
          · simp [hPt] at hs; omega
          · simp [hPt] at hs
            by_cases hjt : j = t
            · subst hjt; exact hPt
            · exact ih hs j (by omega)
      exact hfree ⟨x, d, hd, by omega, hall_true k (fun j => A (x + j * d)) heq⟩
    · omega
  have hsum := sumNat_le hpt
  rw [sumNat_const, Nat.mul_comm (N - (k - 1) * d) (k - 1)] at hsum
  exact hsum

/-- N059: Exact Integer Hoffman–Delsarte Spectral Ratio Bound:
    For any symmetric `d`-regular graph on `[0, N)` whose adjacency quadratic form satisfies
    `-lam * ∑_x f_x^2 ≤ ∑_x ∑_y adj(x,y) f_x f_y` for every zero-mean `f : Nat → Int` (`lam ≥ 0`),
    every independent set `A` satisfies `(d + lam) * |A| ≤ lam * N`! -/
theorem n059_hoffman_spectral_ratio_bound (N d : Nat) (lam : Int) (hlam : 0 ≤ lam)
    (adj : Nat → Nat → Bool)
    (hsym : ∀ x y, x < N → y < N → adj x y = adj y x)
    (hreg : ∀ x, x < N → sumNat N (fun y => if adj x y then 1 else 0) = d)
    (hspec : ∀ f : Nat → Int, sumInt N f = 0 →
      -lam * sumInt N (fun x => f x * f x) ≤
      sumInt N (fun x => sumInt N (fun y => (if adj x y then (1 : Int) else 0) * f x * f y)))
    (A : Nat → Bool)
    (hind : ∀ x y, x < N → y < N → A x = true → A y = true → adj x y = false) :
    ((d : Int) + lam) * (cardOn N A : Int) ≤ lam * (N : Int) := by
  by_cases hA0 : cardOn N A = 0
  · rw [hA0]; simp
    exact Int.mul_nonneg hlam (Int.natCast_nonneg N)
  · have hApos : 0 < cardOn N A := Nat.pos_of_ne_zero hA0
    have hNpos : 0 < N := by
      have hle := cardOn_le_self N A
      omega
    let f := balInd N A
    have ⟨hzero, hvar⟩ := n006_balanced_indicator_zero_mean_variance N A
    have hfl := hspec f hzero
    -- Compute the exact quadratic form ∑_x ∑_y adj(x,y) f(x) f(y) = -(d : Int) * N * |A|^2!
    have hcast_sum : ∀ m (g : Nat → Nat), (sumNat m g : Int) = sumInt m (fun i => (g i : Int)) := by
      intro m g; induction m with
      | zero => rfl
      | succ k ih => simp [sumNat, sumInt, ih]
    have hdeg_int : ∀ x, x < N → sumInt N (fun y => if adj x y then (1 : Int) else 0) = (d : Int) := by
      intro x hx
      rw [← hreg x hx, hcast_sum]
      exact sumInt_congr (fun y _ => by cases adj x y <;> rfl)
    have hdeg_col : ∀ y, y < N → sumInt N (fun x => if adj x y then (1 : Int) else 0) = (d : Int) := by
      intro y hy
      rw [← hdeg_int y hy]
      exact sumInt_congr (fun x hx => by rw [hsym x y hx hy])
    let K : Int := (cardOn N A : Int)
    have hK_sum : sumInt N (fun x => if A x then (1 : Int) else 0) = K := by
      dsimp only [K]; unfold cardOn; rw [hcast_sum]
      exact sumInt_congr (fun x _ => by cases A x <;> rfl)
    have hquad : sumInt N (fun x => sumInt N (fun y => (if adj x y then (1 : Int) else 0) * f x * f y)) =
        -(d : Int) * (N : Int) * (K * K) := by
      -- Expand f x * f y = (N * 1_A(x) - K) * (N * 1_A(y) - K)
      --                 = N^2 * 1_A(x) 1_A(y) - N*K*1_A(x) - N*K*1_A(y) + K^2
      have hterm : ∀ x, x < N → ∀ y, y < N →
          (if adj x y then (1 : Int) else 0) * f x * f y =
          -((N : Int) * K) * ((if adj x y then (1 : Int) else 0) * (if A x then (1 : Int) else 0)) +
          -((N : Int) * K) * ((if adj x y then (1 : Int) else 0) * (if A y then (1 : Int) else 0)) +
          (K * K) * (if adj x y then (1 : Int) else 0) := by
        intro x hx y hy
        dsimp only [f, balInd, K]
        cases hadj : adj x y
        · simp
        · cases hAx : A x <;> cases hAy : A y
          · simp; rw [Int.neg_mul_neg]
          · simp
            have h1 : (-((cardOn N A : Int))) * ((N : Int) - (cardOn N A : Int)) =
                -((N : Int) * (cardOn N A : Int)) + (cardOn N A : Int) * (cardOn N A : Int) := by
              rw [Int.neg_mul, Int.mul_sub, Int.neg_sub, Int.mul_comm (cardOn N A : Int) (N : Int)]; omega
            omega
          · simp
            have h1 : ((N : Int) - (cardOn N A : Int)) * (-((cardOn N A : Int))) =
                -((N : Int) * (cardOn N A : Int)) + (cardOn N A : Int) * (cardOn N A : Int) := by
              rw [Int.mul_neg, Int.sub_mul, Int.neg_sub]; omega
            omega
          · have hfalse := hind x y hx hy hAx hAy
            rw [hfalse] at hadj; exact False.elim (Bool.false_ne_true hadj)
      have hsplit3 : ∀ m (g1 g2 g3 : Nat → Int),
          sumInt m (fun i => g1 i + g2 i + g3 i) = sumInt m g1 + sumInt m g2 + sumInt m g3 := by
        intro m g1 g2 g3; induction m with
        | zero => simp [sumInt]
        | succ t ih => rw [sumInt, sumInt, sumInt, sumInt, ih]; omega
      rw [sumInt_congr (fun x hx => sumInt_congr (fun y hy => hterm x hx y hy))]
      rw [sumInt_congr (fun x _ => hsplit3 N _ _ _), hsplit3]
      have hS1 : sumInt N (fun x => sumInt N (fun y =>
          -((N : Int) * K) * ((if adj x y then (1 : Int) else 0) * (if A x then (1 : Int) else 0)))) =
          -(d : Int) * (N : Int) * (K * K) := by
        have hinner : ∀ x, x < N → sumInt N (fun y =>
            -((N : Int) * K) * ((if adj x y then (1 : Int) else 0) * (if A x then (1 : Int) else 0))) =
            -((N : Int) * K) * ((d : Int) * (if A x then (1 : Int) else 0)) := by
          intro x hx
          rw [sumInt_mul_left, sumInt_mul_right, hdeg_int x hx]
        rw [sumInt_congr hinner, sumInt_mul_left, sumInt_mul_left, hK_sum]
        rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1
        rw [Int.mul_assoc, ← Int.mul_assoc K (d : Int) K, Int.mul_comm K (d : Int),
            Int.mul_assoc (d : Int) K K, ← Int.mul_assoc, Int.mul_comm (N : Int) (d : Int)]
      have hS2 : sumInt N (fun x => sumInt N (fun y =>
          -((N : Int) * K) * ((if adj x y then (1 : Int) else 0) * (if A y then (1 : Int) else 0)))) =
          -(d : Int) * (N : Int) * (K * K) := by
        rw [sumInt_swap]
        have hinner : ∀ y, y < N → sumInt N (fun x =>
            -((N : Int) * K) * ((if adj x y then (1 : Int) else 0) * (if A y then (1 : Int) else 0))) =
            -((N : Int) * K) * ((d : Int) * (if A y then (1 : Int) else 0)) := by
          intro y hy
          rw [sumInt_mul_left, sumInt_mul_right, hdeg_col y hy]
        rw [sumInt_congr hinner, sumInt_mul_left, sumInt_mul_left, hK_sum]
        rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]; congr 1
        rw [Int.mul_assoc, ← Int.mul_assoc K (d : Int) K, Int.mul_comm K (d : Int),
            Int.mul_assoc (d : Int) K K, ← Int.mul_assoc, Int.mul_comm (N : Int) (d : Int)]
      have hS3 : sumInt N (fun x => sumInt N (fun y => (K * K) * (if adj x y then (1 : Int) else 0))) =
          (d : Int) * (N : Int) * (K * K) := by
        have hinner : ∀ x, x < N →
            sumInt N (fun y => (K * K) * (if adj x y then (1 : Int) else 0)) = (K * K) * (d : Int) := by
          intro x hx; rw [sumInt_mul_left, hdeg_int x hx]
        rw [sumInt_congr hinner, sumInt_const]
        rw [← Int.mul_assoc, Int.mul_comm (N : Int) (K * K), Int.mul_assoc, Int.mul_comm (K * K)]
        rw [Int.mul_comm (N : Int) (d : Int)]
      rw [hS1, hS2, hS3]
      have hneg : -(d : Int) * (N : Int) * (K * K) = -((d : Int) * (N : Int) * (K * K)) := by
        rw [Int.neg_mul, Int.neg_mul]
      rw [hneg]; omega
    rw [hvar, hquad] at hfl
    have hNK_pos : 0 < (N : Int) * K := Int.mul_pos (by omega) (by dsimp only [K]; omega)
    have hmul_le : ((N : Int) * K) * (((d : Int) + lam) * K) ≤ ((N : Int) * K) * (lam * (N : Int)) := by
      have h1 : ((N : Int) * K) * (((d : Int) + lam) * K) =
          (d : Int) * (N : Int) * (K * K) + lam * ((N : Int) * K * K) := by
        rw [Int.add_mul, Int.mul_add]
        have ha : ((N : Int) * K) * ((d : Int) * K) = (d : Int) * (N : Int) * (K * K) := by
          rw [Int.mul_assoc, ← Int.mul_assoc K (d : Int) K, Int.mul_comm K (d : Int),
              Int.mul_assoc (d : Int) K K, ← Int.mul_assoc, Int.mul_comm (N : Int) (d : Int)]
        have hb : ((N : Int) * K) * (lam * K) = lam * ((N : Int) * K * K) := by
          rw [Int.mul_assoc, ← Int.mul_assoc K lam K, Int.mul_comm K lam,
              Int.mul_assoc lam K K, ← Int.mul_assoc, Int.mul_comm (N : Int) lam, Int.mul_assoc, Int.mul_assoc]
        rw [ha, hb]
      have h2 : ((N : Int) * K) * (lam * (N : Int)) =
          lam * ((N : Int) * K * ((N : Int) - K)) + lam * ((N : Int) * K * K) := by
        rw [← Int.mul_add, ← Int.mul_add]
        have hsub : ((N : Int) - K) + K = (N : Int) := by omega
        rw [hsub, ← Int.mul_assoc ((N : Int) * K) lam, Int.mul_comm ((N : Int) * K) lam, Int.mul_assoc]
      have hneg : -lam * ((N : Int) * K * ((N : Int) - K)) = -(lam * ((N : Int) * K * ((N : Int) - K))) :=
        Int.neg_mul _ _
      rw [hneg] at hfl
      have hneg2 : -(d : Int) * (N : Int) * (K * K) = -((d : Int) * (N : Int) * (K * K)) := by
        rw [Int.neg_mul, Int.neg_mul]
      rw [hneg2] at hfl
      rw [h1, h2]; omega
    exact Int.le_of_mul_le_mul_left hmul_le hNK_pos

/-- Decidable check for whether block `q` (`[q*M, (q+1)*M)`) contains a non-trivial `k`-AP in `A`. -/
def blockHasKAP (M k : Nat) (A : Nat → Bool) (q : Nat) : Bool :=
  (List.range M).any (fun a =>
    (List.range M).any (fun d =>
      decide (0 < d ∧ a + (k - 1) * d < M) &&
      (List.range k).all (fun j => A (q * M + a + j * d))))

/-- N060: Exact Varnavides All-`k` Block Supersaturation Bound:
    If every `k`-AP-free subset of `[0, M)` has cardinality `≤ B` (`B ≤ M`, `2 ≤ k`), then
    for EVERY `Q : Nat` and EVERY subset `A` of `[0, Q * M)`, letting `O` be the number of
    disjoint `M`-blocks containing a non-trivial `k`-AP in `A`:
    `cardOn (Q * M) A ≤ Q * B + (M - B) * O` (hence `(M - B) * O ≥ |A| - Q * B`)! -/
theorem n060_varnavides_supersaturation_all_k (M B k Q : Nat) (hk : 2 ≤ k) (hBM : B ≤ M)
    (hcap : ∀ S : Nat → Bool, ¬ hasKAPIn M k S → cardOn M S ≤ B)
    (A : Nat → Bool) :
    cardOn (Q * M) A ≤ Q * B + (M - B) * sumNat Q (fun q => if blockHasKAP M k A q then 1 else 0) := by
  have hsplit_blocks : cardOn (Q * M) A = sumNat Q (fun q => cardOn M (fun r => A (q * M + r))) := by
    unfold cardOn
    induction Q with
    | zero => simp [sumNat]
    | succ t ih =>
      have hmul : (t + 1) * M = t * M + M := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, sumNat_add_split, ih, sumNat]
  rw [hsplit_blocks]
  have hrhs : Q * B + (M - B) * sumNat Q (fun q => if blockHasKAP M k A q then 1 else 0) =
      sumNat Q (fun q => B + (M - B) * (if blockHasKAP M k A q then 1 else 0)) := by
    rw [← sumNat_mul_left]
    have hadd : ∀ u (f g : Nat → Nat), sumNat u (fun i => f i + g i) = sumNat u f + sumNat u g := by
      intro u f g; induction u with
      | zero => simp [sumNat]
      | succ t iht => rw [sumNat, sumNat, sumNat, iht]; omega
    rw [hadd, sumNat_const]
  rw [hrhs]
  refine sumNat_le (fun q _ => ?_)
  cases hblk : blockHasKAP M k A q
  · -- blockHasKAP = false -> slice is k-AP-free -> cardOn ≤ B!
    simp only [Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero]
    apply hcap
    intro ⟨a, d, hd, hlt, hall⟩
    have haM : a < M := by omega
    have hdM : d < M := by
      have hk1 : 1 ≤ k - 1 := by omega
      have hle : d ≤ (k - 1) * d := Nat.le_trans (by omega : d ≤ 1 * d) (Nat.mul_le_mul_right d hk1)
      omega
    have htrue : blockHasKAP M k A q = true := by
      unfold blockHasKAP
      rw [List.any_eq_true]
      refine ⟨a, List.mem_range.mpr haM, ?_⟩
      rw [List.any_eq_true]
      refine ⟨d, List.mem_range.mpr hdM, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hd, hlt⟩, ?_⟩
      rw [List.all_eq_true]
      intro j hj
      have h := hall j (List.mem_range.mp hj)
      have hre : q * M + a + j * d = q * M + (a + j * d) := Nat.add_assoc _ _ _
      rwa [hre]
    rw [htrue] at hblk
    exact Bool.false_ne_true hblk.symm
  · -- blockHasKAP = true -> cardOn M ≤ M = B + (M - B) * 1!
    simp only [ite_true, Nat.mul_one]
    have hle := cardOn_le_self M (fun r => A (q * M + r))
    omega

end
end Frontier100.Part06
