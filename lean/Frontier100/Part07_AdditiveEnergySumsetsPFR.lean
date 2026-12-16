module

public import Frontier100.Core
public import Frontier100.Part03_AbelReciprocalThresholds

@[expose] public section

/-!
# Pillar 7 (N061–N070): Additive Energy, Ruzsa Triangle & PFR / Entropy Fibring

All 10 theorems are zero-Mathlib and 100% choice-free (`[propext, Quot.sound]`).
Includes:
- `N061`: Choice-free Ruzsa Triangle Inequality `|B| · |A - C| ≤ |A - B| · |B - C|`.
- `N062`: Exact sum-vs-difference additive energy identity `E_+(A) = E_-(A)`.
- `N063`: Exact off-zero difference energy floor `(|A|^2 - |A|)^2 ≤ (|A - A| - 1)(E(A) - |A|^2)`.
- `N064`: Exact 3-AP-free restricted sumset disjointness `|A + A| = |A| + |A \hat{+} A|` + off-diagonal energy floor.
- `N065`: Exact third-moment energy floor `|A|^6 ≤ |A + A|^2 · E_3(A)`.
- `N066`: Exact cross-energy Cauchy–Schwarz `E(A, B)^2 ≤ E(A) · E(B)`.
- `N067`: Exact discrete Rényi-2 collision / fiber projection inequality `|A|^2 ≤ |π(A)| · E_fib(A)`.
- `N068`: Exact modular fibring energy concentration `|A|^4 ≤ m · E_{mod m}(A)`.
- `N069`: Exact 4-AP-free paired-difference repulsion bound.
- `N070`: Exact combined sumset–difference–energy uncertainty inequality for 3-AP-free sets.
-/

namespace Frontier100.Part07

open Frontier100
open Frontier100.Part03

section

/-- Shifted difference set on `[0, 2*N)`: `d ∈ [0, 2*N)` represents `a - b = d - N`, i.e., `a + N = b + d`. -/
def diffSet (N : Nat) (A B : Nat → Bool) (d : Nat) : Bool :=
  (List.range N).any (fun a =>
    (List.range N).any (fun b => A a && B b && decide (a + N = b + d)))

/-- Deterministic first witness `a < N` for `d ∈ A - C` (choice-free!). -/
def findDiffLeft (N : Nat) (A C : Nat → Bool) (d : Nat) : Nat :=
  match (List.range N).find? (fun a =>
      (List.range N).any (fun c => A a && C c && decide (a + N = c + d))) with
  | some a => a
  | none => 0

private theorem findDiffLeft_spec (N : Nat) (A C : Nat → Bool) (d : Nat)
    (hmem : diffSet N A C d = true) :
    let a := findDiffLeft N A C d
    a < N ∧ A a = true ∧ ∃ c, c < N ∧ C c = true ∧ a + N = c + d := by
  unfold diffSet at hmem
  rw [List.any_eq_true] at hmem
  -- Since some element in List.range N satisfies the predicate, find? returns `some a`!
  let P : Nat → Bool := fun a => (List.range N).any (fun c => A a && C c && decide (a + N = c + d))
  have hfind : ∃ a, (List.range N).find? P = some a := by
    cases hf : (List.range N).find? P with
    | some a => exact ⟨a, rfl⟩
    | none =>
      exfalso
      rcases hmem with ⟨x, hxmem, hPx⟩
      have hnone := List.find?_eq_none.mp hf x hxmem
      exact hnone hPx
  rcases hfind with ⟨a, ha⟩
  unfold findDiffLeft
  change (match (List.range N).find? P with | some a => a | none => 0) < N ∧
    A (match (List.range N).find? P with | some a => a | none => 0) = true ∧
    ∃ c, c < N ∧ C c = true ∧ (match (List.range N).find? P with | some a => a | none => 0) + N = c + d
  rw [ha]
  have hmem_a : a ∈ List.range N := List.mem_of_find?_eq_some ha
  have hPa : P a = true := List.find?_some ha
  dsimp only [P] at hPa
  rw [List.any_eq_true] at hPa
  rcases hPa with ⟨c, hcmem, hac⟩
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hac
  exact ⟨List.mem_range.mp hmem_a, hac.1.1, c, List.mem_range.mp hcmem, hac.1.2, hac.2⟩

/-- Helper: indicator-sum bound for any injective map into a finite grid `[0, M) × [0, M)`. -/
private theorem sumNat_indicator_le_one {K : Nat} (P : Nat → Bool)
    (huniq : ∀ i j, i < K → j < K → P i = true → P j = true → i = j) :
    sumNat K (fun i => if P i then 1 else 0) ≤ 1 := by
  induction K with
  | zero => simp [sumNat]
  | succ m ih =>
    rw [sumNat]
    cases hPm : P m
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih (fun i j hi hj hPi hPj => huniq i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hPi hPj)
    · simp only [ite_true]
      have hzero : sumNat m (fun i => if P i then 1 else 0) = 0 := by
        have h0 : sumNat m (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
        have hc : sumNat m (fun i => if P i then 1 else 0) = sumNat m (fun _ => 0) :=
          sumNat_congr (fun i hi => by
            cases hPi : P i
            · rfl
            · exfalso
              have heq := huniq i m (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self m) hPi hPm
              omega)
        exact Eq.trans hc h0
      rw [hzero]; omega

/-- N061: Choice-Free Ruzsa Triangle Inequality:
    For EVERY `N : Nat` and subsets `A, B, C` of `[0, N)`,
    `|B| * |A - C| ≤ |A - B| * |B - C|`. -/
theorem n061_ruzsa_triangle_inequality (N : Nat) (A B C : Nat → Bool) :
    cardOn N B * cardOn (2 * N) (diffSet N A C) ≤
    cardOn (2 * N) (diffSet N A B) * cardOn (2 * N) (diffSet N B C) := by
  -- Express LHS as double sum over (b < N, d < 2*N) of [B b ∧ diffSet A C d]
  -- Map (b, d) ↦ (u, v) = (a_d + N - b, b + N - c_d) ∈ [0, 2N) × [0, 2N)
  let M := 2 * N
  have hlhs : cardOn N B * cardOn M (diffSet N A C) =
      sumNat N (fun b => sumNat M (fun d => if B b && diffSet N A C d then 1 else 0)) := by
    unfold cardOn
    rw [← sumNat_mul_right]
    refine sumNat_congr (fun b _ => ?_)
    rw [← sumNat_mul_left]
    refine sumNat_congr (fun d _ => ?_)
    cases B b <;> cases diffSet N A C d <;> rfl
  have hrhs : cardOn M (diffSet N A B) * cardOn M (diffSet N B C) =
      sumNat M (fun u => sumNat M (fun v => if diffSet N A B u && diffSet N B C v then 1 else 0)) := by
    unfold cardOn
    rw [← sumNat_mul_right]
    refine sumNat_congr (fun u _ => ?_)
    rw [← sumNat_mul_left]
    refine sumNat_congr (fun v _ => ?_)
    cases diffSet N A B u <;> cases diffSet N B C v <;> rfl
  -- Define matching predicate Match b d u v := B b && diffSet N A C d && (u = a_d + N - b) && (v = d + N - u)
  let matchUV (b d u v : Nat) : Bool :=
    B b && diffSet N A C d &&
    decide (u = findDiffLeft N A C d + N - b) &&
    decide (v = d + N - u)
  -- Step 1: For every valid (b, d) with B b ∧ diffSet A C d, there exists UNIQUE (u, v) < M × M with matchUV = true!
  have hstep1 : sumNat N (fun b => sumNat M (fun d => if B b && diffSet N A C d then 1 else 0)) ≤
      sumNat N (fun b => sumNat M (fun d =>
        sumNat M (fun u => sumNat M (fun v => if matchUV b d u v then 1 else 0)))) := by
    refine sumNat_le (fun b hb => sumNat_le (fun d hd => ?_))
    cases hBb : B b <;> cases hAC : diffSet N A C d
    · simp
    · simp
    · simp
    · simp only [Bool.true_and, ite_true]
      have ⟨haN, _, c, hcN, _, hac⟩ := findDiffLeft_spec N A C d hAC
      let a := findDiffLeft N A C d
      let u0 := a + N - b
      let v0 := b + N - c
      have hu0 : u0 < M := by dsimp only [M, u0]; omega
      have hv0 : v0 < M := by dsimp only [M, v0]; omega
      have hv0_eq : v0 = d + N - u0 := by dsimp only [u0, v0]; omega
      have hmatch : matchUV b d u0 v0 = true := by
        dsimp only [matchUV]
        rw [hBb, hAC]
        simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨rfl, hv0_eq⟩
      have hle_v := sumNat_le_of_mem hv0 (fun v => if matchUV b d u0 v then 1 else 0)
      rw [hmatch] at hle_v; simp only [ite_true] at hle_v
      have hle_u := sumNat_le_of_mem hu0 (fun u => sumNat M (fun v => if matchUV b d u v then 1 else 0))
      exact Nat.le_trans hle_v hle_u
  -- Step 2: Swap sums to ∑_u ∑_v ∑_b ∑_d [matchUV b d u v]
  have hswap : sumNat N (fun b => sumNat M (fun d =>
        sumNat M (fun u => sumNat M (fun v => if matchUV b d u v then 1 else 0)))) =
      sumNat M (fun u => sumNat M (fun v =>
        sumNat N (fun b => sumNat M (fun d => if matchUV b d u v then 1 else 0)))) := by
    -- Swap (d, u), then (b, u), then (d, v), then (b, v)!
    have s1 : ∀ b, sumNat M (fun d => sumNat M (fun u => sumNat M (fun v => if matchUV b d u v then 1 else 0))) =
        sumNat M (fun u => sumNat M (fun d => sumNat M (fun v => if matchUV b d u v then 1 else 0))) :=
      fun b => sumNat_swap M M _
    rw [sumNat_congr (fun b _ => s1 b), sumNat_swap]
    refine sumNat_congr (fun u _ => ?_)
    have s2 : ∀ b, sumNat M (fun d => sumNat M (fun v => if matchUV b d u v then 1 else 0)) =
        sumNat M (fun v => sumNat M (fun d => if matchUV b d u v then 1 else 0)) :=
      fun b => sumNat_swap M M _
    rw [sumNat_congr (fun b _ => s2 b), sumNat_swap]
  -- Step 3: For each (u, v), inner sum ∑_b ∑_d [matchUV b d u v] ≤ [diffSet A B u && diffSet B C v]!
  have hstep3 : sumNat M (fun u => sumNat M (fun v =>
        sumNat N (fun b => sumNat M (fun d => if matchUV b d u v then 1 else 0)))) ≤
      sumNat M (fun u => sumNat M (fun v => if diffSet N A B u && diffSet N B C v then 1 else 0)) := by
    refine sumNat_le (fun u hu => sumNat_le (fun v hv => ?_))
    -- First show: if matchUV b d u v = true for some (b < N, d < M), then diffSet A B u ∧ diffSet B C v,
    -- AND (b, d) is uniquely determined by (u, v)!
    have hsound : ∀ b d, b < N → d < M → matchUV b d u v = true →
        diffSet N A B u = true ∧ diffSet N B C v = true ∧
        d = u + v - N ∧ b = findDiffLeft N A C d + N - u := by
      intro b d hb hd hm
      dsimp only [matchUV] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      rcases hm with ⟨⟨⟨hBb, hAC⟩, hu_eq⟩, hv_eq⟩
      have ⟨haN, hAa, c, hcN, hCc, hac⟩ := findDiffLeft_spec N A C d hAC
      have hu_ge : u = findDiffLeft N A C d + N - b := hu_eq
      have hbu : findDiffLeft N A C d + N = b + u := by omega
      have hcv : b + N = c + v := by omega
      have hAB : diffSet N A B u = true := by
        unfold diffSet
        rw [List.any_eq_true]
        refine ⟨findDiffLeft N A C d, List.mem_range.mpr haN, ?_⟩
        rw [List.any_eq_true]
        refine ⟨b, List.mem_range.mpr hb, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hAa, hBb⟩, hbu⟩
      have hBC : diffSet N B C v = true := by
        unfold diffSet
        rw [List.any_eq_true]
        refine ⟨b, List.mem_range.mpr hb, ?_⟩
        rw [List.any_eq_true]
        refine ⟨c, List.mem_range.mpr hcN, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hBb, hCc⟩, hcv⟩
      refine ⟨hAB, hBC, ?_, ?_⟩ <;> omega
    cases hUV : (diffSet N A B u && diffSet N B C v)
    · simp only [Bool.false_eq_true, ite_false]
      have hz : sumNat N (fun b => sumNat M (fun d => if matchUV b d u v then 1 else 0)) = 0 := by
        have h0 : sumNat N (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
        have hc : sumNat N (fun b => sumNat M (fun d => if matchUV b d u v then 1 else 0)) = sumNat N (fun _ => 0) :=
          sumNat_congr (fun b hb => by
            have h0' : sumNat M (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
            have hc' : sumNat M (fun d => if matchUV b d u v then 1 else 0) = sumNat M (fun _ => 0) :=
              sumNat_congr (fun d hd => by
                cases hm : matchUV b d u v
                · rfl
                · exfalso
                  have ⟨hAB, hBC, _, _⟩ := hsound b d hb hd hm
                  rw [hAB, hBC] at hUV; exact Bool.false_ne_true hUV.symm)
            exact Eq.trans hc' h0')
        exact Eq.trans hc h0
      rw [hz]; exact Nat.le_refl 0
    · simp only [ite_true]
      -- Show double sum ≤ 1 using uniqueness of (b, d)!
      -- Collapse (b, d) via `d` first: only `d = u + v - N` can contribute, and for that `d`, only one `b`!
      rw [sumNat_swap]
      have hinner_le : ∀ d, d < M →
          sumNat N (fun b => if matchUV b d u v then 1 else 0) ≤
          if decide (d = u + v - N) then 1 else 0 := by
        intro d hd
        by_cases hdeq : d = u + v - N
        · have ht : decide (d = u + v - N) = true := decide_eq_true hdeq
          simp only [ht, ite_true]
          exact sumNat_indicator_le_one (fun b => matchUV b d u v) (fun b1 b2 hb1 hb2 hm1 hm2 => by
            have h1 := (hsound b1 d hb1 hd hm1).2.2.2
            have h2 := (hsound b2 d hb2 hd hm2).2.2.2
            omega)
        · have hf : decide (d = u + v - N) = false := decide_eq_false hdeq
          simp only [hf, Bool.false_eq_true, ite_false]
          have h0 : sumNat N (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
          have hc : sumNat N (fun b => if matchUV b d u v then 1 else 0) = sumNat N (fun _ => 0) :=
            sumNat_congr (fun b hb => by
              cases hm : matchUV b d u v
              · rfl
              · exfalso
                have hd' := (hsound b d hb hd hm).2.2.1
                exact hdeq hd')
          rw [Eq.trans hc h0]; exact Nat.le_refl 0
      have hsum_le := sumNat_le hinner_le
      have hone := sumNat_indicator_le_one (K := M) (fun d => decide (d = u + v - N)) (fun d1 d2 _ _ h1 h2 => by
        rw [decide_eq_true_eq] at h1 h2; omega)
      exact Nat.le_trans hsum_le hone
  rw [hlhs, hrhs]
  exact Nat.le_trans hstep1 (by rw [hswap]; exact hstep3)

-- ============================================================================
-- Sumset / Difference Representation Counts and Additive Energies
-- ============================================================================

def repAdd (N : Nat) (A : Nat → Bool) (s : Nat) : Nat :=
  sumNat N (fun a => sumNat N (fun b => if A a && A b && decide (a + b = s) then 1 else 0))

def repDiff (N : Nat) (A : Nat → Bool) (d : Nat) : Nat :=
  sumNat N (fun a => sumNat N (fun b => if A a && A b && decide (a + N = b + d) then 1 else 0))

def energyAdd (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat (2 * N) (fun s => repAdd N A s * repAdd N A s)

def energyDiff (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat (2 * N) (fun d => repDiff N A d * repDiff N A d)

def sumSet (N : Nat) (A B : Nat → Bool) (s : Nat) : Bool :=
  (List.range N).any (fun a => (List.range N).any (fun b => A a && B b && decide (a + b = s)))

/-- Helper: quadruple expansion of `energyAdd N A`. -/
private theorem energyAdd_quadruples (N : Nat) (A : Nat → Bool) :
    energyAdd N A =
    sumNat N (fun a => sumNat N (fun b => sumNat N (fun c => sumNat N (fun d =>
      if A a && A b && A c && A d && decide (a + b = c + d) then 1 else 0)))) := by
  unfold energyAdd repAdd
  have hexp : ∀ s, s < 2 * N →
      (sumNat N (fun a => sumNat N (fun b => if A a && A b && decide (a + b = s) then 1 else 0))) *
      (sumNat N (fun c => sumNat N (fun d => if A c && A d && decide (c + d = s) then 1 else 0))) =
      sumNat N (fun a => sumNat N (fun b => sumNat N (fun c => sumNat N (fun d =>
        if A a && A b && A c && A d && decide (a + b = s) && decide (c + d = s) then 1 else 0)))) := by
    intro s _
    rw [← sumNat_mul_right]
    refine sumNat_congr (fun a _ => ?_)
    rw [← sumNat_mul_right]
    refine sumNat_congr (fun b _ => ?_)
    rw [← sumNat_mul_left]
    refine sumNat_congr (fun c _ => ?_)
    rw [← sumNat_mul_left]
    refine sumNat_congr (fun d _ => ?_)
    cases A a <;> cases A b <;> cases A c <;> cases A d <;>
      cases decide (a + b = s) <;> cases decide (c + d = s) <;> rfl
  rw [sumNat_congr hexp]
  -- Swap `s` inside all 4 loops!
  rw [sumNat_swap]
  refine sumNat_congr (fun a ha => ?_)
  rw [sumNat_swap]
  refine sumNat_congr (fun b hb => ?_)
  rw [sumNat_swap]
  refine sumNat_congr (fun c hc => ?_)
  rw [sumNat_swap]
  refine sumNat_congr (fun d hd => ?_)
  cases hA : (A a && A b && A c && A d)
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    rw [sumNat_const, Nat.mul_zero]
  · simp only [Bool.true_and]
    by_cases heq : a + b = c + d
    · have ht : decide (a + b = c + d) = true := decide_eq_true heq
      simp only [ht, ite_true]
      -- Exactly one s < 2*N equals a + b!
      have hlt : a + b < 2 * N := by omega
      have h1 : ∀ m, a + b < m → sumNat m (fun s => if decide (a + b = s) && decide (c + d = s) then 1 else 0) = 1 := by
        intro m; induction m with
        | zero => intro h; omega
        | succ t iht =>
          intro h; rw [sumNat]
          by_cases hs : a + b = t
          · have hzero : sumNat t (fun s => if decide (a + b = s) && decide (c + d = s) then 1 else 0) = 0 := by
              have h0 : sumNat t (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
              have hcg : sumNat t (fun s => if decide (a + b = s) && decide (c + d = s) then 1 else 0) = sumNat t (fun _ => 0) :=
                sumNat_congr (fun s hs' => by
                  have hf : decide (a + b = s) = false := decide_eq_false (by omega)
                  rw [hf]; rfl)
              exact Eq.trans hcg h0
            rw [hzero, Nat.zero_add]
            have ht1 : decide (a + b = t) = true := decide_eq_true hs
            have ht2 : decide (c + d = t) = true := decide_eq_true (by omega)
            rw [ht1, ht2]; rfl
          · have hf : decide (a + b = t) = false := decide_eq_false hs
            rw [hf, Bool.false_and]
            simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
            exact iht (by omega)
      exact h1 (2 * N) hlt
    · have hf : decide (a + b = c + d) = false := decide_eq_false heq
      simp only [hf, Bool.false_eq_true, ite_false]
      have h0 : sumNat (2 * N) (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
      have hcg : sumNat (2 * N) (fun s => if decide (a + b = s) && decide (c + d = s) then 1 else 0) =
          sumNat (2 * N) (fun _ => 0) :=
        sumNat_congr (fun s _ => by
          by_cases h1 : a + b = s
          · have h2 : decide (c + d = s) = false := decide_eq_false (by omega)
            rw [h2, Bool.and_false]; rfl
          · have h2 : decide (a + b = s) = false := decide_eq_false h1
            rw [h2, Bool.false_and]; rfl)
      exact Eq.trans hcg h0

/-- Helper: quadruple expansion of `energyDiff N A`. -/
private theorem energyDiff_quadruples (N : Nat) (A : Nat → Bool) :
    energyDiff N A =
    sumNat N (fun a => sumNat N (fun b => sumNat N (fun c => sumNat N (fun d =>
      if A a && A b && A c && A d && decide (a + d = c + b) then 1 else 0)))) := by
  unfold energyDiff repDiff
  have hexp : ∀ s, s < 2 * N →
      (sumNat N (fun a => sumNat N (fun b => if A a && A b && decide (a + N = b + s) then 1 else 0))) *
      (sumNat N (fun c => sumNat N (fun d => if A c && A d && decide (c + N = d + s) then 1 else 0))) =
      sumNat N (fun a => sumNat N (fun b => sumNat N (fun c => sumNat N (fun d =>
        if A a && A b && A c && A d && decide (a + N = b + s) && decide (c + N = d + s) then 1 else 0)))) := by
    intro s _
    rw [← sumNat_mul_right]
    refine sumNat_congr (fun a _ => ?_)
    rw [← sumNat_mul_right]
    refine sumNat_congr (fun b _ => ?_)
    rw [← sumNat_mul_left]
    refine sumNat_congr (fun c _ => ?_)
    rw [← sumNat_mul_left]
    refine sumNat_congr (fun d _ => ?_)
    cases A a <;> cases A b <;> cases A c <;> cases A d <;>
      cases decide (a + N = b + s) <;> cases decide (c + N = d + s) <;> rfl
  rw [sumNat_congr hexp]
  rw [sumNat_swap]
  refine sumNat_congr (fun a ha => ?_)
  rw [sumNat_swap]
  refine sumNat_congr (fun b hb => ?_)
  rw [sumNat_swap]
  refine sumNat_congr (fun c hc => ?_)
  rw [sumNat_swap]
  refine sumNat_congr (fun d hd => ?_)
  cases hA : (A a && A b && A c && A d)
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    rw [sumNat_const, Nat.mul_zero]
  · simp only [Bool.true_and]
    by_cases heq : a + d = c + b
    · have ht : decide (a + d = c + b) = true := decide_eq_true heq
      simp only [ht, ite_true]
      let s0 := a + N - b
      have hlt : s0 < 2 * N := by dsimp only [s0]; omega
      have h1 : ∀ m, s0 < m → sumNat m (fun s => if decide (a + N = b + s) && decide (c + N = d + s) then 1 else 0) = 1 := by
        intro m; induction m with
        | zero => intro h; omega
        | succ t iht =>
          intro h; rw [sumNat]
          by_cases hs : s0 = t
          · clear iht
            have hzero : sumNat t (fun s => if decide (a + N = b + s) && decide (c + N = d + s) then 1 else 0) = 0 := by
              have h0 : sumNat t (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
              have hcg : sumNat t (fun s => if decide (a + N = b + s) && decide (c + N = d + s) then 1 else 0) = sumNat t (fun _ => 0) :=
                sumNat_congr (fun s hs' => by
                  have hf : decide (a + N = b + s) = false := decide_eq_false (by dsimp only [s0] at hs; omega)
                  rw [hf]; rfl)
              exact Eq.trans hcg h0
            rw [hzero, Nat.zero_add]
            have ht1 : decide (a + N = b + t) = true := decide_eq_true (by dsimp only [s0] at hs; omega)
            have ht2 : decide (c + N = d + t) = true := decide_eq_true (by dsimp only [s0] at hs; omega)
            rw [ht1, ht2]; rfl
          · have hne_t : a + N ≠ b + t := by clear iht; dsimp only [s0] at hs; omega
            have hf : decide (a + N = b + t) = false := decide_eq_false hne_t
            rw [hf, Bool.false_and]
            simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
            exact iht (by omega)
      exact h1 (2 * N) hlt
    · have hf : decide (a + d = c + b) = false := decide_eq_false heq
      simp only [hf, Bool.false_eq_true, ite_false]
      have h0 : sumNat (2 * N) (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
      have hcg : sumNat (2 * N) (fun s => if decide (a + N = b + s) && decide (c + N = d + s) then 1 else 0) =
          sumNat (2 * N) (fun _ => 0) :=
        sumNat_congr (fun s _ => by
          by_cases h1 : a + N = b + s
          · have h2 : decide (c + N = d + s) = false := decide_eq_false (by omega)
            rw [h2, Bool.and_false]; rfl
          · have h2 : decide (a + N = b + s) = false := decide_eq_false h1
            rw [h2, Bool.false_and]; rfl)
      exact Eq.trans hcg h0

/-- N062: Exact Additive Energy Sum-vs-Difference Identity (`E_+(A) = E_-(A)`):
    For EVERY `N : Nat` and subset `A` of `[0, N)`, `energyAdd N A = energyDiff N A`. -/
theorem n062_additive_energy_sum_eq_diff (N : Nat) (A : Nat → Bool) :
    energyAdd N A = energyDiff N A := by
  rw [energyAdd_quadruples, energyDiff_quadruples]
  refine sumNat_congr (fun a _ => ?_)
  -- Swap `b` and `d` in the inner triple sum over `(b, c, d)`!
  have h1 : ∀ b, sumNat N (fun c => sumNat N (fun d =>
      if A a && A b && A c && A d && decide (a + b = c + d) then 1 else 0)) =
      sumNat N (fun d => sumNat N (fun c =>
      if A a && A b && A c && A d && decide (a + b = c + d) then 1 else 0)) :=
    fun b => sumNat_swap N N _
  rw [sumNat_congr (fun b _ => h1 b), sumNat_swap]
  refine sumNat_congr (fun d _ => ?_)
  rw [sumNat_swap]
  refine sumNat_congr (fun c _ => sumNat_congr (fun b _ => ?_))
  cases A a <;> cases A b <;> cases A c <;> cases A d <;> simp [Nat.add_comm]

/-- Helper: total representation mass `∑_{d<2N} repDiff N A d = |A|^2` and `repDiff N A N = |A|`. -/
private theorem sum_repDiff_eq_sq (N : Nat) (A : Nat → Bool) :
    sumNat (2 * N) (fun d => repDiff N A d) = cardOn N A * cardOn N A := by
  unfold repDiff
  rw [sumNat_swap]
  have h1 : sumNat N (fun a => sumNat (2 * N) (fun d => sumNat N (fun b =>
      if A a && A b && decide (a + N = b + d) then 1 else 0))) =
      sumNat N (fun a => sumNat N (fun b => if A a && A b then 1 else 0)) := by
    refine sumNat_congr (fun a ha => ?_)
    rw [sumNat_swap]
    refine sumNat_congr (fun b hb => ?_)
    cases hAb : (A a && A b)
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rw [sumNat_const, Nat.mul_zero]
    · simp only [Bool.true_and, ite_true]
      let d0 := a + N - b
      have hlt : d0 < 2 * N := by dsimp only [d0]; omega
      have hsum1 : ∀ m, d0 < m → sumNat m (fun d => if decide (a + N = b + d) then 1 else 0) = 1 := by
        intro m; induction m with
        | zero => intro h; omega
        | succ t iht =>
          intro h; rw [sumNat]
          by_cases hd : d0 = t
          · clear iht
            have hz : sumNat t (fun d => if decide (a + N = b + d) then 1 else 0) = 0 := by
              have h0 : sumNat t (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
              have hcg : sumNat t (fun d => if decide (a + N = b + d) then 1 else 0) = sumNat t (fun _ => 0) :=
                sumNat_congr (fun d hd' => by
                  have hf : decide (a + N = b + d) = false := decide_eq_false (by dsimp only [d0] at hd; omega)
                  rw [hf]; rfl)
              exact Eq.trans hcg h0
            rw [hz, Nat.zero_add]
            have ht : decide (a + N = b + t) = true := decide_eq_true (by dsimp only [d0] at hd; omega)
            rw [ht]; rfl
          · have hne_t : a + N ≠ b + t := by clear iht; dsimp only [d0] at hd; omega
            have hf : decide (a + N = b + t) = false := decide_eq_false hne_t
            rw [hf]
            simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
            exact iht (by omega)
      exact hsum1 (2 * N) hlt
  rw [h1]
  unfold cardOn
  rw [← sumNat_mul_right]
  refine sumNat_congr (fun a _ => ?_)
  rw [← sumNat_mul_left]
  refine sumNat_congr (fun b _ => ?_)
  cases A a <;> cases A b <;> rfl

private theorem repDiff_zero_eq_card (N : Nat) (A : Nat → Bool) :
    repDiff N A N = cardOn N A := by
  unfold repDiff cardOn
  refine sumNat_congr (fun a ha => ?_)
  cases hAa : A a
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    rw [sumNat_const, Nat.mul_zero]
  · simp only [Bool.true_and, ite_true]
    have h1 : ∀ m, a < m → sumNat m (fun b => if A b && decide (a + N = b + N) then 1 else 0) = 1 := by
      intro m; induction m with
      | zero => intro h; omega
      | succ t iht =>
        intro h; rw [sumNat]
        by_cases hat : a = t
        · subst hat
          have hz : sumNat a (fun b => if A b && decide (a + N = b + N) then 1 else 0) = 0 := by
            have h0 : sumNat a (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
            have hcg : sumNat a (fun b => if A b && decide (a + N = b + N) then 1 else 0) = sumNat a (fun _ => 0) :=
              sumNat_congr (fun b hb => by
                have hf : decide (a + N = b + N) = false := decide_eq_false (by omega)
                rw [hf, Bool.and_false]; rfl)
            exact Eq.trans hcg h0
          rw [hz, Nat.zero_add, hAa]
          have ht : decide (a + N = a + N) = true := decide_eq_true rfl
          rw [ht]; rfl
        · have hf : decide (a + N = t + N) = false := decide_eq_false (by omega)
          rw [hf, Bool.and_false]
          simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          exact iht (by omega)
    exact h1 N ha

private theorem repDiff_eq_zero_of_not_diffSet (N : Nat) (A : Nat → Bool) (d : Nat)
    (hnot : diffSet N A A d = false) : repDiff N A d = 0 := by
  unfold repDiff
  have h0 : sumNat N (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
  have hc : sumNat N (fun a => sumNat N (fun b => if A a && A b && decide (a + N = b + d) then 1 else 0)) =
      sumNat N (fun _ => 0) :=
    sumNat_congr (fun a ha => by
      have h0' : sumNat N (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
      have hc' : sumNat N (fun b => if A a && A b && decide (a + N = b + d) then 1 else 0) = sumNat N (fun _ => 0) :=
        sumNat_congr (fun b hb => by
          cases hcond : (A a && A b && decide (a + N = b + d))
          · rfl
          · exfalso
            have htrue : diffSet N A A d = true := by
              unfold diffSet
              rw [List.any_eq_true]
              refine ⟨a, List.mem_range.mpr ha, ?_⟩
              rw [List.any_eq_true]
              exact ⟨b, List.mem_range.mpr hb, hcond⟩
            rw [htrue] at hnot; exact Bool.false_ne_true hnot.symm)
      exact Eq.trans hc' h0')
  exact Eq.trans hc h0

/-- Split off one index `i0 < M` from a `sumNat M f`. -/
private theorem sumNat_split_point {M i0 : Nat} (hi0 : i0 < M) (f : Nat → Nat) :
    sumNat M f = f i0 + sumNat M (fun i => if decide (i ≠ i0) then f i else 0) := by
  induction M with
  | zero => omega
  | succ t ih =>
    rw [sumNat, sumNat]
    by_cases heq : i0 = t
    · subst heq
      have hne : decide (i0 ≠ i0) = false := decide_eq_false (by omega)
      simp only [hne, Bool.false_eq_true, ite_false, Nat.add_zero]
      have hcongr : sumNat i0 (fun i => if decide (i ≠ i0) then f i else 0) = sumNat i0 f :=
        sumNat_congr (fun i hi => by
          have ht : decide (i ≠ i0) = true := decide_eq_true (by omega)
          simp [ht])
      rw [hcongr, Nat.add_comm]
    · have hlt : i0 < t := by omega
      have ht : decide (t ≠ i0) = true := decide_eq_true (by omega)
      simp only [ht, ite_true]
      rw [ih hlt, Nat.add_assoc]

/-- N063: Exact Off-Zero Difference Energy Floor:
    For EVERY `N : Nat` and subset `A` of `[0, N)`,
    `(|A|^2 - |A|)^2 ≤ (|A - A| - 1) * (E_-(A) - |A|^2)`. -/
theorem n063_off_zero_difference_energy_floor (N : Nat) (A : Nat → Bool) :
    (cardOn N A * cardOn N A - cardOn N A) * (cardOn N A * cardOn N A - cardOn N A) ≤
    (cardOn (2 * N) (diffSet N A A) - 1) * (energyDiff N A - cardOn N A * cardOn N A) := by
  by_cases hA0 : cardOn N A = 0
  · rw [hA0]; simp
  · have hApos : 0 < cardOn N A := Nat.pos_of_ne_zero hA0
    have hNpos : 0 < N := by
      have hle : cardOn N A ≤ N := by
        unfold cardOn
        have h := sumNat_le (n := N) (f := fun x => if A x then 1 else 0) (g := fun _ => 1)
          (fun x _ => by cases A x <;> decide)
        rwa [sumNat_const, Nat.mul_one] at h
      omega
    have hN_lt : N < 2 * N := by omega
    -- Apply sumNat_filtered_sq_le to off-zero differences P d := diffSet N A A d && decide (d ≠ N)!
    let P : Nat → Bool := fun d => diffSet N A A d && decide (d ≠ N)
    let f : Nat → Nat := fun d => if decide (d ≠ N) then repDiff N A d else 0
    have hsupp : ∀ d, d < 2 * N → P d = false → f d = 0 := by
      intro d _ hPf
      dsimp only [P, f] at hPf ⊢
      by_cases hne : d ≠ N
      · have ht : decide (d ≠ N) = true := decide_eq_true hne
        rw [ht, Bool.and_true] at hPf
        simp only [ht, ite_true]
        exact repDiff_eq_zero_of_not_diffSet N A d hPf
      · have hf : decide (d ≠ N) = false := decide_eq_false hne
        simp [hf]
    have hcs0 := sumNat_filtered_sq_le (2 * N) P f
    have hcs_f : sumNat (2 * N) (fun i => if P i then f i else 0) = sumNat (2 * N) f :=
      sumNat_congr (fun i hi => by cases hPi : P i <;> simp [hPi, hsupp i hi])
    have hcs_f2 : sumNat (2 * N) (fun i => if P i then f i * f i else 0) = sumNat (2 * N) (fun i => f i * f i) :=
      sumNat_congr (fun i hi => by cases hPi : P i <;> simp [hPi, hsupp i hi])
    rw [hcs_f, hcs_f2] at hcs0
    have hcs := hcs0
    -- Compute the 3 sums in hcs!
    have hsum_f : sumNat (2 * N) f = cardOn N A * cardOn N A - cardOn N A := by
      have htot := sum_repDiff_eq_sq N A
      have hsp := sumNat_split_point hN_lt (fun d => repDiff N A d)
      rw [repDiff_zero_eq_card] at hsp
      change sumNat (2 * N) (fun d => if decide (d ≠ N) then repDiff N A d else 0) = _
      omega
    have hsum_f2 : sumNat (2 * N) (fun d => f d * f d) = energyDiff N A - cardOn N A * cardOn N A := by
      have hsp := sumNat_split_point hN_lt (fun d => repDiff N A d * repDiff N A d)
      rw [repDiff_zero_eq_card] at hsp
      have hcongr : sumNat (2 * N) (fun d => f d * f d) =
          sumNat (2 * N) (fun d => if decide (d ≠ N) then repDiff N A d * repDiff N A d else 0) :=
        sumNat_congr (fun d _ => by dsimp only [f]; cases decide (d ≠ N) <;> simp)
      rw [hcongr]
      unfold energyDiff at *; omega
    have hdiff_N : diffSet N A A N = true := by
      -- Since cardOn N A > 0, find some a < N with A a = true!
      have hex : ∀ m, 0 < sumNat m (fun x => if A x then 1 else 0) → ∃ a, a < m ∧ A a = true := by
        intro m; induction m with
        | zero => intro h; simp [sumNat] at h
        | succ t ih =>
          intro h; rw [sumNat] at h
          cases hAt : A t
          · simp [hAt] at h; rcases ih h with ⟨a, ha, hAa⟩; exact ⟨a, Nat.lt_succ_of_lt ha, hAa⟩
          · exact ⟨t, Nat.lt_succ_self t, hAt⟩
      rcases hex N hApos with ⟨a, haN, hAa⟩
      unfold diffSet
      rw [List.any_eq_true]
      refine ⟨a, List.mem_range.mpr haN, ?_⟩
      rw [List.any_eq_true]
      refine ⟨a, List.mem_range.mpr haN, ?_⟩
      simp [hAa]
    have hsum_P : sumNat (2 * N) (fun d => if P d then 1 else 0) = cardOn (2 * N) (diffSet N A A) - 1 := by
      have hsp := sumNat_split_point hN_lt (fun d => if diffSet N A A d then 1 else 0)
      rw [hdiff_N] at hsp; simp only [ite_true] at hsp
      have hcongr : sumNat (2 * N) (fun d => if P d then 1 else 0) =
          sumNat (2 * N) (fun d => if decide (d ≠ N) then (if diffSet N A A d then 1 else 0) else 0) :=
        sumNat_congr (fun d _ => by
          dsimp only [P]
          by_cases hdN : d ≠ N
          · have ht : decide (d ≠ N) = true := decide_eq_true hdN
            simp only [ht, Bool.and_true, ite_true]
          · have hf : decide (d ≠ N) = false := decide_eq_false hdN
            simp only [hf, Bool.and_false, Bool.false_eq_true, ite_false])
      rw [hcongr]
      unfold cardOn; omega
    rw [hsum_f, hsum_f2, hsum_P] at hcs
    exact hcs

/-- Restricted (off-diagonal) sumset `A \hat{+} A`: sums `a + b` with `a ≠ b` in `A`. -/
def restrictedSumSet (N : Nat) (A : Nat → Bool) (s : Nat) : Bool :=
  (List.range N).any (fun a => (List.range N).any (fun b => A a && A b && decide (a ≠ b) && decide (a + b = s)))

/-- Helper: total sumset representation mass `∑_{s<2N} repAdd N A s = |A|^2`. -/
private theorem sum_repAdd_eq_sq (N : Nat) (A : Nat → Bool) :
    sumNat (2 * N) (fun s => repAdd N A s) = cardOn N A * cardOn N A := by
  unfold repAdd
  rw [sumNat_swap]
  have h1 : sumNat N (fun a => sumNat (2 * N) (fun s => sumNat N (fun b =>
      if A a && A b && decide (a + b = s) then 1 else 0))) =
      sumNat N (fun a => sumNat N (fun b => if A a && A b then 1 else 0)) := by
    refine sumNat_congr (fun a ha => ?_)
    rw [sumNat_swap]
    refine sumNat_congr (fun b hb => ?_)
    cases hAb : (A a && A b)
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rw [sumNat_const, Nat.mul_zero]
    · simp only [Bool.true_and, ite_true]
      have hlt : a + b < 2 * N := by omega
      have hsum1 : ∀ m, a + b < m → sumNat m (fun s => if decide (a + b = s) then 1 else 0) = 1 := by
        intro m; induction m with
        | zero => intro h; omega
        | succ t iht =>
          intro h; rw [sumNat]
          by_cases hs : a + b = t
          · have hz : sumNat t (fun s => if decide (a + b = s) then 1 else 0) = 0 := by
              have h0 : sumNat t (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
              have hcg : sumNat t (fun s => if decide (a + b = s) then 1 else 0) = sumNat t (fun _ => 0) :=
                sumNat_congr (fun s hs' => by
                  have hf : decide (a + b = s) = false := decide_eq_false (by omega)
                  rw [hf]; rfl)
              exact Eq.trans hcg h0
            rw [hz, Nat.zero_add]
            have ht : decide (a + b = t) = true := decide_eq_true hs
            rw [ht]; rfl
          · have hf : decide (a + b = t) = false := decide_eq_false hs
            rw [hf]
            simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
            exact iht (by omega)
      exact hsum1 (2 * N) hlt
  rw [h1]
  unfold cardOn
  rw [← sumNat_mul_right]
  refine sumNat_congr (fun a _ => ?_)
  rw [← sumNat_mul_left]
  refine sumNat_congr (fun b _ => ?_)
  cases A a <;> cases A b <;> rfl

/-- Helper: `2·A` indicator on `[0, 2*N)`. -/
def doubleSet (A : Nat → Bool) (s : Nat) : Bool :=
  decide (s % 2 = 0) && A (s / 2)

private theorem cardOn_doubleSet (N : Nat) (A : Nat → Bool) :
    cardOn (2 * N) (doubleSet A) = cardOn N A := by
  unfold cardOn
  induction N with
  | zero => simp [sumNat]
  | succ k ih =>
    have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hmul, sumNat_add_split, ih, sumNat]
    congr 1
    simp only [sumNat, Nat.zero_add]
    unfold doubleSet
    have hm1 : (2 * k + 1) % 2 = 1 := by omega
    simp [hm1]

/-- N064: Exact 3-AP-Free Restricted Sumset Disjointness & Off-Diagonal Energy Floor:
    For EVERY 3-AP-free subset `A` of `[0, N)`:
    (1) `|A + A| = |A| + |A \hat{+} A|` (exact disjointness of `2·A` and `A \hat{+} A`), and
    (2) `(|A|^2 - |A|)^2 ≤ (|A + A| - |A|) * (E_+(A) - |A|)`. -/
theorem n064_3ap_free_restricted_sumset_split (N : Nat) (A : Nat → Bool) (hfree : ¬ hasKAPIn N 3 A) :
    cardOn (2 * N) (sumSet N A A) = cardOn N A + cardOn (2 * N) (restrictedSumSet N A) ∧
    (cardOn N A * cardOn N A - cardOn N A) * (cardOn N A * cardOn N A - cardOn N A) ≤
      (cardOn (2 * N) (sumSet N A A) - cardOn N A) * (energyAdd N A - cardOn N A) := by
  -- Key lemma: if s = 2 * m with m < N and A m = true, then restrictedSumSet N A s = false!
  have hdisj : ∀ s, s < 2 * N → doubleSet A s = true → restrictedSumSet N A s = false := by
    intro s hs hdbl
    unfold doubleSet at hdbl
    rw [Bool.and_eq_true, decide_eq_true_eq] at hdbl
    rcases hdbl with ⟨heven, hAm⟩
    cases hres : restrictedSumSet N A s
    · rfl
    · exfalso
      unfold restrictedSumSet at hres
      rw [List.any_eq_true] at hres
      rcases hres with ⟨a, ha, hres2⟩
      rw [List.any_eq_true] at hres2
      rcases hres2 with ⟨b, hb, hcond⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hAa, hAb⟩, hne⟩, hab⟩
      have haN := List.mem_range.mp ha
      have hbN := List.mem_range.mp hb
      have hmid : a + b = 2 * (s / 2) := by omega
      apply hfree
      by_cases hlt : a < b
      · refine ⟨a, s / 2 - a, by omega, by omega, ?_⟩
        intro j hj
        match j with
        | 0 => simpa using hAa
        | 1 => have h1 : a + 1 * (s / 2 - a) = s / 2 := by omega
               rw [h1]; exact hAm
        | 2 => have h2 : a + 2 * (s / 2 - a) = b := by omega
               rw [h2]; exact hAb
        | r + 3 => omega
      · refine ⟨b, s / 2 - b, by omega, by omega, ?_⟩
        intro j hj
        match j with
        | 0 => simpa using hAb
        | 1 => have h1 : b + 1 * (s / 2 - b) = s / 2 := by omega
               rw [h1]; exact hAm
        | 2 => have h2 : b + 2 * (s / 2 - b) = a := by omega
               rw [h2]; exact hAa
        | r + 3 => omega
  -- Key lemma 2: sumSet N A A s = (doubleSet A s || restrictedSumSet N A s) for s < 2*N!
  have hpart : ∀ s, s < 2 * N →
      (if sumSet N A A s then 1 else 0) =
      (if doubleSet A s then 1 else 0) + (if restrictedSumSet N A s then 1 else 0) := by
    intro s hs
    cases hdbl : doubleSet A s
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      have heq : sumSet N A A s = restrictedSumSet N A s := by
        cases hr : restrictedSumSet N A s
        · cases hss : sumSet N A A s
          · rfl
          · exfalso
            unfold sumSet at hss; rw [List.any_eq_true] at hss
            rcases hss with ⟨a, ha, hss2⟩; rw [List.any_eq_true] at hss2
            rcases hss2 with ⟨b, hb, hc⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            by_cases hab : a = b
            · subst hab
              have hdt : doubleSet A s = true := by
                unfold doubleSet; rw [Bool.and_eq_true, decide_eq_true_eq]
                have hdiv2 : s / 2 = a := by omega
                exact ⟨by omega, by rw [hdiv2]; exact hc.1.1⟩
              rw [hdt] at hdbl; exact Bool.false_ne_true hdbl.symm
            · have hrt : restrictedSumSet N A s = true := by
                unfold restrictedSumSet; rw [List.any_eq_true]
                refine ⟨a, ha, ?_⟩; rw [List.any_eq_true]
                refine ⟨b, hb, ?_⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨hc.1, hab⟩, hc.2⟩
              rw [hrt] at hr; exact Bool.false_ne_true hr.symm
        · unfold restrictedSumSet at hr; rw [List.any_eq_true] at hr
          rcases hr with ⟨a, ha, hr2⟩; rw [List.any_eq_true] at hr2
          rcases hr2 with ⟨b, hb, hc⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          unfold sumSet; rw [List.any_eq_true]
          refine ⟨a, ha, ?_⟩; rw [List.any_eq_true]
          refine ⟨b, hb, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hc.1.1, hc.2⟩
      rw [heq]
    · have hrf := hdisj s hs hdbl
      rw [hrf]; simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
      unfold doubleSet at hdbl; rw [Bool.and_eq_true, decide_eq_true_eq] at hdbl
      have hss : sumSet N A A s = true := by
        unfold sumSet; rw [List.any_eq_true]
        refine ⟨s / 2, List.mem_range.mpr (by omega), ?_⟩
        rw [List.any_eq_true]
        refine ⟨s / 2, List.mem_range.mpr (by omega), ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hdbl.2, hdbl.2⟩, by omega⟩
      simp [hss]
  have hcard_eq : cardOn (2 * N) (sumSet N A A) = cardOn N A + cardOn (2 * N) (restrictedSumSet N A) := by
    have hadd : ∀ m (f g : Nat → Nat), sumNat m (fun i => f i + g i) = sumNat m f + sumNat m g := by
      intro m f g; induction m with
      | zero => simp [sumNat]
      | succ t ih => rw [sumNat, sumNat, sumNat, ih]; omega
    unfold cardOn
    rw [sumNat_congr hpart, hadd]
    have hd := cardOn_doubleSet N A; unfold cardOn at hd
    rw [hd]
  refine ⟨hcard_eq, ?_⟩
  -- Part 2: For every s < 2*N with doubleSet A s = true, repAdd N A s = 1 (because no a ≠ b has a+b=s!)
  have hrep_dbl : ∀ s, s < 2 * N → doubleSet A s = true → repAdd N A s = 1 := by
    intro s hs hdbl
    have hrf := hdisj s hs hdbl
    unfold doubleSet at hdbl; rw [Bool.and_eq_true, decide_eq_true_eq] at hdbl
    let m := s / 2
    have hmN : m < N := by dsimp only [m]; omega
    have hAm : A m = true := hdbl.2
    -- Only (a, b) = (m, m) contributes in repAdd N A s!
    have hinner : ∀ a, a < N →
        sumNat N (fun b => if A a && A b && decide (a + b = s) then 1 else 0) =
        if decide (a = m) then 1 else 0 := by
      intro a ha
      by_cases ham : a = m
      · rw [ham]
        have ht : decide (m = m) = true := decide_eq_true rfl
        rw [ht]
        simp only [ite_true]
        have h1 : ∀ u, m < u → sumNat u (fun b => if A m && A b && decide (m + b = s) then 1 else 0) = 1 := by
          intro u; induction u with
          | zero => intro h; omega
          | succ t iht =>
            intro h; rw [sumNat]
            by_cases hmt : m = t
            · rw [← hmt]
              have hz : sumNat m (fun b => if A m && A b && decide (m + b = s) then 1 else 0) = 0 := by
                have h0 : sumNat m (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
                have hc : sumNat m (fun b => if A m && A b && decide (m + b = s) then 1 else 0) = sumNat m (fun _ => 0) :=
                  sumNat_congr (fun b hb => by
                    have hf : decide (m + b = s) = false := decide_eq_false (by dsimp only [m] at *; omega)
                    rw [hf, Bool.and_false]; rfl)
                exact Eq.trans hc h0
              rw [hz, Nat.zero_add, hAm]
              have hts : decide (m + m = s) = true := decide_eq_true (by dsimp only [m]; omega)
              rw [hts]; rfl
            · have hf : decide (m + t = s) = false := decide_eq_false (by dsimp only [m] at *; omega)
              rw [hf, Bool.and_false]
              simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
              exact iht (by omega)
        exact h1 N hmN
      · have hf : decide (a = m) = false := decide_eq_false ham
        simp only [hf, Bool.false_eq_true, ite_false]
        have h0 : sumNat N (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
        have hc : sumNat N (fun b => if A a && A b && decide (a + b = s) then 1 else 0) = sumNat N (fun _ => 0) :=
          sumNat_congr (fun b hb => by
            cases hcond : (A a && A b && decide (a + b = s))
            · rfl
            · exfalso
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              have hne : a ≠ b := by dsimp only [m] at ham; omega
              have hrt : restrictedSumSet N A s = true := by
                unfold restrictedSumSet; rw [List.any_eq_true]
                refine ⟨a, List.mem_range.mpr ha, ?_⟩
                rw [List.any_eq_true]
                refine ⟨b, List.mem_range.mpr hb, ?_⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨hcond.1, hne⟩, hcond.2⟩
              rw [hrt] at hrf; exact Bool.false_ne_true hrf.symm)
        exact Eq.trans hc h0
    unfold repAdd
    rw [sumNat_congr hinner]
    have h1 : ∀ u, m < u → sumNat u (fun a => if decide (a = m) then 1 else 0) = 1 := by
      intro u; induction u with
      | zero => intro h; omega
      | succ t iht =>
        intro h; rw [sumNat]
        by_cases hmt : m = t
        · rw [← hmt]
          have hz : sumNat m (fun a => if decide (a = m) then 1 else 0) = 0 := by
            have h0 : sumNat m (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
            have hc : sumNat m (fun a => if decide (a = m) then 1 else 0) = sumNat m (fun _ => 0) :=
              sumNat_congr (fun a ha => by have hf : decide (a = m) = false := decide_eq_false (by omega); rw [hf]; rfl)
            exact Eq.trans hc h0
          rw [hz, Nat.zero_add]
          have ht : decide (m = m) = true := decide_eq_true rfl
          rw [ht]; rfl
        · have hf : decide (t = m) = false := decide_eq_false (by omega)
          rw [hf]
          simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          exact iht (by omega)
    exact h1 N hmN
  -- Apply sumNat_filtered_sq_le to restrictedSumSet N A and g s := if restrictedSumSet N A s then repAdd N A s else 0!
  let P := restrictedSumSet N A
  let g : Nat → Nat := fun s => if P s then repAdd N A s else 0
  have hcs0 := sumNat_filtered_sq_le (2 * N) P g
  have hcs_g : sumNat (2 * N) (fun i => if P i then g i else 0) = sumNat (2 * N) g :=
    sumNat_congr (fun i _ => by dsimp only [g]; cases P i <;> rfl)
  have hcs_g2 : sumNat (2 * N) (fun i => if P i then g i * g i else 0) = sumNat (2 * N) (fun i => g i * g i) :=
    sumNat_congr (fun i _ => by dsimp only [g]; cases P i <;> rfl)
  rw [hcs_g, hcs_g2] at hcs0
  have hcs := hcs0
  -- Show repAdd = (if doubleSet then 1 else 0) + g for all s < 2*N!
  have hrep_zero : ∀ s, s < 2 * N → sumSet N A A s = false → repAdd N A s = 0 := by
    intro s _ hsf
    unfold repAdd
    have h0 : sumNat N (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
    have hc : sumNat N (fun a => sumNat N (fun b => if A a && A b && decide (a + b = s) then 1 else 0)) =
        sumNat N (fun _ => 0) :=
      sumNat_congr (fun a ha => by
        have h0' : sumNat N (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
        have hc' : sumNat N (fun b => if A a && A b && decide (a + b = s) then 1 else 0) = sumNat N (fun _ => 0) :=
          sumNat_congr (fun b hb => by
            cases hcond : (A a && A b && decide (a + b = s))
            · rfl
            · exfalso
              have hst : sumSet N A A s = true := by
                unfold sumSet; rw [List.any_eq_true]
                refine ⟨a, List.mem_range.mpr ha, ?_⟩
                rw [List.any_eq_true]
                exact ⟨b, List.mem_range.mpr hb, hcond⟩
              rw [hst] at hsf; exact Bool.false_ne_true hsf.symm)
        exact Eq.trans hc' h0')
    exact Eq.trans hc h0
  have hrep_split : ∀ s, s < 2 * N → repAdd N A s = (if doubleSet A s then 1 else 0) + g s := by
    intro s hs
    have hp := hpart s hs
    cases hdbl : doubleSet A s
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      dsimp only [g, P]
      by_cases hr : restrictedSumSet N A s = true
      · simp only [hr, ite_true]
      · have hrf : restrictedSumSet N A s = false := by cases h : restrictedSumSet N A s <;> simp [h] at hr ⊢
        simp only [hrf, Bool.false_eq_true, ite_false]
        rw [hdbl, hrf] at hp; simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hp
        have hsf : sumSet N A A s = false := by cases h : sumSet N A A s <;> simp [h] at hp ⊢
        exact hrep_zero s hs hsf
    · have hrf := hdisj s hs hdbl
      dsimp only [g, P]
      simp only [hrf, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
      exact hrep_dbl s hs hdbl
  have hrep2_split : ∀ s, s < 2 * N → repAdd N A s * repAdd N A s = (if doubleSet A s then 1 else 0) + g s * g s := by
    intro s hs
    have hsp := hrep_split s hs
    cases hdbl : doubleSet A s
    · rw [hdbl] at hsp; simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hsp ⊢; rw [hsp]
    · have hrf := hdisj s hs hdbl
      have hg0 : g s = 0 := by dsimp only [g, P]; simp only [hrf, Bool.false_eq_true, ite_false]
      rw [hrep_dbl s hs hdbl, hg0]; simp
  have hadd_sum : ∀ m (u v : Nat → Nat), sumNat m (fun i => u i + v i) = sumNat m u + sumNat m v := by
    intro m u v; induction m with
    | zero => simp [sumNat]
    | succ t ih => rw [sumNat, sumNat, sumNat, ih]; omega
  have hsum_g : sumNat (2 * N) g = cardOn N A * cardOn N A - cardOn N A := by
    have htot := sum_repAdd_eq_sq N A
    rw [sumNat_congr hrep_split, hadd_sum] at htot
    have hd : sumNat (2 * N) (fun i => if doubleSet A i then 1 else 0) = cardOn N A := cardOn_doubleSet N A
    rw [hd] at htot; omega
  have hsum_g2 : sumNat (2 * N) (fun s => g s * g s) = energyAdd N A - cardOn N A := by
    have htot : energyAdd N A = cardOn N A + sumNat (2 * N) (fun s => g s * g s) := by
      unfold energyAdd
      rw [sumNat_congr hrep2_split, hadd_sum]
      have hd : sumNat (2 * N) (fun i => if doubleSet A i then 1 else 0) = cardOn N A := cardOn_doubleSet N A
      rw [hd]
    omega
  have hsum_P : sumNat (2 * N) (fun s => if P s then 1 else 0) = cardOn (2 * N) (sumSet N A A) - cardOn N A := by
    dsimp only [P]; unfold cardOn at hcard_eq ⊢; omega
  rw [hsum_g, hsum_g2, hsum_P] at hcs
  exact hcs

/-- Third-moment additive energy `E_3(A) = ∑_{s < 2N} r_{A+A}(s)^3`. -/
def energy3Add (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat (2 * N) (fun s => repAdd N A s * repAdd N A s * repAdd N A s)

/-- Helper: integer Cauchy–Schwarz moment inequality `(∑ r^2)^2 ≤ (∑ r) * (∑ r^3)` for `r : Nat → Nat`. -/
private theorem sumNat_sq_sq_le_mul_cube (M : Nat) (r : Nat → Nat) :
    (sumNat M (fun s => r s * r s)) * (sumNat M (fun s => r s * r s)) ≤
    (sumNat M r) * (sumNat M (fun s => r s * r s * r s)) := by
  have hcast : ∀ k (g : Nat → Nat), (sumNat k g : Int) = sumInt k (fun i => (g i : Int)) := by
    intro k g; induction k with
    | zero => rfl
    | succ m ih => simp [sumNat, sumInt, ih]
  let f : Nat → Int := fun s => (r s : Int)
  -- 0 ≤ ∑_s ∑_t f s * f t * (f s - f t)^2 = 2 * (∑ f) * (∑ f^3) - 2 * (∑ f^2)^2
  have hdbl : 0 ≤ sumInt M (fun s => sumInt M (fun t => f s * f t * ((f s - f t) * (f s - f t)))) :=
    sumInt_nonneg (fun _ _ => sumInt_nonneg (fun _ _ =>
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (int_sq_nonneg _)))
  have hexp : sumInt M (fun s => sumInt M (fun t => f s * f t * ((f s - f t) * (f s - f t)))) =
      2 * ((sumInt M f) * (sumInt M (fun s => f s * f s * f s))) -
      2 * ((sumInt M (fun s => f s * f s)) * (sumInt M (fun s => f s * f s))) := by
    have hterm : ∀ s t, f s * f t * ((f s - f t) * (f s - f t)) =
        (f s * f s * f s) * f t + f s * (f t * f t * f t) - 2 * ((f s * f s) * (f t * f t)) := by
      intro s t
      have hsq : (f s - f t) * (f s - f t) = f s * f s + f t * f t - 2 * (f s * f t) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (f t) (f s)]; omega
      rw [hsq, Int.mul_sub, Int.mul_add]
      have h1 : f s * f t * (f s * f s) = (f s * f s * f s) * f t := by
        rw [Int.mul_assoc, Int.mul_comm (f t) (f s * f s), ← Int.mul_assoc, Int.mul_assoc (f s) (f s) (f s)]
      have h2 : f s * f t * (f t * f t) = f s * (f t * f t * f t) := by
        rw [Int.mul_assoc, Int.mul_assoc (f t) (f t) (f t)]
      have h3 : f s * f t * (2 * (f s * f t)) = 2 * ((f s * f s) * (f t * f t)) := by
        have hp : (f s * f t) * (f s * f t) = (f s * f s) * (f t * f t) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (f t) (f s) (f t), Int.mul_comm (f t) (f s),
              Int.mul_assoc (f s) (f t) (f t), ← Int.mul_assoc]
        rw [← Int.mul_assoc, Int.mul_comm (f s * f t) 2, Int.mul_assoc, hp]
      rw [h1, h2, h3]
    have hsplit : ∀ m (a b c : Nat → Int),
        sumInt m (fun k => a k + b k - c k) = sumInt m a + sumInt m b - sumInt m c := by
      intro m a b c; induction m with
      | zero => simp [sumInt]
      | succ k ih => rw [sumInt, sumInt, sumInt, sumInt, ih]; omega
    have hinner : ∀ s, s < M →
        sumInt M (fun t => f s * f t * ((f s - f t) * (f s - f t))) =
        (f s * f s * f s) * sumInt M f + f s * sumInt M (fun t => f t * f t * f t) -
        2 * ((f s * f s) * sumInt M (fun t => f t * f t)) := by
      intro s _
      rw [sumInt_congr (fun t _ => hterm s t), hsplit, sumInt_mul_left, sumInt_mul_left,
          sumInt_mul_left, sumInt_mul_left]
    rw [sumInt_congr hinner, hsplit, sumInt_mul_right, sumInt_mul_right, sumInt_mul_left, sumInt_mul_right]
    rw [Int.mul_comm (sumInt M (fun s => f s * f s * f s)) (sumInt M f)]
    omega
  have hint : (sumInt M (fun s => f s * f s)) * (sumInt M (fun s => f s * f s)) ≤
      (sumInt M f) * (sumInt M (fun s => f s * f s * f s)) := by omega
  have h1 : (sumNat M r : Int) = sumInt M f := hcast M r
  have h2 : (sumNat M (fun s => r s * r s) : Int) = sumInt M (fun s => f s * f s) := by
    rw [hcast]; exact sumInt_congr (fun s _ => by simp [f])
  have h3 : (sumNat M (fun s => r s * r s * r s) : Int) = sumInt M (fun s => f s * f s * f s) := by
    rw [hcast]; exact sumInt_congr (fun s _ => by simp [f])
  rw [← h1, ← h2, ← h3, ← Int.natCast_mul, ← Int.natCast_mul] at hint
  exact Int.ofNat_le.mp hint

/-- N065: Exact Third-Moment Additive Energy Floor (`|A|^6 ≤ |A + A|^2 · E_3(A)`):
    For EVERY `N : Nat` and subset `A` of `[0, N)`,
    `cardOn N A ^ 6 ≤ cardOn (2 * N) (sumSet N A A) ^ 2 * energy3Add N A`. -/
theorem n065_third_moment_energy_bound (N : Nat) (A : Nat → Bool) :
    cardOn N A ^ 6 ≤ cardOn (2 * N) (sumSet N A A) ^ 2 * energy3Add N A := by
  by_cases hA0 : cardOn N A = 0
  · rw [hA0]; simp
  · have hApos : 0 < cardOn N A := Nat.pos_of_ne_zero hA0
    have hsupp : ∀ s, s < 2 * N → sumSet N A A s = false → repAdd N A s = 0 := by
      intro s _ hsf
      unfold repAdd
      have h0 : sumNat N (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
      have hc : sumNat N (fun a => sumNat N (fun b => if A a && A b && decide (a + b = s) then 1 else 0)) =
          sumNat N (fun _ => 0) :=
        sumNat_congr (fun a ha => by
          have h0' : sumNat N (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
          have hc' : sumNat N (fun b => if A a && A b && decide (a + b = s) then 1 else 0) = sumNat N (fun _ => 0) :=
            sumNat_congr (fun b hb => by
              cases hcond : (A a && A b && decide (a + b = s))
              · rfl
              · exfalso
                have hst : sumSet N A A s = true := by
                  unfold sumSet; rw [List.any_eq_true]
                  refine ⟨a, List.mem_range.mpr ha, ?_⟩
                  rw [List.any_eq_true]
                  exact ⟨b, List.mem_range.mpr hb, hcond⟩
                rw [hst] at hsf; exact Bool.false_ne_true hsf.symm)
          exact Eq.trans hc' h0')
      exact Eq.trans hc h0
    have hcs1_0 := sumNat_filtered_sq_le (2 * N) (sumSet N A A) (repAdd N A)
    have hcs1_f : sumNat (2 * N) (fun i => if sumSet N A A i then repAdd N A i else 0) = sumNat (2 * N) (repAdd N A) :=
      sumNat_congr (fun i hi => by cases hsi : sumSet N A A i <;> simp [hsi, hsupp i hi])
    have hcs1_f2 : sumNat (2 * N) (fun i => if sumSet N A A i then repAdd N A i * repAdd N A i else 0) =
        sumNat (2 * N) (fun i => repAdd N A i * repAdd N A i) :=
      sumNat_congr (fun i hi => by cases hsi : sumSet N A A i <;> simp [hsi, hsupp i hi])
    rw [hcs1_f, hcs1_f2] at hcs1_0
    have hcs1 := hcs1_0
    rw [sum_repAdd_eq_sq] at hcs1
    have hcs2 := sumNat_sq_sq_le_mul_cube (2 * N) (repAdd N A)
    rw [sum_repAdd_eq_sq] at hcs2
    -- Let m = |A|, S = |A+A|, E = energyAdd, E3 = energy3Add
    let m := cardOn N A
    let S := cardOn (2 * N) (sumSet N A A)
    let E := energyAdd N A
    let E3 := energy3Add N A
    have h1 : (m * m) * (m * m) ≤ S * E := hcs1
    have h2 : E * E ≤ (m * m) * E3 := hcs2
    have hsq1 : ((m * m) * (m * m)) * ((m * m) * (m * m)) ≤ (S * E) * (S * E) :=
      Nat.mul_le_mul h1 h1
    have hre_SE : (S * E) * (S * E) = (S * S) * (E * E) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc E S E, Nat.mul_comm E S, Nat.mul_assoc S E E, ← Nat.mul_assoc]
    rw [hre_SE] at hsq1
    have hcomb : ((m * m) * (m * m)) * ((m * m) * (m * m)) ≤ (S * S) * ((m * m) * E3) :=
      Nat.le_trans hsq1 (Nat.mul_le_mul_left (S * S) h2)
    have hlhs : ((m * m) * (m * m)) * ((m * m) * (m * m)) = (m * m) * (m ^ 6) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    have hrhs : (S * S) * ((m * m) * E3) = (m * m) * (S ^ 2 * E3) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [← Nat.mul_assoc, Nat.mul_comm (S * S) (m * m), Nat.mul_assoc]
    rw [hlhs, hrhs] at hcomb
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos hApos hApos)

/-- Cross additive energy `E(A, B) = ∑_{d < 2N} r_{A-A}(d) * r_{B-B}(d)`. -/
def crossEnergy (N : Nat) (A B : Nat → Bool) : Nat :=
  sumNat (2 * N) (fun d => repDiff N A d * repDiff N B d)

/-- N066: Exact Cross-Energy Cauchy–Schwarz (`E(A, B)^2 ≤ E(A) · E(B)`):
    For EVERY `N : Nat` and subsets `A, B` of `[0, N)`,
    `crossEnergy N A B * crossEnergy N A B ≤ energyDiff N A * energyDiff N B`. -/
theorem n066_cross_energy_cauchy_schwarz (N : Nat) (A B : Nat → Bool) :
    crossEnergy N A B * crossEnergy N A B ≤ energyDiff N A * energyDiff N B := by
  have hcast : ∀ k (g : Nat → Nat), (sumNat k g : Int) = sumInt k (fun i => (g i : Int)) := by
    intro k g; induction k with
    | zero => rfl
    | succ m ih => simp [sumNat, sumInt, ih]
  have hcs := cauchy_schwarz_int (2 * N) (fun d => (repDiff N A d : Int)) (fun d => (repDiff N B d : Int))
  have h1 : (crossEnergy N A B : Int) = sumInt (2 * N) (fun d => (repDiff N A d : Int) * (repDiff N B d : Int)) := by
    unfold crossEnergy; rw [hcast]; exact sumInt_congr (fun _ _ => by simp)
  have h2 : (energyDiff N A : Int) = sumInt (2 * N) (fun d => (repDiff N A d : Int) * (repDiff N A d : Int)) := by
    unfold energyDiff; rw [hcast]; exact sumInt_congr (fun _ _ => by simp)
  have h3 : (energyDiff N B : Int) = sumInt (2 * N) (fun d => (repDiff N B d : Int) * (repDiff N B d : Int)) := by
    unfold energyDiff; rw [hcast]; exact sumInt_congr (fun _ _ => by simp)
  rw [← h1, ← h2, ← h3, ← Int.natCast_mul, ← Int.natCast_mul] at hcs
  exact Int.ofNat_le.mp hcs

/-- Fiber size `|{x < N | A x ∧ π x = y}|` and image indicator `π(A)`. -/
def fiberSize (N : Nat) (A : Nat → Bool) (pi : Nat → Nat) (y : Nat) : Nat :=
  sumNat N (fun x => if A x && decide (pi x = y) then 1 else 0)

def imgIndicator (N : Nat) (A : Nat → Bool) (pi : Nat → Nat) (y : Nat) : Bool :=
  (List.range N).any (fun x => A x && decide (pi x = y))

/-- N067: Exact Discrete Rényi-2 Collision / Fiber Projection Inequality:
    For ANY projection `pi : Nat → Nat` with `∀ x < N, pi x < M`,
    `|A|^2 ≤ |pi(A)| * ∑_{y < M} |A ∩ pi⁻¹(y)|^2` (exact PFR / entropy fibring primitive!). -/
theorem n067_renyi2_collision_projection_bound (N M : Nat) (A : Nat → Bool) (pi : Nat → Nat)
    (hpi : ∀ x, x < N → pi x < M) :
    cardOn N A * cardOn N A ≤
    cardOn M (imgIndicator N A pi) * sumNat M (fun y => fiberSize N A pi y * fiberSize N A pi y) := by
  have hsupp : ∀ y, y < M → imgIndicator N A pi y = false → fiberSize N A pi y = 0 := by
    intro y _ hif
    unfold fiberSize
    have h0 : sumNat N (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
    have hc : sumNat N (fun x => if A x && decide (pi x = y) then 1 else 0) = sumNat N (fun _ => 0) :=
      sumNat_congr (fun x hx => by
        cases hcond : (A x && decide (pi x = y))
        · rfl
        · exfalso
          have ht : imgIndicator N A pi y = true := by
            unfold imgIndicator; rw [List.any_eq_true]
            exact ⟨x, List.mem_range.mpr hx, hcond⟩
          rw [ht] at hif; exact Bool.false_ne_true hif.symm)
    exact Eq.trans hc h0
  have hcs0 := sumNat_filtered_sq_le M (imgIndicator N A pi) (fiberSize N A pi)
  have hcs_f : sumNat M (fun i => if imgIndicator N A pi i then fiberSize N A pi i else 0) = sumNat M (fiberSize N A pi) :=
    sumNat_congr (fun i hi => by cases hii : imgIndicator N A pi i <;> simp [hii, hsupp i hi])
  have hcs_f2 : sumNat M (fun i => if imgIndicator N A pi i then fiberSize N A pi i * fiberSize N A pi i else 0) =
      sumNat M (fun i => fiberSize N A pi i * fiberSize N A pi i) :=
    sumNat_congr (fun i hi => by cases hii : imgIndicator N A pi i <;> simp [hii, hsupp i hi])
  rw [hcs_f, hcs_f2] at hcs0
  have hcs := hcs0
  have htot : sumNat M (fiberSize N A pi) = cardOn N A := by
    unfold fiberSize cardOn
    rw [sumNat_swap]
    refine sumNat_congr (fun x hx => ?_)
    cases hAx : A x
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rw [sumNat_const, Nat.mul_zero]
    · simp only [Bool.true_and, ite_true]
      have hlt := hpi x hx
      have h1 : ∀ u, pi x < u → sumNat u (fun y => if decide (pi x = y) then 1 else 0) = 1 := by
        intro u; induction u with
        | zero => intro h; omega
        | succ t iht =>
          intro h; rw [sumNat]
          by_cases heq : pi x = t
          · have hz : sumNat t (fun y => if decide (pi x = y) then 1 else 0) = 0 := by
              have h0 : sumNat t (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
              have hc : sumNat t (fun y => if decide (pi x = y) then 1 else 0) = sumNat t (fun _ => 0) :=
                sumNat_congr (fun y hy => by have hf : decide (pi x = y) = false := decide_eq_false (by omega); rw [hf]; rfl)
              exact Eq.trans hc h0
            rw [hz, Nat.zero_add]
            have ht : decide (pi x = t) = true := decide_eq_true heq
            rw [ht]; rfl
          · have hf : decide (pi x = t) = false := decide_eq_false heq
            rw [hf]
            simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
            exact iht (by omega)
      exact h1 M hlt
  rw [htot] at hcs
  exact hcs

/-- Residue-mod-`m` convolution energy `E_{mod m}(A)`. -/
def modResidueConv (N m : Nat) (A : Nat → Bool) (s : Nat) : Nat :=
  sumNat m (fun r => fiberSize N A (fun x => x % m) r * fiberSize N A (fun x => x % m) (subMod m s r))

/-- N068: Exact Modular Fibring Energy Concentration (`|A|^4 ≤ m · E_{mod m}(A)`):
    For EVERY modulus `m > 0`, `N : Nat`, and subset `A` of `[0, N)`,
    `cardOn N A ^ 4 ≤ m * sumNat m (fun s => modResidueConv N m A s * modResidueConv N m A s)`. -/
theorem n068_padic_truncation_fibring_energy (N m : Nat) (hm : 0 < m) (A : Nat → Bool) :
    cardOn N A ^ 4 ≤ m * sumNat m (fun s => modResidueConv N m A s * modResidueConv N m A s) := by
  let c : Nat → Nat := fiberSize N A (fun x => x % m)
  have htot_c : sumNat m c = cardOn N A := by
    dsimp only [c]; unfold fiberSize cardOn
    rw [sumNat_swap]
    refine sumNat_congr (fun x _ => ?_)
    cases hAx : A x
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rw [sumNat_const, Nat.mul_zero]
    · simp only [Bool.true_and, ite_true]
      have hlt : x % m < m := Nat.mod_lt x hm
      have h1 : ∀ u, x % m < u → sumNat u (fun r => if decide (x % m = r) then 1 else 0) = 1 := by
        intro u; induction u with
        | zero => intro h; omega
        | succ t iht =>
          intro h; rw [sumNat]
          by_cases heq : x % m = t
          · have hz : sumNat t (fun r => if decide (x % m = r) then 1 else 0) = 0 := by
              have h0 : sumNat t (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
              have hc : sumNat t (fun r => if decide (x % m = r) then 1 else 0) = sumNat t (fun _ => 0) :=
                sumNat_congr (fun r hr => by have hf : decide (x % m = r) = false := decide_eq_false (by omega); rw [hf]; rfl)
              exact Eq.trans hc h0
            rw [hz, Nat.zero_add]
            have ht : decide (x % m = t) = true := decide_eq_true heq
            rw [ht]; rfl
          · have hf : decide (x % m = t) = false := decide_eq_false heq
            rw [hf]
            simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
            exact iht (by omega)
      exact h1 m hlt
  have hmass : sumNat m (modResidueConv N m A) = cardOn N A * cardOn N A := by
    unfold modResidueConv
    rw [sumNat_swap]
    have hinner : ∀ r, r < m →
        sumNat m (fun s => c r * c (subMod m s r)) = c r * cardOn N A := by
      intro r _
      rw [sumNat_mul_left]
      congr 1
      have hbij := sumNat_bij (N := m) (fun s => subMod m s r) (fun t => (t + r) % m) c
        (fun s _ => subMod_lt hm s r) (fun t _ => Nat.mod_lt _ hm)
        (fun s hs => add_subMod_cancel hm hs) (fun t ht => subMod_add_cancel hm ht)
      rw [hbij]
      exact htot_c
    change sumNat m (fun r => sumNat m (fun s => c r * c (subMod m s r))) = _
    rw [sumNat_congr hinner, sumNat_mul_right, htot_c]
  have hcs := sumNat_sq_le m (modResidueConv N m A)
  rw [hmass] at hcs
  have hp4 : cardOn N A ^ 4 = (cardOn N A * cardOn N A) * (cardOn N A * cardOn N A) := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  rwa [hp4]

/-- N069: Exact 4-AP-Free Paired-Difference Repulsion Bound:
    For EVERY 4-AP-free subset `A` of `[0, N)` and EVERY step `d > 0` with `3 * d ≤ N`,
    `cardOn (N - 3*d) (fun x => A x && A (x + d)) + cardOn (N - 3*d) (fun x => A (x + 2*d) && A (x + 3*d)) ≤ N - 3*d`. -/
theorem n069_4ap_free_paired_difference_repulsion (N d : Nat) (hd : 0 < d) (h3d : 3 * d ≤ N)
    (A : Nat → Bool) (hfree : ¬ hasKAPIn N 4 A) :
    cardOn (N - 3 * d) (fun x => A x && A (x + d)) +
      cardOn (N - 3 * d) (fun x => A (x + 2 * d) && A (x + 3 * d)) ≤ N - 3 * d := by
  unfold cardOn
  have hadd : ∀ m (f g : Nat → Nat), sumNat m f + sumNat m g = sumNat m (fun x => f x + g x) := by
    intro m f g; induction m with
    | zero => simp [sumNat]
    | succ t ih => rw [sumNat, sumNat, sumNat, ← ih]; omega
  rw [hadd]
  have hpt : ∀ x, x < N - 3 * d →
      (if A x && A (x + d) then 1 else 0) + (if A (x + 2 * d) && A (x + 3 * d) then 1 else 0) ≤ 1 := by
    intro x hx
    cases h0 : A x <;> cases h1 : A (x + d) <;> cases h2 : A (x + 2 * d) <;> cases h3 : A (x + 3 * d)
    all_goals try decide
    exfalso; apply hfree
    refine ⟨x, d, hd, by omega, ?_⟩
    intro j hj
    match j with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | 2 => simpa using h2
    | 3 => simpa using h3
    | r + 4 => omega
  have hle := sumNat_le hpt
  rwa [sumNat_const, Nat.mul_one] at hle

/-- N070: Exact Combined Sumset–Difference–Energy Uncertainty Inequality for 3-AP-Free Sets:
    For EVERY 3-AP-free subset `A` of `[0, N)`,
    `(|A|^2 - |A|)^4 ≤ (|A + A| - |A|) * (|A - A| - 1) * (E(A) - |A|) * (E(A) - |A|^2)`. -/
theorem n070_combined_sumset_diff_energy_uncertainty (N : Nat) (A : Nat → Bool)
    (hfree : ¬ hasKAPIn N 3 A) :
    (cardOn N A * cardOn N A - cardOn N A) ^ 4 ≤
    (cardOn (2 * N) (sumSet N A A) - cardOn N A) *
    (cardOn (2 * N) (diffSet N A A) - 1) *
    (energyAdd N A - cardOn N A) *
    (energyAdd N A - cardOn N A * cardOn N A) := by
  have hdiff := n063_off_zero_difference_energy_floor N A
  have hsum := (n064_3ap_free_restricted_sumset_split N A hfree).2
  rw [← n062_additive_energy_sum_eq_diff N A] at hdiff
  have hmul := Nat.mul_le_mul hsum hdiff
  have hlhs : (cardOn N A * cardOn N A - cardOn N A) ^ 4 =
      ((cardOn N A * cardOn N A - cardOn N A) * (cardOn N A * cardOn N A - cardOn N A)) *
      ((cardOn N A * cardOn N A - cardOn N A) * (cardOn N A * cardOn N A - cardOn N A)) := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  rw [← hlhs] at hmul
  let S := cardOn (2 * N) (sumSet N A A) - cardOn N A
  let D := cardOn (2 * N) (diffSet N A A) - 1
  let E1 := energyAdd N A - cardOn N A
  let E2 := energyAdd N A - cardOn N A * cardOn N A
  have hre : (S * E1) * (D * E2) = S * D * E1 * E2 := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc E1 D E2, Nat.mul_comm E1 D, Nat.mul_assoc D E1 E2,
        ← Nat.mul_assoc S D (E1 * E2), ← Nat.mul_assoc (S * D) E1 E2]
  rwa [hre] at hmul

end
end Frontier100.Part07
