module

public import Frontier100.Core
public import Frontier100.Part02_HigherOrderGowersK4K5
public import Frontier100.Part03_AbelReciprocalThresholds
public import Frontier100.Part04_SharperLowerBoundsK3
public import Frontier100.Part05_SharperLowerBoundsK4K5
public import Frontier100.Part06_SharperUpperBoundsK3K4K5

@[expose] public section

/-!
# Pillar 9 (N081–N090): Sárközy Squares, Corners, Affine Symmetry & Maximal Inclusion

All 10 theorems are zero-Mathlib and 100% choice-free (`[propext, Quot.sound]`).
Includes:
- `N081`: Exact Sárközy `C_5` universal `2/5` density ceiling (`r_{0,y^2}(5) ≤ 2` + subadditive lift).
- `N082`: Exact quadratic-reciprocity mod 5 witness attaining `10/25 = 2/5` on `[0, 25)` and breaking at `26`.
- `N083`: Exact Ajtai–Szemerédi 2D corners-to-3AP projection (`N * |A| ≤ r_∠(2N)`).
- `N084`: Exact `(k-1)`-dimensional simplex-to-`k`-AP projection for all `k ≥ 3`.
- `N085`: Exact `Aff(Z/NZ)` symmetry invariance of cyclic `k`-AP counts.
- `N086`: Exact interval affine dilation/translation invariance of `k`-AP-freeness.
- `N087`: Exact maximality-under-inclusion of Stanley–Szekeres `isStanley m` for ALL `m`.
- `N088`: Exact maximality-under-inclusion of base-`p` omitted-digit sets `omitDigit p m` for ALL `p ≥ 2, m`.
- `N089`: Exact quotient-homomorphism fiber ceiling on `[0, M * Q)`.
- `N090`: Universal Bergelson–Leibman polynomial-progression subadditivity theorem.
-/

namespace Frontier100.Part09

open Frontier100
open Frontier100.Part02
open Frontier100.Part03
open Frontier100.Part04
open Frontier100.Part05
open Frontier100.Part06

section

/-- General shift-invariant polynomial-progression predicate on `[0, N)`:
    `∃ a y, 0 < y ∧ ∀ i < m, a + P i y < N ∧ A (a + P i y) = true`. -/
def hasPolyProgIn (N m : Nat) (P : Nat → Nat → Nat) (A : Nat → Bool) : Prop :=
  ∃ a y, 0 < y ∧ ∀ i, i < m → a + P i y < N ∧ A (a + P i y) = true

private theorem polyProg_shift {N off M m : Nat} {P : Nat → Nat → Nat} {A : Nat → Bool}
    (hsub : off + M ≤ N) (hfree : ¬ hasPolyProgIn N m P A) :
    ¬ hasPolyProgIn M m P (fun t => A (off + t)) := by
  intro ⟨a, y, hy, hall⟩
  apply hfree
  refine ⟨off + a, y, hy, fun i hi => ?_⟩
  have ⟨hlt, hA⟩ := hall i hi
  have hre : off + a + P i y = off + (a + P i y) := Nat.add_assoc off a (P i y)
  rw [hre]
  exact ⟨by omega, hA⟩

/-- N090 (proved first so `N081` can invoke it directly!):
    Universal Bergelson–Leibman Polynomial-Progression Subadditivity Theorem:
    For ANY shift-invariant pattern `P : Nat → Nat → Nat`, if every `P`-free subset of `[0, M)`
    has cardinality `≤ B`, then EVERY `P`-free subset `A` of `[0, N)` satisfies
    `cardOn N A ≤ (N / M) * B + (N % M)`. -/
theorem n090_polynomial_progression_subadditivity (M B m : Nat) (P : Nat → Nat → Nat)
    (hcap : ∀ S : Nat → Bool, ¬ hasPolyProgIn M m P S → cardOn M S ≤ B)
    (N : Nat) (A : Nat → Bool) (hfree : ¬ hasPolyProgIn N m P A) :
    cardOn N A ≤ (N / M) * B + (N % M) := by
  have hblocks : ∀ q (S : Nat → Bool), ¬ hasPolyProgIn (q * M) m P S → cardOn (q * M) S ≤ q * B := by
    intro q
    induction q with
    | zero => intro S _; simp [cardOn, sumNat]
    | succ t ih =>
      intro S hfr
      have hmul : (t + 1) * M = t * M + M := by rw [Nat.add_mul, Nat.one_mul]
      unfold cardOn
      rw [hmul, sumNat_add_split]
      have hprev_free : ¬ hasPolyProgIn (t * M) m P S := by
        intro ⟨a, y, hy, hall⟩
        exact hfr ⟨a, y, hy, fun i hi => ⟨by have := (hall i hi).1; omega, (hall i hi).2⟩⟩
      have h1 : cardOn (t * M) S ≤ t * B := ih S hprev_free
      have h2 : cardOn M (fun r => S (t * M + r)) ≤ B := hcap _ (polyProg_shift (by omega) hfr)
      have hrhs : (t + 1) * B = t * B + B := by rw [Nat.add_mul, Nat.one_mul]
      rw [hrhs]
      exact Nat.add_le_add h1 h2
  have hdiv : (N / M) * M + N % M = N := by rw [Nat.mul_comm]; exact Nat.div_add_mod N M
  unfold cardOn
  conv => lhs; arg 1; rw [← hdiv]
  rw [sumNat_add_split]
  have hq_free : ¬ hasPolyProgIn ((N / M) * M) m P A := by
    intro ⟨a, y, hy, hall⟩
    exact hfree ⟨a, y, hy, fun i hi => ⟨by have := (hall i hi).1; omega, (hall i hi).2⟩⟩
  have h1 := hblocks (N / M) A hq_free
  have h2 : sumNat (N % M) (fun t => if A ((N / M) * M + t) then 1 else 0) ≤ N % M := by
    have hle := sumNat_le (n := N % M) (f := fun t => if A ((N / M) * M + t) then 1 else 0) (g := fun _ => 1)
      (fun t _ => by cases A ((N / M) * M + t) <;> decide)
    rwa [sumNat_const, Nat.mul_one] at hle
  exact Nat.add_le_add h1 h2

/-- Sárközy square-difference pattern `{0, y^2}`. -/
def sqPattern (i y : Nat) : Nat := if i = 0 then 0 else y * y

def hasSqDiffIn (N : Nat) (A : Nat → Bool) : Prop :=
  hasPolyProgIn N 2 sqPattern A

/-- Exact `C_5` independence bound: every square-difference-free subset of `[0, 5)` has size `≤ 2`. -/
private theorem sarkozy_c5_bound (A : Nat → Bool) (hfree : ¬ hasSqDiffIn 5 A) :
    cardOn 5 A ≤ 2 := by
  have hno_edge : ∀ a y, 0 < y → a + y * y < 5 → A a = true → A (a + y * y) = true → False := by
    intro a y hy hlt h1 h2
    apply hfree
    refine ⟨a, y, hy, fun i hi => ?_⟩
    match i with
    | 0 => simp [sqPattern]; exact ⟨by omega, h1⟩
    | 1 => simp [sqPattern]; exact ⟨hlt, h2⟩
    | r + 2 => omega
  have h01 : A 0 = true → A 1 = true → False := hno_edge 0 1 (by omega) (by omega)
  have h12 : A 1 = true → A 2 = true → False := hno_edge 1 1 (by omega) (by omega)
  have h23 : A 2 = true → A 3 = true → False := hno_edge 2 1 (by omega) (by omega)
  have h34 : A 3 = true → A 4 = true → False := hno_edge 3 1 (by omega) (by omega)
  have h04 : A 0 = true → A 4 = true → False := hno_edge 0 2 (by omega) (by omega)
  unfold cardOn; simp only [sumNat, Nat.zero_add]
  cases hA0 : A 0 <;> cases hA1 : A 1 <;> cases hA2 : A 2 <;> cases hA3 : A 3 <;> cases hA4 : A 4
  all_goals first
    | decide
    | exact False.elim (h01 hA0 hA1)
    | exact False.elim (h12 hA1 hA2)
    | exact False.elim (h23 hA2 hA3)
    | exact False.elim (h34 hA3 hA4)
    | exact False.elim (h04 hA0 hA4)

/-- N081: Exact Sárközy `C_5` Universal `2/5` Ceiling:
    For EVERY `N : Nat` and EVERY square-difference-free subset `A` of `[0, N)`,
    `cardOn N A ≤ (N / 5) * 2 + (N % 5)` (and `5 * cardOn N A ≤ 2 * N + 3 * (N % 5)`). -/
theorem n081_sarkozy_c5_universal_two_fifths_ceiling (N : Nat) (A : Nat → Bool)
    (hfree : ¬ hasSqDiffIn N A) :
    cardOn N A ≤ (N / 5) * 2 + (N % 5) ∧ 5 * cardOn N A ≤ 2 * N + 3 * (N % 5) := by
  have h := n090_polynomial_progression_subadditivity 5 2 2 sqPattern sarkozy_c5_bound N A hfree
  refine ⟨h, ?_⟩
  have hdiv : 5 * (N / 5) + N % 5 = N := Nat.div_add_mod N 5
  omega

/-- Quadratic-reciprocity mod-5 Sárközy witness `P5 = {x | x % 5 ∈ {0, 2}}`. -/
def sarkozyP5 (x : Nat) : Bool := decide (x % 5 = 0 ∨ x % 5 = 2)

/-- N082: Exact Quadratic-Reciprocity Mod 5 Sharpness Witness (`N = 25` Sharp, Broken at `N = 26`):
    (1) `cardOn 25 sarkozyP5 = 10` (exact `10/25 = 2/5` matching `N081`!),
    (2) `¬ hasSqDiffIn 25 sarkozyP5`, AND
    (3) `hasSqDiffIn 26 sarkozyP5` (broken at the very next integer by `0 + 5^2 = 25`)! -/
theorem n082_sarkozy_qr_mod5_sharpness_N25 :
    cardOn 25 sarkozyP5 = 10 ∧ ¬ hasSqDiffIn 25 sarkozyP5 ∧ hasSqDiffIn 26 sarkozyP5 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro ⟨a, y, hy, hall⟩
    have ⟨_, h0⟩ := hall 0 (by omega)
    have ⟨hlt, h1⟩ := hall 1 (by omega)
    simp only [sqPattern, ite_true, Nat.add_zero] at h0
    simp only [sqPattern, show ¬(1 = 0) from by omega, ite_false] at hlt h1
    unfold sarkozyP5 at h0 h1
    rw [decide_eq_true_eq] at h0 h1
    have hy5 : y < 5 := by
      by_cases hge : 5 ≤ y
      · have := Nat.mul_le_mul hge hge; omega
      · omega
    have hsq_mod : (y * y) % 5 = 1 ∨ (y * y) % 5 = 4 := by
      match y with
      | 0 => omega
      | 1 | 2 | 3 | 4 => decide
      | _ + 5 => omega
    have hadd_mod : (a + y * y) % 5 = (a % 5 + (y * y) % 5) % 5 := Nat.add_mod a (y * y) 5
    rcases h0 with ha | ha <;> rcases hsq_mod with hs | hs <;>
      (rw [ha, hs] at hadd_mod; omega)
  · refine ⟨0, 5, by omega, fun i hi => ?_⟩
    match i with
    | 0 => simp [sqPattern, sarkozyP5]
    | 1 => simp [sqPattern, sarkozyP5]
    | r + 2 => omega

/-- 2D corner predicate on `[0, M) × [0, M)`. -/
def hasCorner2D (M : Nat) (B : Nat → Nat → Bool) : Prop :=
  ∃ x y d, 0 < d ∧ x + d < M ∧ y + d < M ∧
    B x y = true ∧ B (x + d) y = true ∧ B x (y + d) = true

/-- Ajtai–Szemerédi 2D diagonal lift of `A ⊆ [0, N)` into `[0, 2*N) × [0, 2*N)`:
    `B(x, y) = (x < N ∧ x ≤ y ∧ y < x + N ∧ A (y - x))`. -/
def cornerLift2D (N : Nat) (A : Nat → Bool) (x y : Nat) : Bool :=
  decide (x < N ∧ x ≤ y ∧ y < x + N) && A (y - x)

/-- N083: Exact Ajtai–Szemerédi 2D Corners-to-3AP Projection Theorem (`N * |A| ≤ r_∠(2N)`):
    If `A` is 3-AP-free on `[0, N)`, then `cornerLift2D N A` is 2D corner-free on `[0, 2*N) × [0, 2*N)`
    and has exact 2D cardinality `N * cardOn N A`! -/
theorem n083_ajtai_szemeredi_2d_corners_to_3ap (N : Nat) (A : Nat → Bool)
    (hfree : ¬ hasKAPIn N 3 A) :
    sumNat (2 * N) (fun x => sumNat (2 * N) (fun y => if cornerLift2D N A x y then 1 else 0)) =
      N * cardOn N A ∧
    ¬ hasCorner2D (2 * N) (cornerLift2D N A) := by
  constructor
  · have h2N : 2 * N = N + N := Nat.two_mul N
    conv => lhs; arg 1; rw [h2N]
    rw [sumNat_add_split]
    have hhi_x : sumNat N (fun t => sumNat (2 * N) (fun y => if cornerLift2D N A (N + t) y then 1 else 0)) = 0 := by
      have h0 : sumNat N (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
      have hc : sumNat N (fun t => sumNat (2 * N) (fun y => if cornerLift2D N A (N + t) y then 1 else 0)) =
          sumNat N (fun _ => 0) :=
        sumNat_congr (fun t _ => by
          have h0' : sumNat (2 * N) (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
          have hc' : sumNat (2 * N) (fun y => if cornerLift2D N A (N + t) y then 1 else 0) = sumNat (2 * N) (fun _ => 0) :=
            sumNat_congr (fun y _ => by
              unfold cornerLift2D
              have hf : decide (N + t < N ∧ N + t ≤ y ∧ y < N + t + N) = false := decide_eq_false (by omega)
              rw [hf]; rfl)
          exact Eq.trans hc' h0')
      exact Eq.trans hc h0
    rw [hhi_x, Nat.add_zero]
    have hrow : ∀ x, x < N →
        sumNat (2 * N) (fun y => if cornerLift2D N A x y then 1 else 0) = cardOn N A := by
      intro x hx
      -- Split [0, 2*N) = [0, x) + [x, x + N) + [x + N, 2*N)!
      have hsp1 : 2 * N = x + (N + (N - x)) := by omega
      conv => lhs; arg 1; rw [hsp1]
      rw [sumNat_add_split, sumNat_add_split]
      have hlo : sumNat x (fun y => if cornerLift2D N A x y then 1 else 0) = 0 := by
        have h0 : sumNat x (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
        have hc : sumNat x (fun y => if cornerLift2D N A x y then 1 else 0) = sumNat x (fun _ => 0) :=
          sumNat_congr (fun y hy => by
            unfold cornerLift2D
            have hf : decide (x < N ∧ x ≤ y ∧ y < x + N) = false := decide_eq_false (by omega)
            rw [hf]; rfl)
        exact Eq.trans hc h0
      have hhi : sumNat (N - x) (fun t => if cornerLift2D N A x (x + (N + t)) then 1 else 0) = 0 := by
        have h0 : sumNat (N - x) (fun _ => 0) = 0 := by rw [sumNat_const, Nat.mul_zero]
        have hc : sumNat (N - x) (fun t => if cornerLift2D N A x (x + (N + t)) then 1 else 0) = sumNat (N - x) (fun _ => 0) :=
          sumNat_congr (fun t _ => by
            unfold cornerLift2D
            have hf : decide (x < N ∧ x ≤ x + (N + t) ∧ x + (N + t) < x + N) = false := decide_eq_false (by omega)
            rw [hf]; rfl)
        exact Eq.trans hc h0
      have hmid : sumNat N (fun a => if cornerLift2D N A x (x + a) then 1 else 0) = cardOn N A := by
        unfold cardOn
        refine sumNat_congr (fun a ha => ?_)
        unfold cornerLift2D
        have ht : decide (x < N ∧ x ≤ x + a ∧ x + a < x + N) = true :=
          decide_eq_true ⟨hx, by omega, by omega⟩
        have hsub : x + a - x = a := by omega
        rw [ht, hsub]; rfl
      rw [hlo, hhi, hmid]; omega
    rw [sumNat_congr hrow, sumNat_const]
  · intro ⟨x, y, d, hd, _, _, h0, hx, hy⟩
    unfold cornerLift2D at h0 hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 hx hy
    apply hfree
    refine ⟨y - (x + d), d, hd, by omega, ?_⟩
    intro j hj
    match j with
    | 0 => simpa using hx.2
    | 1 => have h1 : y - (x + d) + 1 * d = y - x := by omega
           rw [h1]; exact h0.2
    | 2 => have h2 : y - (x + d) + 2 * d = y + d - x := by omega
           rw [h2]; exact hy.2
    | r + 3 => omega

/-- Weighted linear projection `φ_m(v) = ∑_{i<m} (i + 1) * v_i` mapping `(k-1)`-simplices to `k`-APs. -/
def simplexProj (m : Nat) (v : Nat → Nat) : Nat :=
  sumNat m (fun i => (i + 1) * v i)

/-- Standard unit shift `v + d * e_t`. -/
def shiftCoord (v : Nat → Nat) (t d : Nat) (i : Nat) : Nat :=
  if i = t then v i + d else v i

private theorem simplexProj_shiftCoord {m t d : Nat} (ht : t < m) (v : Nat → Nat) :
    simplexProj m (shiftCoord v t d) = simplexProj m v + (t + 1) * d := by
  unfold simplexProj
  induction m with
  | zero => omega
  | succ r ih =>
    rw [sumNat, sumNat]
    by_cases htr : t = r
    · subst htr
      have hprev : sumNat t (fun i => (i + 1) * shiftCoord v t d i) = sumNat t (fun i => (i + 1) * v i) :=
        sumNat_congr (fun i hi => by unfold shiftCoord; split <;> first | omega | rfl)
      rw [hprev]
      unfold shiftCoord
      simp only [ite_true, Nat.mul_add]
      omega
    · have hlt : t < r := by omega
      have hlast : shiftCoord v t d r = v r := by
        unfold shiftCoord; split <;> first | omega | rfl
      rw [hlast, ih hlt]
      omega

/-- N084: Exact Higher-Dimensional `(k - 1)`-Simplex-to-`k`-AP Projection (Ajtai–Szemerédi / Solymosi):
    If `A` is `k`-AP-free on `[0, N)` (`k ≥ 2`), then NO non-trivial axis-aligned `(k - 1)`-simplex
    `{v} ∪ {v + d·e_i | i < k - 1}` can have all `k` vertices map under `simplexProj (k - 1)` into `A ∩ [0, N)`! -/
theorem n084_higher_dim_simplex_to_kap (N k : Nat) (hk : 2 ≤ k) (A : Nat → Bool)
    (hfree : ¬ hasKAPIn N k A) (v : Nat → Nat) (d : Nat) (hd : 0 < d)
    (_hbase_lt : simplexProj (k - 1) v < N) (hbase_A : A (simplexProj (k - 1) v) = true)
    (hvert : ∀ i, i < k - 1 →
      simplexProj (k - 1) (shiftCoord v i d) < N ∧ A (simplexProj (k - 1) (shiftCoord v i d)) = true) :
    False := by
  apply hfree
  refine ⟨simplexProj (k - 1) v, d, hd, ?_, ?_⟩
  · have hlast := (hvert (k - 2) (by omega)).1
    rw [simplexProj_shiftCoord (by omega : k - 2 < k - 1)] at hlast
    have hk1 : k - 2 + 1 = k - 1 := by omega
    rwa [hk1] at hlast
  · intro j hj
    cases j with
    | zero => simpa using hbase_A
    | succ r =>
      have hr : r < k - 1 := by omega
      have h := (hvert r hr).2
      rwa [simplexProj_shiftCoord hr] at h

/-- N085: Exact Affine Group `Aff(Z/NZ)` Symmetry Invariance of Cyclic `k`-AP Counts:
    For EVERY `N > 1`, `k`, and `a, b` with `Nat.gcd a N = 1`, the affine permutation
    `σ(x) = (a * x + b) % N` preserves BOTH cardinality AND `cyclicKAPCount N k` identically! -/
theorem n085_affine_group_cyclic_kap_invariance (N k a b : Nat) (hN : 1 < N)
    (hcop : Nat.gcd a N = 1) (A : Nat → Bool) :
    let A' : Nat → Bool := fun x => A ((a * x + b) % N)
    cardOn N A' = cardOn N A ∧ cyclicKAPCount N k A' = cyclicKAPCount N k A := by
  have hNpos : 0 < N := by omega
  let inv := modInv a N
  let f : Nat → Nat := fun x => (a * x + b) % N
  let g : Nat → Nat := fun y => (inv * subMod N y b) % N
  have hfg : ∀ x, x < N → g (f x) = x := by
    intro x hx
    dsimp only [f, g, inv]
    have hsub : subMod N ((a * x + b) % N) b = (a * x) % N := by
      apply subMod_eq_of_int_emod hNpos
      rw [Int.natCast_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, Int.natCast_add]
      congr 1; omega
    rw [hsub]
    exact mul_modInv_cancel hN hcop hx
  have hgf : ∀ y, y < N → f (g y) = y := by
    intro y hy
    dsimp only [f, g, inv]
    have hmul : (a * ((modInv a N * subMod N y b) % N)) % N = subMod N y b :=
      mul_modInv_cancel_right hN hcop (subMod_lt hNpos y b)
    rw [Nat.add_mod, hmul]
    have hsm : (subMod N y b) % N = subMod N y b := Nat.mod_eq_of_lt (subMod_lt hNpos y b)
    rw [← hsm, ← Nat.add_mod]
    exact add_subMod_cancel hNpos hy
  constructor
  · unfold cardOn
    exact sumNat_bij (N := N) f g (fun y => if A y then 1 else 0)
      (fun _ _ => Nat.mod_lt _ hNpos) (fun _ _ => Nat.mod_lt _ hNpos) hfg hgf
  · unfold cyclicKAPCount
    -- Bijection on x via f, and on d via d ↦ (a * d) % N!
    have hinner : ∀ x, x < N →
        sumNat N (fun d => if isCyclicKAPAt N k (fun z => A (f z)) x d then 1 else 0) =
        sumNat N (fun d' => if isCyclicKAPAt N k A (f x) d' then 1 else 0) := by
      intro x _
      have hbij := sumNat_bij (N := N) (fun d => (a * d) % N) (fun d' => (inv * d') % N)
        (fun d' => if isCyclicKAPAt N k A (f x) d' then 1 else 0)
        (fun _ _ => Nat.mod_lt _ hNpos) (fun _ _ => Nat.mod_lt _ hNpos)
        (fun d hd => mul_modInv_cancel hN hcop hd) (fun d' hd' => mul_modInv_cancel_right hN hcop hd')
      rw [← hbij]
      refine sumNat_congr (fun d _ => ?_)
      have hkap_eq : isCyclicKAPAt N k (fun z => A (f z)) x d = isCyclicKAPAt N k A (f x) ((a * d) % N) := by
        unfold isCyclicKAPAt
        congr 1; funext j; congr 1
        dsimp only [f]
        -- Show (a * ((x + j * d) % N) + b) % N = ((a * x + b) % N + j * ((a * d) % N)) % N
        have h1 : (a * ((x + j * d) % N) + b) % N = (a * (x + j * d) + b) % N := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        have h2 : ((a * x + b) % N + j * ((a * d) % N)) % N = (a * x + b + j * (a * d)) % N := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod j, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        rw [h1, h2]
        have hre : a * (x + j * d) + b = a * x + b + j * (a * d) := by
          rw [Nat.mul_add]
          have h3 : a * (j * d) = j * (a * d) := by
            rw [← Nat.mul_assoc, Nat.mul_comm a j, Nat.mul_assoc]
          omega
        rw [hre]
      rw [hkap_eq]
    rw [sumNat_congr hinner]
    exact sumNat_bij (N := N) f g
      (fun y => sumNat N (fun d' => if isCyclicKAPAt N k A y d' then 1 else 0))
      (fun _ _ => Nat.mod_lt _ hNpos) (fun _ _ => Nat.mod_lt _ hNpos) hfg hgf

/-- N086: Exact Interval Affine Dilation & Translation Invariance of `k`-AP-Freeness:
    If `A` is `k`-AP-free on `[0, N)`, then for EVERY `a, s, M` with `0 < s` and `a + (M - 1)*s < N`
    (when `M > 0`), the dilated slice `fun t => A (a + t * s)` is `k`-AP-free on `[0, M)`. -/
theorem n086_interval_translation_scaling_symmetry (N M k a s : Nat) (hs : 0 < s)
    (hfit : ∀ t, t < M → a + t * s < N) (A : Nat → Bool) (hfree : ¬ hasKAPIn N k A) :
    ¬ hasKAPIn M k (fun t => A (a + t * s)) := by
  intro ⟨x, d, hd, hlt, hall⟩
  apply hfree
  refine ⟨a + x * s, d * s, Nat.mul_pos hd hs, ?_, ?_⟩
  · have hlast := hfit (x + (k - 1) * d) hlt
    rw [Nat.add_mul, Nat.mul_assoc] at hlast
    omega
  · intro j hj
    have h := hall j hj
    have hre : a + x * s + j * (d * s) = a + (x + j * d) * s := by
      rw [Nat.add_mul, Nat.mul_assoc]; omega
    rwa [hre]

/-- Helper constructing the `p`-AP `(base, base + step, ..., x)` inside `omitDigit p m ∪ {x}`
    for any `x < p^m` outside `omitDigit p m`. -/
private theorem omitDigit_maximal_aux (p : Nat) (hp : 2 ≤ p) :
    ∀ m x, x < p ^ m → omitDigit p m x = false →
    ∃ base step, 0 < step ∧ base + (p - 1) * step = x ∧
      ∀ j, j < p - 1 → omitDigit p m (base + j * step) = true := by
  have hp_pos : 0 < p := by omega
  intro m
  induction m with
  | zero =>
    intro x hx hfalse
    have hx0 : x = 0 := by
      have h1 : p ^ 0 = 1 := rfl
      omega
    subst hx0
    change true = false at hfalse
    exact False.elim (Bool.false_ne_true hfalse.symm)
  | succ k ih =>
    intro x hx hfalse
    have hpow : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hq_lt : x / p < p ^ k := by
      have : x < p * p ^ k := by omega
      exact nat_div_lt_of_lt_mul hp_pos this
    have hdiv_x : p * (x / p) + x % p = x := Nat.div_add_mod x p
    have hr_lt : x % p < p := Nat.mod_lt x hp_pos
    unfold omitDigit at hfalse
    cases htail : omitDigit p k (x / p)
    · -- Tail `x / p` already fails `omitDigit p k` -> lift `(b', s')` from IH!
      rcases ih (x / p) hq_lt htail with ⟨b', s', hs'_pos, heq', hall'⟩
      by_cases hr_last : x % p = p - 1
      · -- Both least digit AND tail fail: set `base = p * b'`, `step = p * s' + 1`!
        refine ⟨p * b', p * s' + 1, by omega, ?_, ?_⟩
        · have hre : p * b' + (p - 1) * (p * s' + 1) = p * (b' + (p - 1) * s') + (p - 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
            have h1 : (p - 1) * (p * s') = p * ((p - 1) * s') := by
              rw [← Nat.mul_assoc, Nat.mul_comm (p - 1) p, Nat.mul_assoc]
            omega
          rw [hre, heq', ← hr_last]; exact hdiv_x
        · intro j hj
          unfold omitDigit
          rw [Bool.and_eq_true, decide_eq_true_eq]
          have hre : p * b' + j * (p * s' + 1) = p * (b' + j * s') + j := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
            have h1 : j * (p * s') = p * (j * s') := by
              rw [← Nat.mul_assoc, Nat.mul_comm j p, Nat.mul_assoc]
            omega
          rw [hre]
          have hjp : j < p := by omega
          have hm : (p * (b' + j * s') + j) % p = j := by
            rw [Nat.add_comm, Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjp]
          have hd : (p * (b' + j * s') + j) / p = b' + j * s' := by
            rw [Nat.add_comm, Nat.mul_comm p, Nat.add_mul_div_right _ _ hp_pos,
                Nat.div_eq_of_lt hjp, Nat.zero_add]
          rw [hm, hd]
          exact ⟨hj, hall' j hj⟩
      · -- Least digit `< p - 1`, tail fails: keep least digit fixed (`base = p * b' + x % p`, `step = p * s'`)!
        refine ⟨p * b' + x % p, p * s', Nat.mul_pos hp_pos hs'_pos, ?_, ?_⟩
        · have hre : p * b' + x % p + (p - 1) * (p * s') = p * (b' + (p - 1) * s') + x % p := by
            rw [Nat.mul_add]
            have h1 : (p - 1) * (p * s') = p * ((p - 1) * s') := by
              rw [← Nat.mul_assoc, Nat.mul_comm (p - 1) p, Nat.mul_assoc]
            omega
          rw [hre, heq']; exact hdiv_x
        · intro j hj
          unfold omitDigit
          rw [Bool.and_eq_true, decide_eq_true_eq]
          have hre : p * b' + x % p + j * (p * s') = p * (b' + j * s') + x % p := by
            rw [Nat.mul_add]
            have h1 : j * (p * s') = p * (j * s') := by
              rw [← Nat.mul_assoc, Nat.mul_comm j p, Nat.mul_assoc]
            omega
          rw [hre]
          have hm : (p * (b' + j * s') + x % p) % p = x % p := by
            rw [Nat.add_comm, Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          have hd : (p * (b' + j * s') + x % p) / p = b' + j * s' := by
            rw [Nat.add_comm, Nat.mul_comm p, Nat.add_mul_div_right _ _ hp_pos,
                Nat.div_eq_of_lt hr_lt, Nat.zero_add]
          rw [hm, hd]
          exact ⟨by omega, hall' j hj⟩
    · -- Only the least digit `x % p` equals `p - 1`! Take `base = p * (x / p)`, `step = 1`!
      rw [htail, Bool.and_true] at hfalse
      have hr_eq : x % p = p - 1 := by
        cases hlt : Nat.decLt (x % p) (p - 1) with
        | isTrue ht =>
          have htr : decide (x % p < p - 1) = true := decide_eq_true ht
          rw [htr] at hfalse; exact False.elim (Bool.false_ne_true hfalse.symm)
        | isFalse hf => omega
      refine ⟨p * (x / p), 1, by omega, by omega, ?_⟩
      intro j hj
      unfold omitDigit
      rw [Bool.and_eq_true, decide_eq_true_eq]
      have hjp : j < p := by omega
      have hmul1 : j * 1 = j := Nat.mul_one j
      rw [hmul1]
      have hm : (p * (x / p) + j) % p = j := by
        rw [Nat.add_comm, Nat.mul_comm p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjp]
      have hd : (p * (x / p) + j) / p = x / p := by
        rw [Nat.add_comm, Nat.mul_comm p, Nat.add_mul_div_right _ _ hp_pos,
            Nat.div_eq_of_lt hjp, Nat.zero_add]
      rw [hm, hd]
      exact ⟨hj, htail⟩

/-- N088 (proved before N087): Exact Maximality-Under-Inclusion of Base-`p` Omitted-Digit Sets:
    For EVERY `p ≥ 2`, `m : Nat`, and EVERY `x < p^m` outside `omitDigit p m`,
    inserting `x` into `omitDigit p m` IMMEDIATELY creates a non-trivial `p`-AP inside `[0, p^m)`! -/
theorem n088_maximal_inclusion_prime_omit_digit (p m x : Nat) (hp : 2 ≤ p)
    (hx : x < p ^ m) (hout : omitDigit p m x = false) :
    hasKAPIn (p ^ m) p (fun y => omitDigit p m y || decide (y = x)) := by
  rcases omitDigit_maximal_aux p hp m x hx hout with ⟨base, step, hstep, hend, hall⟩
  refine ⟨base, step, hstep, by omega, ?_⟩
  intro j hj
  rw [Bool.or_eq_true, decide_eq_true_eq]
  by_cases hlast : j = p - 1
  · right; rw [hlast]; exact hend
  · left; exact hall j (by omega)

/-- N087: Exact Maximality-Under-Inclusion of Stanley–Szekeres (`isStanley m`) for ALL `m`:
    For EVERY `m : Nat` and EVERY `x < 3^m` outside `isStanley m`,
    inserting `x` into `isStanley m` IMMEDIATELY creates a non-trivial 3-AP inside `[0, 3^m)`! -/
theorem n087_maximal_inclusion_stanley_base3 (m x : Nat)
    (hx : x < 3 ^ m) (hout : isStanley m x = false) :
    hasKAPIn (3 ^ m) 3 (fun y => isStanley m y || decide (y = x)) := by
  have heq : ∀ k y, isStanley k y = omitDigit 3 k y := by
    intro k; induction k with
    | zero => intro y; rfl
    | succ r ih => intro y; unfold isStanley omitDigit; rw [ih]
  rw [heq] at hout
  have h := n088_maximal_inclusion_prime_omit_digit 3 m x (by omega) hx hout
  rcases h with ⟨a, d, hd, hlt, hall⟩
  refine ⟨a, d, hd, hlt, fun j hj => ?_⟩
  have h1 := hall j hj
  dsimp only at h1 ⊢
  rwa [← heq m] at h1

/-- N089: Exact Quotient-Homomorphism Fiber Ceiling on `[0, M * Q)`:
    Under `π(x) = x % M`, if every `k`-AP-free subset of `[0, Q)` has cardinality `≤ B`,
    then EVERY `k`-AP-free subset `A` of `[0, M * Q)` satisfies `cardOn (M * Q) A ≤ M * B`. -/
theorem n089_homomorphism_fiber_kap_bound (M Q k B : Nat)
    (hcap : ∀ S : Nat → Bool, ¬ hasKAPIn Q k S → cardOn Q S ≤ B)
    (A : Nat → Bool) (hfree : ¬ hasKAPIn (M * Q) k A) :
    cardOn (M * Q) A ≤ M * B := by
  have ⟨hpart, hslice⟩ := n051_modular_residue_partition M Q k A
  rw [hpart]
  have hle : ∀ r, r < M → cardOn Q (fun q => A (M * q + r)) ≤ B :=
    fun r hr => hcap _ (hslice hfree r hr)
  have hsum := sumNat_le hle
  rwa [sumNat_const] at hsum

end
end Frontier100.Part09
