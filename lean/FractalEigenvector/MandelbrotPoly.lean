import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mandelbrot Polynomials and Dominant Eigenvalues (`MandelbrotPoly.lean`)

Formalizes the Mandelbrot characteristic polynomials `C_n(λ)` and their
dominant real roots `ρ_n` from Section 2 of `vietes_formula.tex`:

* `mandelbrotPoly`: `C_0(λ) = 1`, `C_{n+1}(λ) = λ C_n(λ)^2 - 1` in `Polynomial ℝ`.
* `C n x`: evaluation `(mandelbrotPoly n).eval x`.
* `C_ge_one_of_two_le`: `C_n(λ) ≥ 1` for `λ ≥ 2`.
* `rho n`: largest real root `ρ_n` of `C_n` (for `n ≥ 1`).
* **Lemma 2.1**: `rho_one` (`ρ_1 = 1`), `rho_lt_rho_succ` (`ρ_n < ρ_{n+1}`),
  and `rho_lt_two` (`ρ_n < 2`).
* **Unconditional convergence**: `tendsto_rho_two` (`lim_{n → ∞} ρ_{n+1} = 2`),
  closing the empirical assumption in `vietes_formula.tex` (line 111).
* **Lemma 2.2**: `Ckn_pos` (`C_k(ρ_{n+1}) > 0` for `k ≤ n`).
-/

open Polynomial Filter Topology

namespace FractalEigenvector

/-- The Mandelbrot characteristic polynomial `C_n(λ) ∈ ℝ[λ]`,
    defined by `C_0 = 1` and `C_{n+1} = X * C_n^2 - 1`. -/
noncomputable def mandelbrotPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => X * (mandelbrotPoly n) ^ 2 - 1

/-- Real evaluation `C_n(x) = (mandelbrotPoly n).eval x`. -/
noncomputable def C (n : ℕ) (x : ℝ) : ℝ :=
  (mandelbrotPoly n).eval x

@[simp] theorem C_zero (x : ℝ) : C 0 x = 1 := by
  simp [C, mandelbrotPoly]

theorem C_succ (n : ℕ) (x : ℝ) : C (n + 1) x = x * (C n x) ^ 2 - 1 := by
  simp [C, mandelbrotPoly]

@[simp] theorem C_one (x : ℝ) : C 1 x = x - 1 := by
  simp [C_succ]

theorem C_two (x : ℝ) : C 2 x = x * (x - 1) ^ 2 - 1 := by
  simp [C_succ]

theorem continuous_C : ∀ n : ℕ, Continuous (C n)
  | 0 => by
    have : C 0 = fun _ => (1 : ℝ) := funext C_zero
    rw [this]
    exact continuous_const
  | n + 1 => by
    have : C (n + 1) = fun x => x * (C n x) ^ 2 - 1 := funext (C_succ n)
    rw [this]
    exact (continuous_id.mul ((continuous_C n).pow 2)).sub continuous_const

/-- Each `mandelbrotPoly n` is monic of degree `2^n - 1`. -/
theorem mandelbrotPoly_monic_and_natDegree :
    ∀ n : ℕ, (mandelbrotPoly n).Monic ∧ (mandelbrotPoly n).natDegree = 2 ^ n - 1
  | 0 => by simp [mandelbrotPoly]
  | n + 1 => by
    obtain ⟨hmon, hdeg⟩ := mandelbrotPoly_monic_and_natDegree n
    have hsq_mon : ((mandelbrotPoly n) ^ 2).Monic := hmon.pow 2
    have hX_mon : (X : Polynomial ℝ).Monic := monic_X
    have hmul_mon : (X * (mandelbrotPoly n) ^ 2).Monic := hX_mon.mul hsq_mon
    have hmul_deg : (X * (mandelbrotPoly n) ^ 2).natDegree = 2 ^ (n + 1) - 1 := by
      rw [hX_mon.natDegree_mul hsq_mon, natDegree_X, hmon.natDegree_pow, hdeg]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    have hlt : (1 : Polynomial ℝ).natDegree < (X * (mandelbrotPoly n) ^ 2).natDegree := by
      rw [natDegree_one, hmul_deg]
      have h2 : 2 ≤ 2 ^ (n + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hlt_deg : (1 : Polynomial ℝ).degree < (X * (mandelbrotPoly n) ^ 2).degree :=
      degree_lt_degree hlt
    refine ⟨?_, ?_⟩
    · rw [mandelbrotPoly]
      exact hmul_mon.sub_of_left hlt_deg
    · rw [mandelbrotPoly, natDegree_sub_eq_left_of_natDegree_lt hlt, hmul_deg]

theorem mandelbrotPoly_monic (n : ℕ) : (mandelbrotPoly n).Monic :=
  (mandelbrotPoly_monic_and_natDegree n).1

theorem mandelbrotPoly_ne_zero (n : ℕ) : mandelbrotPoly n ≠ 0 :=
  (mandelbrotPoly_monic n).ne_zero

/-- Lower bound (second half of Lemma 2.1): `C_n(x) ≥ 1` for all `x ≥ 2`. -/
theorem C_ge_one_of_two_le {x : ℝ} (hx : 2 ≤ x) : ∀ n : ℕ, 1 ≤ C n x
  | 0 => by simp
  | n + 1 => by
    have ih : 1 ≤ C n x := C_ge_one_of_two_le hx n
    have hsq : 1 ≤ (C n x) ^ 2 := by nlinarith
    rw [C_succ]
    nlinarith

theorem C_pos_of_two_le {x : ℝ} (hx : 2 ≤ x) (n : ℕ) : 0 < C n x :=
  lt_of_lt_of_le zero_lt_one (C_ge_one_of_two_le hx n)

theorem lt_two_of_C_eq_zero {n : ℕ} {x : ℝ} (hx : C n x = 0) : x < 2 := by
  by_contra h
  push Not at h
  linarith [C_ge_one_of_two_le h n]

/-- Every `C_n` for `n ≥ 1` has a real root (in fact in `[1, 2)`). -/
theorem exists_root_C : ∀ {n : ℕ}, 1 ≤ n → ∃ r : ℝ, C n r = 0
  | 0, h => by omega
  | 1, _ => ⟨1, by simp⟩
  | n + 2, _ => by
    obtain ⟨r, hr⟩ := exists_root_C (n := n + 1) (by omega)
    have hr2 : r ≤ 2 := le_of_lt (lt_two_of_C_eq_zero hr)
    have hfa : C (n + 2) r = -1 := by rw [C_succ, hr]; ring
    have hfb : 1 ≤ C (n + 2) 2 := C_ge_one_of_two_le le_rfl (n + 2)
    have h0 : (0 : ℝ) ∈ Set.Icc (C (n + 2) r) (C (n + 2) 2) := by
      constructor <;> linarith
    obtain ⟨r', _, hr'⟩ :=
      intermediate_value_Icc hr2 (continuous_C (n + 2)).continuousOn h0
    exact ⟨r', hr'⟩

/-- The finite set of real roots of `C_n` is nonempty for `n ≥ 1`. -/
theorem mandelbrotPoly_roots_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (mandelbrotPoly n).roots.toFinset.Nonempty := by
  obtain ⟨r, hr⟩ := exists_root_C hn
  refine ⟨r, ?_⟩
  rw [Multiset.mem_toFinset, mem_roots (mandelbrotPoly_ne_zero n)]
  exact hr

/-- The dominant (largest real) root `ρ_n` of `C_n` for `n ≥ 1` (and `0` for `n = 0`). -/
noncomputable def rho (n : ℕ) : ℝ :=
  if h : 1 ≤ n then
    (mandelbrotPoly n).roots.toFinset.max' (mandelbrotPoly_roots_nonempty h)
  else 0

theorem C_rho {n : ℕ} (hn : 1 ≤ n) : C n (rho n) = 0 := by
  have hdef : rho n = (mandelbrotPoly n).roots.toFinset.max' (mandelbrotPoly_roots_nonempty hn) := by
    simp [rho, hn]
  rw [hdef]
  have hmem := Finset.max'_mem _ (mandelbrotPoly_roots_nonempty hn)
  rw [Multiset.mem_toFinset, mem_roots (mandelbrotPoly_ne_zero n)] at hmem
  exact hmem

theorem le_rho_of_C_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : C n x = 0) :
    x ≤ rho n := by
  have hdef : rho n = (mandelbrotPoly n).roots.toFinset.max' (mandelbrotPoly_roots_nonempty hn) := by
    simp [rho, hn]
  rw [hdef]
  apply Finset.le_max'
  rw [Multiset.mem_toFinset, mem_roots (mandelbrotPoly_ne_zero n)]
  exact hx

/-- Lemma 2.1 (upper bound): `ρ_n < 2` for all `n ≥ 1`. -/
theorem rho_lt_two {n : ℕ} (hn : 1 ≤ n) : rho n < 2 :=
  lt_two_of_C_eq_zero (C_rho hn)

/-- `ρ_1 = 1`. -/
theorem rho_one : rho 1 = 1 := by
  have h0 : C 1 (rho 1) = 0 := C_rho le_rfl
  rw [C_one] at h0
  linarith

/-- Lemma 2.1 (strict monotonicity): `ρ_n < ρ_{n+1}` for all `n ≥ 1`. -/
theorem rho_lt_rho_succ {n : ℕ} (hn : 1 ≤ n) : rho n < rho (n + 1) := by
  have hfa : C (n + 1) (rho n) = -1 := by
    rw [C_succ, C_rho hn]; ring
  have hfb : 1 ≤ C (n + 1) 2 := C_ge_one_of_two_le le_rfl (n + 1)
  have hle : rho n ≤ 2 := le_of_lt (rho_lt_two hn)
  have h0 : (0 : ℝ) ∈ Set.Icc (C (n + 1) (rho n)) (C (n + 1) 2) := by
    constructor <;> linarith
  obtain ⟨r, ⟨hr_ge, _⟩, hr_root⟩ :=
    intermediate_value_Icc hle (continuous_C (n + 1)).continuousOn h0
  have hr_ne : r ≠ rho n := by
    intro heq
    rw [heq, hfa] at hr_root
    linarith
  have hr_gt : rho n < r := lt_of_le_of_ne hr_ge hr_ne.symm
  exact lt_of_lt_of_le hr_gt (le_rho_of_C_eq_zero (by omega) hr_root)

/-- `n ↦ ρ_{n+1}` is strictly increasing on `ℕ`. -/
theorem rho_succ_strictMono : StrictMono (fun n => rho (n + 1)) :=
  strictMono_nat_of_lt_succ (fun n => rho_lt_rho_succ (by omega))

theorem one_le_rho {n : ℕ} (hn : 1 ≤ n) : 1 ≤ rho n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [rho_one] using rho_succ_strictMono.monotone (Nat.zero_le m)

theorem rho_pos {n : ℕ} (hn : 1 ≤ n) : 0 < rho n :=
  lt_of_lt_of_le zero_lt_one (one_le_rho hn)

/-- For `x > ρ_n`, `C_n(x) > 0`. -/
theorem C_pos_of_rho_lt {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : rho n < x) : 0 < C n x := by
  by_cases hx2 : 2 ≤ x
  · exact C_pos_of_two_le hx2 n
  · push Not at hx2
    by_contra hle
    push Not at hle
    have h0 : (0 : ℝ) ∈ Set.Icc (C n x) (C n 2) := by
      constructor
      · exact hle
      · linarith [C_ge_one_of_two_le le_rfl n]
    obtain ⟨r, ⟨hr_ge, _⟩, hr_root⟩ :=
      intermediate_value_Icc (le_of_lt hx2) (continuous_C n).continuousOn h0
    have hr_le : r ≤ rho n := le_rho_of_C_eq_zero hn hr_root
    linarith

/-- Unconditional proof that `lim_{n → ∞} ρ_{n+1} = 2`.
    (In `vietes_formula.tex`, this was assumed from an empirical expansion.) -/
theorem tendsto_rho_two : Tendsto (fun n => rho (n + 1)) atTop (nhds 2) := by
  have hbdd : BddAbove (Set.range (fun n => rho (n + 1))) :=
    ⟨2, by rintro _ ⟨n, rfl⟩; exact le_of_lt (rho_lt_two (by omega))⟩
  have htend : Tendsto (fun n => rho (n + 1)) atTop (nhds (⨆ n, rho (n + 1))) :=
    tendsto_atTop_ciSup rho_succ_strictMono.monotone hbdd
  set L : ℝ := ⨆ n, rho (n + 1)
  have hL_eq : L = 2 := by
    have hL_le : L ≤ 2 :=
      ciSup_le (fun n => le_of_lt (rho_lt_two (by omega)))
    have h1_le_L : 1 ≤ L := by
      calc (1 : ℝ) = rho (0 + 1) := rho_one.symm
      _ ≤ L := le_ciSup hbdd 0
    have hrho_lt_L : ∀ n : ℕ, rho (n + 1) < L := fun n =>
      lt_of_lt_of_le (rho_succ_strictMono (Nat.lt_succ_self n)) (le_ciSup hbdd (n + 1))
    by_contra hne
    have hL_lt : L < 2 := lt_of_le_of_ne hL_le hne
    have hδ : 0 < 2 - L := by linarith
    have hC_pos : ∀ k : ℕ, 0 < C k L := by
      intro k
      cases k with
      | zero => simp
      | succ m => exact C_pos_of_rho_lt (by omega) (hrho_lt_L m)
    have hC_le : ∀ k : ℕ, C k L ≤ 1 - k * (2 - L) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk0 : 0 ≤ (k : ℝ) * (2 - L) := by positivity
        have hCk_le1 : C k L ≤ 1 := by linarith
        have hCk_pos : 0 < C k L := hC_pos k
        -- Exact algebraic identity: (1 + y - L y^2) - (2 - L) = (1 - y)(L(1 + y) - 1) ≥ 0
        have hstep : L * (C k L) ^ 2 - 1 ≤ C k L - (2 - L) := by
          have hnonneg : 0 ≤ (1 - C k L) * (L * (1 + C k L) - 1) :=
            mul_nonneg (by linarith) (by nlinarith)
          nlinarith
        rw [C_succ]
        push_cast
        linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 - L))
    have hk_mul : 1 < (k : ℝ) * (2 - L) := by
      rwa [div_lt_iff₀ hδ] at hk
    linarith [hC_pos k, hC_le k]
  rwa [hL_eq] at htend

/-- Auxiliary evaluation `C_{k,n} = C_k(ρ_{n+1})`. -/
noncomputable def Ckn (k n : ℕ) : ℝ :=
  C k (rho (n + 1))

/-- Lemma 2.2: `C_{k,n} > 0` for all `k ≤ n` (in particular for `1 ≤ k ≤ n`). -/
theorem Ckn_pos {k n : ℕ} (hkn : k ≤ n) : 0 < Ckn k n := by
  cases k with
  | zero => simp [Ckn]
  | succ m =>
    have hlt : rho (m + 1) < rho (n + 1) := rho_succ_strictMono (by omega)
    exact C_pos_of_rho_lt (by omega) hlt

end FractalEigenvector
