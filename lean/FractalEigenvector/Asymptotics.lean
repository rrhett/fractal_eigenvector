import FractalEigenvector.Convergence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantitative $\widetilde{O}(4^{-n})$ Asymptotic (`Asymptotics.lean`)

Proves the tightened error bound in eq. (15) of Calkin–Chan–Corless–Jeffrey–Lawrence
(*A Fractal Eigenvector*) and `vietes_formula.tex`:

$$x_{n+1,1}(\rho_{n+1}) = \frac{2^{n+1}}{\pi}\left(1 + O(n \cdot 4^{-n})\right).$$

Specifically, we prove completely unconditionally (for all `n ≥ 1`):
1. `two_sub_rho_lt_inv_four_pow`: `2 - ρ_{n+1} < 1 / 4^{n-1}` (two-pass bootstrap
   from the `3`-fold growth rate to the exact `4`-fold growth rate).
2. `V_sub_two_div_pi_le`: `0 < V_n - 2 / π ≤ π / (6 * 4^n)`.
3. `V_sub_B_le`: `0 < V_n - B_n ≤ 4 * n / 4^n`.
4. `abs_B_sub_two_div_pi_le`: `|B_n - 2 / π| ≤ 5 * n / 4^n`.
5. `abs_xLeading_rel_error_le`: `|x_{n+1,1}(ρ_{n+1}) / (2^{n+1} / π) - 1| ≤ 8 * n / 4^n`.
-/

namespace FractalEigenvector

/-- Union-bound lower bound for a product of `(1 - a_k)`:
    if `0 ≤ a_k ≤ 1` for `k ∈ s`, then `1 - ∑_{k ∈ s} a_k ≤ ∏_{k ∈ s} (1 - a_k)`. -/
private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hih : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) :=
      ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Geometric sum bound: `∑_{k=1}^{m} (1 / (4 * 3^k)) ≤ 1 / 8`. -/
private theorem sum_inv_four_mul_three_pow_le (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (1 / (4 * (3 : ℝ) ^ k)) ≤ 1 / 8 := by
  have haux : ∀ m : ℕ,
      ∑ k ∈ Finset.Icc 1 m, (1 / (4 * (3 : ℝ) ^ k)) =
      (1 / 8) * (1 - 1 / (3 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]
      have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h3]
      ring
  rw [haux m]
  have hpos : (0 : ℝ) ≤ 1 / (3 : ℝ) ^ m := by positivity
  linarith

/-- Sharp exponential convergence rate for the dominant root:
    `2 - ρ_{n+1} < 1 / 4^{n-1}` for all `n ≥ 1`. -/
theorem two_sub_rho_lt_inv_four_pow {n : ℕ} (hn : 1 ≤ n) :
    2 - rho (n + 1) < 1 / (4 : ℝ) ^ (n - 1) := by
  set ε : ℝ := 1 / (4 : ℝ) ^ (n - 1)
  set x : ℝ := 2 - ε
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    simp only [ε]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hx_lt2 : x < 2 := by linarith
  suffices h : x < rho (n + 1) by linarith
  by_contra hle
  push Not at hle
  have hC_nn : ∀ k ≤ n + 1, 0 ≤ C k x := by
    intro k hk
    cases k with
    | zero => simp
    | succ m =>
      have hρ_le : rho (m + 1) ≤ x :=
        le_trans (rho_succ_strictMono.monotone (by omega)) hle
      rcases lt_or_eq_of_le hρ_le with hlt | heq
      · exact le_of_lt (C_pos_of_rho_lt (by omega) hlt)
      · rw [← heq, C_rho (by omega)]
  have hC_le1 : ∀ k ≤ n + 1, C k x ≤ 1 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : C k x ≤ 1 := ih (by omega)
      have hk_nn : 0 ≤ C k x := hC_nn k (by omega)
      rw [C_succ]
      nlinarith
  have hC_ge_half : ∀ k ≤ n, (1 / 2 : ℝ) ≤ C k x := by
    intro k hk
    by_contra hlt
    push Not at hlt
    have hk_nn : 0 ≤ C k x := hC_nn k (by omega)
    have hsq : (C k x) ^ 2 < 1 / 4 := by nlinarith
    have hnext : C (k + 1) x < 0 := by rw [C_succ]; nlinarith
    linarith [hC_nn (k + 1) (by omega)]
  -- Define `y k = 1 - C k x ∈ [0, 1/2]` for `k ≤ n`.
  set y : ℕ → ℝ := fun k => 1 - C k x
  have hy_nn : ∀ k ≤ n, 0 ≤ y k := fun k hk => by simp only [y]; linarith [hC_le1 k (by omega)]
  have hy_le : ∀ k ≤ n, y k ≤ 1 / 2 := fun k hk => by simp only [y]; linarith [hC_ge_half k hk]
  have hy1 : y 1 = ε := by simp [y, x]; ring
  -- Exact step inequality: `y (k + 1) ≥ 4 * y k * (1 - y k / 2)` (hence also `≥ 3 * y k`).
  have hy_step4 : ∀ k < n, 4 * y k * (1 - y k / 2) ≤ y (k + 1) := by
    intro k hk
    have hC_eq : C k x = 1 - y k := by simp [y]
    have hstep : y (k + 1) = 4 * y k * (1 - y k / 2) + ε * (1 - y k) ^ 2 := by
      change 1 - C (k + 1) x = _
      rw [C_succ, hC_eq]
      change 1 - ((2 - ε) * (1 - y k) ^ 2 - 1) = _
      ring
    have hterm : 0 ≤ ε * (1 - y k) ^ 2 := by positivity
    linarith
  have hy_step3 : ∀ k < n, 3 * y k ≤ y (k + 1) := by
    intro k hk
    have h4 := hy_step4 k hk
    have hnn := hy_nn k (by omega)
    have hle := hy_le k (by omega)
    nlinarith
  -- Pass 1 (backward): `3^{n - k} * y k ≤ y n ≤ 1 / 2`, so `y k ≤ 1 / (2 * 3^{n - k})`.
  have hy_upper : ∀ k ≤ n, y k ≤ 1 / (2 * (3 : ℝ) ^ (n - k)) := by
    have hmul : ∀ d : ℕ, ∀ k : ℕ, k + d = n → (3 : ℝ) ^ d * y k ≤ y n := by
      intro d
      induction d with
      | zero =>
        intro k hk
        have : k = n := by omega
        subst this; simp
      | succ d ih =>
        intro k hk
        have hstep := hy_step3 k (by omega)
        have hih := ih (k + 1) (by omega)
        rw [pow_succ']
        have h3d : (0 : ℝ) ≤ (3 : ℝ) ^ d := by positivity
        nlinarith
    intro k hk
    have h1 := hmul (n - k) k (by omega)
    have hyn : y n ≤ 1 / 2 := hy_le n le_rfl
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- Pass 2 (forward): `4^{k - 1} * (∏_{j=1}^{k-1} (1 - 1 / (4 * 3^{n - j}))) * ε ≤ y k`.
  have hy_lower : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (4 : ℝ) ^ (k - 1) *
        (∏ j ∈ Finset.Icc 1 (k - 1), (1 - 1 / (4 * (3 : ℝ) ^ (n - j)))) * ε ≤ y k := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp [hy1]
      | succ m' =>
        have hih := ih (by omega) (by omega)
        have hm_lt : m' + 1 < n := by omega
        have hstep := hy_step4 (m' + 1) hm_lt
        have hup := hy_upper (m' + 1) (by omega)
        have hfac : 1 - 1 / (4 * (3 : ℝ) ^ (n - (m' + 1))) ≤ 1 - y (m' + 1) / 2 := by
          have : y (m' + 1) / 2 ≤ 1 / (4 * (3 : ℝ) ^ (n - (m' + 1))) := by
            have h3pos : (0 : ℝ) < (3 : ℝ) ^ (n - (m' + 1)) := by positivity
            rw [div_le_div_iff₀ two_pos (by positivity)] at *
            have hup' := (le_div_iff₀ (by positivity)).mp hup
            linarith
          linarith
        have hfac_nn : 0 ≤ 1 - 1 / (4 * (3 : ℝ) ^ (n - (m' + 1))) := by
          have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ (n - (m' + 1)) := one_le_pow₀ (by norm_num)
          have hdiv : 1 / (4 * (3 : ℝ) ^ (n - (m' + 1))) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
        have hIcc : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsub1 : m' + 2 - 1 = m' + 1 := by omega
        have hsub2 : m' + 1 - 1 = m' := by omega
        rw [hsub1, hIcc, Finset.prod_insert (by simp), pow_succ']
        rw [hsub2] at hih
        have h1 : (4 : ℝ) * (4 : ℝ) ^ m' *
            ((1 - 1 / (4 * (3 : ℝ) ^ (n - (m' + 1)))) *
              ∏ j ∈ Finset.Icc 1 m', (1 - 1 / (4 * (3 : ℝ) ^ (n - j)))) * ε =
            4 * (1 - 1 / (4 * (3 : ℝ) ^ (n - (m' + 1)))) *
              ((4 : ℝ) ^ m' *
                (∏ j ∈ Finset.Icc 1 m', (1 - 1 / (4 * (3 : ℝ) ^ (n - j)))) * ε) := by ring
        rw [h1]
        have h2 : 4 * (1 - 1 / (4 * (3 : ℝ) ^ (n - (m' + 1)))) *
              ((4 : ℝ) ^ m' *
                (∏ j ∈ Finset.Icc 1 m', (1 - 1 / (4 * (3 : ℝ) ^ (n - j)))) * ε) ≤
            4 * (1 - 1 / (4 * (3 : ℝ) ^ (n - (m' + 1)))) * y (m' + 1) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
        have h3 : 4 * (1 - 1 / (4 * (3 : ℝ) ^ (n - (m' + 1)))) * y (m' + 1) ≤
            4 * y (m' + 1) * (1 - y (m' + 1) / 2) := by
          have := mul_le_mul_of_nonneg_right hfac (hy_nn (m' + 1) (by omega))
          linarith
        linarith
  -- Evaluate at `k = n` and lower-bound the product by `7 / 8`.
  have hfinal := hy_lower n hn le_rfl
  have hprod_ge : (7 / 8 : ℝ) ≤
      ∏ j ∈ Finset.Icc 1 (n - 1), (1 - 1 / (4 * (3 : ℝ) ^ (n - j))) := by
    have hunion := one_sub_sum_le_prod_one_sub (Finset.Icc 1 (n - 1))
      (fun j => 1 / (4 * (3 : ℝ) ^ (n - j)))
      (fun _ _ => by positivity)
      (fun j _ => by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (3 : ℝ) ^ (n - j) := one_le_pow₀ (by norm_num)
        linarith)
    have hsum_eq :
        ∑ j ∈ Finset.Icc 1 (n - 1), (1 / (4 * (3 : ℝ) ^ (n - j))) =
        ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (4 * (3 : ℝ) ^ k)) := by
      refine Finset.sum_nbij (fun j => n - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
        dsimp only at h; omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        refine ⟨n - k, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_Icc]; omega
        · dsimp only; omega
      · intro _ _; rfl
    have hsum_le : ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (4 * (3 : ℝ) ^ k)) ≤ 1 / 8 :=
      sum_inv_four_mul_three_pow_le (n - 1)
    linarith
  have h4eps : (4 : ℝ) ^ (n - 1) * ε = 1 := by
    simp only [ε]
    field_simp
  have hyn_ge : (7 / 8 : ℝ) ≤ y n := by
    have hrew : (4 : ℝ) ^ (n - 1) *
        (∏ j ∈ Finset.Icc 1 (n - 1), (1 - 1 / (4 * (3 : ℝ) ^ (n - j)))) * ε =
        (∏ j ∈ Finset.Icc 1 (n - 1), (1 - 1 / (4 * (3 : ℝ) ^ (n - j)))) *
        ((4 : ℝ) ^ (n - 1) * ε) := by ring
    rw [hrew, h4eps, mul_one] at hfinal
    linarith
  linarith [hy_le n le_rfl]

/-- Upper bound on `V_n`: `V_n ≤ 1` for all `n`. -/
theorem V_le_one (n : ℕ) : V n ≤ 1 := by
  have haux : ∀ m : ℕ, ∏ k ∈ Finset.Icc 1 m, (vSeq k / 2) ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      have hv_lt : vSeq (m + 1) / 2 ≤ 1 := by linarith [vSeq_lt_two (m + 1)]
      have hv_nn : 0 ≤ vSeq (m + 1) / 2 := le_of_lt (div_pos (vSeq_pos (by omega)) two_pos)
      have hprod_nn : 0 ≤ ∏ k ∈ Finset.Icc 1 m, (vSeq k / 2) :=
        le_of_lt (Finset.prod_pos (fun k hk => div_pos (vSeq_pos (Finset.mem_Icc.mp hk).1) two_pos))
      nlinarith
  exact haux n

/-- Viète's partial product approaches `2 / π` from above at rate `O(4^{-n})`:
    `0 < V_n - 2 / π ≤ π / (6 * 4^n)` for all `n ≥ 1`. -/
theorem V_sub_two_div_pi_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < V n - 2 / Real.pi ∧ V n - 2 / Real.pi ≤ Real.pi / (6 * (4 : ℝ) ^ n) := by
  set θ : ℝ := Real.pi / (2 : ℝ) ^ (n + 1)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 1) := by gcongr; norm_num; omega
  have hθ_le_pi4 : θ ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2pow
  have hθ_le1 : θ ≤ 1 := by linarith [Real.pi_lt_four]
  have hsin_lt : Real.sin θ < θ := Real.sin_lt hθ_pos
  have hsin_gt : θ - θ ^ 3 / 6 < Real.sin θ := Real.sin_gt_sub_cube hθ_pos
  have hθ_cube : θ ^ 3 ≤ θ := by nlinarith [sq_nonneg θ]
  have hsin_pos : 0 < Real.sin θ := by linarith
  have hV_eq : V n = (2 / Real.pi) * (θ / Real.sin θ) := by
    have hid := two_pow_mul_sin_mul_V n
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hV1 : V n = 1 / ((2 : ℝ) ^ n * Real.sin θ) := by
      rw [eq_div_iff (mul_ne_zero hpow_ne hsin_ne)]
      linarith
    rw [hV1]
    simp only [θ, pow_succ]
    field_simp [hpi_ne, hpow_ne, hsin_ne]
  constructor
  · rw [hV_eq]
    have h1 : 1 < θ / Real.sin θ := (one_lt_div hsin_pos).mpr hsin_lt
    have h2pi_pos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    nlinarith
  · rw [hV_eq]
    -- `θ / sin θ - 1 = (θ - sin θ) / sin θ ≤ (θ^3 / 6) / (θ / 2) = θ^2 / 3`
    have hsin_ge_half : θ / 2 ≤ Real.sin θ := by linarith
    have hratio : θ / Real.sin θ - 1 ≤ θ ^ 2 / 3 := by
      rw [div_sub_one (ne_of_gt hsin_pos), div_le_iff₀ hsin_pos]
      have hdiff : θ - Real.sin θ ≤ θ ^ 3 / 6 := by linarith
      nlinarith
    have hθsq : θ ^ 2 = Real.pi ^ 2 / (4 * (4 : ℝ) ^ n) := by
      have h4 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hθ' : θ = Real.pi / (2 * (2 : ℝ) ^ n) := by
        simp only [θ, pow_succ]; ring
      rw [hθ', div_pow, mul_pow, h4]
      ring
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have h2pi_pos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    have hbound : (2 / Real.pi) * (θ / Real.sin θ) - 2 / Real.pi ≤
        (2 / Real.pi) * (θ ^ 2 / 3) := by nlinarith
    have hsimp : (2 / Real.pi) * (θ ^ 2 / 3) = Real.pi / (6 * (4 : ℝ) ^ n) := by
      rw [hθsq]
      field_simp [hpi_ne]
      ring
    linarith

/-- Gap between `V_n` and `B_n`: `0 < V_n - B_n ≤ 4 * n / 4^n` for all `n ≥ 1`. -/
theorem V_sub_B_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < V n - B n ∧ V n - B n ≤ 4 * (n : ℝ) / (4 : ℝ) ^ n := by
  constructor
  · exact sub_pos.mpr (B_lt_V hn)
  · have hlow := one_sub_mul_V_le_B n
    have hV1 : V n ≤ 1 := V_le_one n
    have hrho := two_sub_rho_lt_inv_four_pow hn
    have h4pow : 1 / (4 : ℝ) ^ (n - 1) = 4 / (4 : ℝ) ^ n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [Nat.add_sub_cancel, pow_succ]
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h4m]
    rw [h4pow] at hrho
    have hV_pos : 0 ≤ V n :=
      le_of_lt (Finset.prod_pos (fun k hk => div_pos (vSeq_pos (Finset.mem_Icc.mp hk).1) two_pos))
    have hdiff_nn : 0 ≤ (n : ℝ) * (2 - rho (n + 1)) :=
      mul_nonneg (Nat.cast_nonneg n) (le_of_lt (sub_pos.mpr (rho_lt_two (by omega))))
    have h1 : V n - B n ≤ (n : ℝ) * (2 - rho (n + 1)) * V n := by linarith
    have h2 : (n : ℝ) * (2 - rho (n + 1)) * V n ≤ (n : ℝ) * (2 - rho (n + 1)) := by nlinarith
    have h3 : (n : ℝ) * (2 - rho (n + 1)) ≤ 4 * (n : ℝ) / (4 : ℝ) ^ n := by
      have := mul_le_mul_of_nonneg_left (le_of_lt hrho) (Nat.cast_nonneg n)
      linarith [show (n : ℝ) * (4 / (4 : ℝ) ^ n) = 4 * (n : ℝ) / (4 : ℝ) ^ n by ring]
    linarith

/-- Quantitative error bound for `B_n`:
    `|B_n - 2 / π| ≤ 5 * n / 4^n` for all `n ≥ 1`. -/
theorem abs_B_sub_two_div_pi_le {n : ℕ} (hn : 1 ≤ n) :
    |B n - 2 / Real.pi| ≤ 5 * (n : ℝ) / (4 : ℝ) ^ n := by
  obtain ⟨hV_pos, hV_le⟩ := V_sub_two_div_pi_bounds hn
  obtain ⟨hB_pos, hB_le⟩ := V_sub_B_bounds hn
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_le : Real.pi / (6 * (4 : ℝ) ^ n) ≤ (n : ℝ) / (4 : ℝ) ^ n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    nlinarith [show (0 : ℝ) < (4 : ℝ) ^ n by positivity]
  have h5 : 4 * (n : ℝ) / (4 : ℝ) ^ n + (n : ℝ) / (4 : ℝ) ^ n = 5 * (n : ℝ) / (4 : ℝ) ^ n := by
    ring
  rw [abs_le]
  constructor <;> linarith

/-- Quantitative proof of eq. (15) of Calkin–Chan–Corless–Jeffrey–Lawrence
    (*A Fractal Eigenvector*): for all `n ≥ 1`,
    `|x_{n+1,1}(ρ_{n+1}) / (2^{n+1} / π) - 1| ≤ 8 * n / 4^n`,
    establishing `x_{n+1,1}(ρ_{n+1}) = (2^{n+1} / π) * (1 + O(n * 4^{-n}))`
    (in particular `1 + \widetilde{O}(4^{-n})`). -/
theorem abs_xLeading_rel_error_le {n : ℕ} (hn : 1 ≤ n) :
    |xLeading n / ((2 : ℝ) ^ (n + 1) / Real.pi) - 1| ≤ 8 * (n : ℝ) / (4 : ℝ) ^ n := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hrel : xLeading n / ((2 : ℝ) ^ (n + 1) / Real.pi) - 1 =
      (Real.pi / 2) * (B n - 2 / Real.pi) := by
    rw [xLeading_eq_two_pow_mul_B, pow_succ]
    field_simp [h2pow_ne, hpi_ne]
  rw [hrel, abs_mul, abs_of_pos (div_pos hpi_pos two_pos)]
  have hB := abs_B_sub_two_div_pi_le hn
  have hpi_bound : Real.pi / 2 ≤ 8 / 5 := by
    -- `π < 3.15` gives `π / 2 < 1.575 < 1.6 = 8 / 5`.
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    linarith
  have h1 : (Real.pi / 2) * |B n - 2 / Real.pi| ≤ (Real.pi / 2) * (5 * (n : ℝ) / (4 : ℝ) ^ n) :=
    mul_le_mul_of_nonneg_left hB (le_of_lt (div_pos hpi_pos two_pos))
  have h2 : (Real.pi / 2) * (5 * (n : ℝ) / (4 : ℝ) ^ n) ≤ (8 / 5) * (5 * (n : ℝ) / (4 : ℝ) ^ n) :=
    mul_le_mul_of_nonneg_right hpi_bound (by positivity)
  have h3 : (8 / 5 : ℝ) * (5 * (n : ℝ) / (4 : ℝ) ^ n) = 8 * (n : ℝ) / (4 : ℝ) ^ n := by ring
  linarith

end FractalEigenvector
