import FractalEigenvector.VieteSequence

/-!
# Convergence of the Partial Products `B_n → 2 / π` (`Convergence.lean`)

Closes the main open convergence question in `vietes_formula.tex` (lines 174–175)
by proving unconditionally that:

1. `two_sub_rho_lt_inv_three_pow`: `2 - ρ_{n+1} < 1 / 3^{n-1}` for all `n ≥ 1`.
2. `vSeq_sub_bSeq_le`: `v_k - b_{k,n} ≤ 2 - ρ_{n+1}` uniformly for all `k ≥ 1`, `n ≥ 0`.
3. `one_sub_mul_V_le_B`: `(1 - n * (2 - ρ_{n+1})) * V_n ≤ B_n`.
4. `tendsto_B_two_div_pi`: `lim_{n → ∞} B_n = 2 / π`.
5. `tendsto_xLeading_div_two_pow`: `lim_{n → ∞} x_{n+1,1}(ρ_{n+1}) / 2^n = 2 / π`.
-/

open Filter Topology

namespace FractalEigenvector

/-- If `x ≤ 2` and `0 ≤ C_k(x)` for all `k ≤ m`, then `C_k(x) ≤ 1` for all `k ≤ m`. -/
private theorem C_le_one_of_le_two {x : ℝ} (hx2 : x ≤ 2) :
    ∀ {m : ℕ}, (∀ k ≤ m, 0 ≤ C k x) → ∀ k ≤ m, C k x ≤ 1 := by
  intro m hnonneg k hkm
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : C k x ≤ 1 := ih (by omega)
    have hk_nn : 0 ≤ C k x := hnonneg k (by omega)
    rw [C_succ]
    have hsq : (C k x) ^ 2 ≤ 1 := by nlinarith
    nlinarith

/-- Exponential convergence rate for the dominant root:
    `2 - ρ_{n+1} < 1 / 3^{n-1}` for all `n ≥ 1`. -/
theorem two_sub_rho_lt_inv_three_pow {n : ℕ} (hn : 1 ≤ n) :
    2 - rho (n + 1) < 1 / (3 : ℝ) ^ (n - 1) := by
  set ε : ℝ := 1 / (3 : ℝ) ^ (n - 1)
  set x : ℝ := 2 - ε
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    simp only [ε]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hx_ge1 : 1 ≤ x := by linarith
  have hx_lt2 : x < 2 := by linarith
  suffices h : x < rho (n + 1) by linarith
  by_contra hle
  push Not at hle
  have hC_nn : ∀ k ≤ n + 1, 0 ≤ C k x := by
    intro k hk
    cases k with
    | zero => simp
    | succ m =>
      have hρ_le : rho (m + 1) ≤ rho (n + 1) :=
        rho_succ_strictMono.monotone (by omega)
      have hρ_le_x : rho (m + 1) ≤ x := le_trans hρ_le hle
      rcases lt_or_eq_of_le hρ_le_x with hlt | heq
      · exact le_of_lt (C_pos_of_rho_lt (by omega) hlt)
      · rw [← heq, C_rho (by omega)]
  have hC_le1 : ∀ k ≤ n + 1, C k x ≤ 1 :=
    C_le_one_of_le_two (le_of_lt hx_lt2) hC_nn
  have hC_ge_half : ∀ k ≤ n, (1 / 2 : ℝ) ≤ C k x := by
    intro k hk
    by_contra hlt
    push Not at hlt
    have hk_nn : 0 ≤ C k x := hC_nn k (by omega)
    have hsq : (C k x) ^ 2 < 1 / 4 := by nlinarith
    have hnext : C (k + 1) x < 0 := by
      rw [C_succ]
      nlinarith
    linarith [hC_nn (k + 1) (by omega)]
  -- Show `1 - C k x ≥ 3^{k-1} * ε` for `1 ≤ k ≤ n`.
  have hy_ge : ∀ k : ℕ, 1 ≤ k → k ≤ n → (3 : ℝ) ^ (k - 1) * ε ≤ 1 - C k x := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp [x]
        linarith
      | succ m' =>
        have hih := ih (by omega) (by omega)
        set y : ℝ := 1 - C (m' + 1) x
        have hy_nn : 0 ≤ y := by linarith [hC_le1 (m' + 1) (by omega)]
        have hy_le : y ≤ 1 / 2 := by linarith [hC_ge_half (m' + 1) (by omega)]
        have hC_eq : C (m' + 1) x = 1 - y := by ring
        have hstep : 3 * y ≤ 1 - C (m' + 2) x := by
          rw [C_succ, hC_eq]
          have h1 : 1 - ((2 - ε) * (1 - y) ^ 2 - 1) =
              y * (4 - 2 * y) + ε * (1 - y) ^ 2 := by ring
          have hx_def : x = 2 - ε := rfl
          rw [hx_def, h1]
          have hterm1 : 3 * y ≤ y * (4 - 2 * y) := by nlinarith
          have hterm2 : 0 ≤ ε * (1 - y) ^ 2 := by positivity
          linarith
        have hpow : (3 : ℝ) ^ (m' + 2 - 1) = 3 * (3 : ℝ) ^ (m' + 1 - 1) := by
          have : m' + 2 - 1 = (m' + 1 - 1) + 1 := by omega
          rw [this, pow_succ']
        rw [hpow, mul_assoc]
        linarith
  have hfinal := hy_ge n hn le_rfl
  have hprod : (3 : ℝ) ^ (n - 1) * ε = 1 := by
    simp only [ε]
    field_simp
  have hhalf := hC_ge_half n le_rfl
  linarith

theorem one_le_bSeq {k n : ℕ} (hk : 1 ≤ k) : 1 ≤ bSeq k n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [bSeq_succ]
  have h1 : (1 : ℝ) ≤ rho (n + 1) + bSeq m n := by
    linarith [one_le_rho (n := n + 1) (by omega), bSeq_nonneg m n]
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt (rho (n + 1) + bSeq m n) := Real.sqrt_le_sqrt h1

theorem one_le_vSeq {k : ℕ} (hk : 1 ≤ k) : 1 ≤ vSeq k :=
  le_of_lt (lt_of_le_of_lt (one_le_bSeq (n := 0) hk) (bSeq_lt_vSeq 0 hk))

/-- Uniform contraction bound: `v_k - b_{k,n} ≤ 2 - ρ_{n+1}` for all `k ≥ 1`, `n ≥ 0`. -/
theorem vSeq_sub_bSeq_le : ∀ {k : ℕ} (n : ℕ), 1 ≤ k →
    vSeq k - bSeq k n ≤ 2 - rho (n + 1)
  | 0, _, hk => by omega
  | 1, n, _ => by
    have hsum : 2 ≤ vSeq 1 + bSeq 1 n := by
      linarith [one_le_vSeq (k := 1) le_rfl, one_le_bSeq (k := 1) (n := n) le_rfl]
    have hdiff : (vSeq 1 - bSeq 1 n) * (vSeq 1 + bSeq 1 n) = 2 - rho (n + 1) := by
      have hsq : (vSeq 1 - bSeq 1 n) * (vSeq 1 + bSeq 1 n) =
          (vSeq 1) ^ 2 - (bSeq 1 n) ^ 2 := by ring
      rw [hsq, vSeq_one, bSeq_one, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (le_of_lt (rho_pos (by omega)))]
    have hnn : 0 ≤ vSeq 1 - bSeq 1 n := le_of_lt (sub_pos.mpr (bSeq_lt_vSeq n le_rfl))
    nlinarith
  | k + 2, n, _ => by
    have ih := vSeq_sub_bSeq_le (k := k + 1) n (by omega)
    have hsum : 2 ≤ vSeq (k + 2) + bSeq (k + 2) n := by
      linarith [one_le_vSeq (k := k + 2) (by omega),
                one_le_bSeq (k := k + 2) (n := n) (by omega)]
    have hdiff : (vSeq (k + 2) - bSeq (k + 2) n) * (vSeq (k + 2) + bSeq (k + 2) n) =
        (2 - rho (n + 1)) + (vSeq (k + 1) - bSeq (k + 1) n) := by
      have hsq : (vSeq (k + 2) - bSeq (k + 2) n) * (vSeq (k + 2) + bSeq (k + 2) n) =
          (vSeq (k + 2)) ^ 2 - (bSeq (k + 2) n) ^ 2 := by ring
      rw [hsq, vSeq_succ, bSeq_succ,
          Real.sq_sqrt (by linarith [vSeq_nonneg (k + 1)]),
          Real.sq_sqrt (by linarith [rho_pos (n := n + 1) (by omega), bSeq_nonneg (k + 1) n])]
      ring
    have hnn : 0 ≤ vSeq (k + 2) - bSeq (k + 2) n :=
      le_of_lt (sub_pos.mpr (bSeq_lt_vSeq n (by omega)))
    nlinarith

/-- Bernoulli-type lower bound on `B_n` in terms of `V_n` and `2 - ρ_{n+1}`:
    `(1 - n * (2 - ρ_{n+1})) * V_n ≤ B_n`. -/
theorem one_sub_mul_V_le_B (n : ℕ) :
    (1 - (n : ℝ) * (2 - rho (n + 1))) * V n ≤ B n := by
  set ε : ℝ := 2 - rho (n + 1)
  have hε_pos : 0 < ε := sub_pos.mpr (rho_lt_two (by omega))
  have hε_le1 : ε ≤ 1 := by linarith [one_le_rho (n := n + 1) (by omega)]
  have h1ε_nn : 0 ≤ 1 - ε := by linarith
  have hterm : ∀ k ∈ Finset.Icc 1 n, (1 - ε) * (vSeq k / 2) ≤ bSeq k n / 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hv1 : 1 ≤ vSeq k := one_le_vSeq hk.1
    have hdiff : vSeq k - bSeq k n ≤ ε := vSeq_sub_bSeq_le n hk.1
    nlinarith
  have hprod : (1 - ε) ^ n * V n ≤ B n := by
    have haux : ∀ m : ℕ, m ≤ n →
        ∏ k ∈ Finset.Icc 1 m, ((1 - ε) * (vSeq k / 2)) ≤
        ∏ k ∈ Finset.Icc 1 m, (bSeq k n / 2) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
        have hstep := hterm (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm⟩)
        have h1_nn : 0 ≤ (1 - ε) * (vSeq (m + 1) / 2) :=
          mul_nonneg h1ε_nn (le_of_lt (div_pos (vSeq_pos (by omega)) two_pos))
        have h2_nn : 0 ≤ ∏ k ∈ Finset.Icc 1 m, (bSeq k n / 2) :=
          le_of_lt (Finset.prod_pos (fun k hk => div_pos (bSeq_pos (Finset.mem_Icc.mp hk).1) two_pos))
        exact mul_le_mul hstep (ih (by omega))
          (Finset.prod_nonneg (fun k hk =>
            mul_nonneg h1ε_nn (le_of_lt (div_pos (vSeq_pos (Finset.mem_Icc.mp hk).1) two_pos))))
          (le_trans h1_nn hstep)
    have hle := haux n le_rfl
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc] at hle
    have hcard : n + 1 - 1 = n := by omega
    rw [hcard] at hle
    exact hle
  have hbern : 1 - (n : ℝ) * ε ≤ (1 - ε) ^ n := by
    have h1 := one_add_mul_le_pow (a := -ε) (by linarith) n
    have h2 : (1 : ℝ) + -ε = 1 - ε := by ring
    have h3 : (1 : ℝ) + (n : ℝ) * -ε = 1 - (n : ℝ) * ε := by ring
    rwa [h2, h3] at h1
  have hV_pos : 0 ≤ V n :=
    le_of_lt (Finset.prod_pos (fun k hk => div_pos (vSeq_pos (Finset.mem_Icc.mp hk).1) two_pos))
  exact le_trans (mul_le_mul_of_nonneg_right hbern hV_pos) hprod

/-- Elementary tail decay: `n / 3^{n-1} → 0` as `n → ∞`. -/
private theorem tendsto_nat_div_three_pow :
    Tendsto (fun n : ℕ => (n : ℝ) / (3 : ℝ) ^ (n - 1)) atTop (nhds 0) := by
  -- Use `3^m ≥ m^2 / 2` or simply `n * (2/3)^n → 0`; even simpler: `3^{n-1} ≥ n^2` for `n ≥ 4`,
  -- wait: `3^3 = 27 ≥ 16 = 4^2`, and for `n ≥ 4`, `3^n = 3 * 3^{n-1} ≥ 3 n^2 ≥ (n+1)^2`!
  have hsq : ∀ n : ℕ, 4 ≤ n → (n : ℝ) ^ 2 ≤ (3 : ℝ) ^ (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases lt_or_eq_of_le hn with hlt | heq
      · have hm4 : 4 ≤ m := by omega
        have hih := ih hm4
        have hpow : (3 : ℝ) ^ (m + 1 - 1) = 3 * (3 : ℝ) ^ (m - 1) := by
          have : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [this, pow_succ']
        rw [hpow]
        have hm_real : (4 : ℝ) ≤ m := by exact_mod_cast hm4
        push_cast
        nlinarith
      · have hm : m = 3 := by omega
        subst hm
        norm_num
  have hbound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / (3 : ℝ) ^ (n - 1) ≤ 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    have := hsq n hn
    nlinarith
  exact squeeze_zero' (Eventually.of_forall fun n => by positivity) hbound
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- Unconditional convergence of the partial products (closing the open gap in
    `vietes_formula.tex`, lines 174–175): `lim_{n → ∞} B_n = 2 / π`. -/
theorem tendsto_B_two_div_pi : Tendsto B atTop (nhds (2 / Real.pi)) := by
  have herr_tendsto : Tendsto (fun n : ℕ => (n : ℝ) * (2 - rho (n + 1))) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_nat_div_three_pow
    · exact Eventually.of_forall fun n =>
        mul_nonneg (Nat.cast_nonneg n) (le_of_lt (sub_pos.mpr (rho_lt_two (by omega))))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h := two_sub_rho_lt_inv_three_pow hn
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt h) (Nat.cast_nonneg n)
      rwa [mul_one_div] at hmul
  have hlow_tendsto :
      Tendsto (fun n : ℕ => (1 - (n : ℝ) * (2 - rho (n + 1))) * V n)
        atTop (nhds (2 / Real.pi)) := by
    have h1 : Tendsto (fun n : ℕ => 1 - (n : ℝ) * (2 - rho (n + 1))) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub herr_tendsto
    simpa using h1.mul tendsto_V_two_div_pi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_V_two_div_pi ?_ ?_
  · exact Eventually.of_forall one_sub_mul_V_le_B
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_of_lt (B_lt_V hn)

/-- Asymptotic leading behavior of the dominant eigenvector entry (eq. (15) of
    Calkin–Chan–Corless–Jeffrey–Lawrence):
    `lim_{n → ∞} x_{n+1,1}(ρ_{n+1}) / 2^n = 2 / π`. -/
theorem tendsto_xLeading_div_two_pow :
    Tendsto (fun n : ℕ => xLeading n / (2 : ℝ) ^ n) atTop (nhds (2 / Real.pi)) := by
  have heq : (fun n : ℕ => xLeading n / (2 : ℝ) ^ n) = B := by
    ext n
    rw [xLeading_eq_two_pow_mul_B]
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hpow]
  rw [heq]
  exact tendsto_B_two_div_pi

end FractalEigenvector
