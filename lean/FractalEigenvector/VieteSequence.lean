import FractalEigenvector.MandelbrotPoly
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Auxiliary Sequences, Viète's Formula, and Partial Products (`VieteSequence.lean`)

Formalizes the remaining results of Section 2 of `vietes_formula.tex`:

* Scaled sequence `akn k n = ρ_{n+1} * C_{k,n}` and leading eigenvector entry
  `xLeading n = ρ_{n+1}^n * ∏_{k=1}^n C_{k,n} = ∏_{k=1}^n a_{k,n}`.
* Backward radical recurrences `Ckn_pred_eq`, `akn_pred_eq`, and `akn_last`.
* Reversed sequence `bSeq k n` (`b_{1,n} = √ρ_{n+1}`, `b_{k+1,n} = √(ρ_{n+1} + b_{k,n})`)
  and exact reordering identity `bSeq_eq_akn` (`b_{k,n} = a_{n+1-k,n}` for `1 ≤ k ≤ n`).
* Viète's sequence `vSeq k` (`v_1 = √2`, `v_{k+1} = √(2 + v_k)` — correcting the
  `v_1 = 1` typo on line 79 of `vietes_formula.tex` to match lines 149 & 160),
  its cosine formula `vSeq_eq_two_mul_cos`, and Viète's product limit
  `tendsto_V_two_div_pi` (`lim_{n → ∞} V_n = 2 / π`).
* Termwise domination `bSeq_lt_vSeq`, monotonicity in `n` (`bSeq_strictMono_n`),
  unconditional termwise limit `tendsto_bSeq_vSeq` (`lim_{n → ∞} b_{k,n} = v_k`),
  and partial product bound `B_lt_V` (`B_n < V_n`) with `xLeading n = 2^n * B_n`.
-/

open Filter Topology

namespace FractalEigenvector

/-- Scaled sequence `a_{k,n} = ρ_{n+1} * C_{k,n}`. -/
noncomputable def akn (k n : ℕ) : ℝ :=
  rho (n + 1) * Ckn k n

/-- Leading eigenvector entry `x_{n+1,1}(ρ_{n+1}) = ρ_{n+1}^n * ∏_{k=1}^n C_{k,n}`. -/
noncomputable def xLeading (n : ℕ) : ℝ :=
  (rho (n + 1)) ^ n * ∏ k ∈ Finset.Icc 1 n, Ckn k n

theorem akn_pos {k n : ℕ} (hkn : k ≤ n) : 0 < akn k n :=
  mul_pos (rho_pos (by omega)) (Ckn_pos hkn)

theorem xLeading_eq_prod_akn (n : ℕ) :
    xLeading n = ∏ k ∈ Finset.Icc 1 n, akn k n := by
  simp [xLeading, akn, Finset.prod_mul_distrib]

/-- `C_{n,n} = 1 / √ρ_{n+1}` from `C_{n+1}(ρ_{n+1}) = 0`. -/
theorem Ckn_last (n : ℕ) : Ckn n n = 1 / Real.sqrt (rho (n + 1)) := by
  have hρ_pos : 0 < rho (n + 1) := rho_pos (by omega)
  have hC_pos : 0 < Ckn n n := Ckn_pos le_rfl
  have h0 : C (n + 1) (rho (n + 1)) = 0 := C_rho (by omega)
  rw [C_succ] at h0
  have hsq : (Ckn n n) ^ 2 = (1 / Real.sqrt (rho (n + 1))) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hρ_pos)]
    change (C n (rho (n + 1))) ^ 2 = 1 / rho (n + 1)
    rw [eq_div_iff (ne_of_gt hρ_pos)]
    linarith
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (le_of_lt hC_pos), Real.sqrt_sq (by positivity)] at h1

/-- `a_{n,n} = √ρ_{n+1}`. -/
theorem akn_last (n : ℕ) : akn n n = Real.sqrt (rho (n + 1)) := by
  have hρ_pos : 0 < rho (n + 1) := rho_pos (by omega)
  rw [akn, Ckn_last]
  have hsqrt_ne : Real.sqrt (rho (n + 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hρ_pos)
  field_simp [hsqrt_ne]
  exact (Real.sq_sqrt (le_of_lt hρ_pos)).symm

/-- Backward recurrence for `C_{k,n}` (eq. on line 128 of `vietes_formula.tex`). -/
theorem Ckn_pred_eq {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Ckn (k - 1) n = (1 / Real.sqrt (rho (n + 1))) * Real.sqrt (1 + Ckn k n) := by
  have hρ_pos : 0 < rho (n + 1) := rho_pos (by omega)
  have hCprev_pos : 0 < Ckn (k - 1) n := Ckn_pos (by omega)
  have hCk_pos : 0 < Ckn k n := Ckn_pos hkn
  have hrec : Ckn k n = rho (n + 1) * (Ckn (k - 1) n) ^ 2 - 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    simp only [Nat.add_sub_cancel, Ckn, C_succ]
  have hsq : (Ckn (k - 1) n) ^ 2 =
      ((1 / Real.sqrt (rho (n + 1))) * Real.sqrt (1 + Ckn k n)) ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hρ_pos),
        Real.sq_sqrt (by linarith)]
    field_simp [ne_of_gt hρ_pos]
    linarith
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (le_of_lt hCprev_pos), Real.sqrt_sq (by positivity)] at h1

/-- Backward radical recurrence for `a_{k,n}` (lines 131–137 of `vietes_formula.tex`):
    `a_{k-1,n} = √(ρ_{n+1} + a_{k,n})`. -/
theorem akn_pred_eq {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    akn (k - 1) n = Real.sqrt (rho (n + 1) + akn k n) := by
  have hρ_pos : 0 < rho (n + 1) := rho_pos (by omega)
  have hCk_pos : 0 < Ckn k n := Ckn_pos hkn
  rw [akn, Ckn_pred_eq hk1 hkn]
  have hsqrt_ne : Real.sqrt (rho (n + 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hρ_pos)
  have hmul : rho (n + 1) * (1 / Real.sqrt (rho (n + 1))) = Real.sqrt (rho (n + 1)) := by
    field_simp [hsqrt_ne]
    exact (Real.sq_sqrt (le_of_lt hρ_pos)).symm
  rw [← mul_assoc, hmul, ← Real.sqrt_mul (le_of_lt hρ_pos)]
  congr 1
  simp only [akn]
  ring

/-- Reversed sequence `b_{k,n}` defined by the forward radical recurrence:
    `b_{0,n} = 0`, `b_{k+1,n} = √(ρ_{n+1} + b_{k,n})` (so `b_{1,n} = √ρ_{n+1}`). -/
noncomputable def bSeq : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, n => Real.sqrt (rho (n + 1) + bSeq k n)

@[simp] theorem bSeq_zero (n : ℕ) : bSeq 0 n = 0 := rfl

theorem bSeq_succ (k n : ℕ) : bSeq (k + 1) n = Real.sqrt (rho (n + 1) + bSeq k n) := rfl

theorem bSeq_one (n : ℕ) : bSeq 1 n = Real.sqrt (rho (n + 1)) := by
  simp [bSeq]

/-- Exact reordering identity: `b_{k,n} = a_{n+1-k,n}` for `1 ≤ k ≤ n`. -/
theorem bSeq_eq_akn : ∀ {k n : ℕ}, 1 ≤ k → k ≤ n → bSeq k n = akn (n + 1 - k) n
  | 0, _, hk1, _ => by omega
  | 1, n, _, _ => by
    have : n + 1 - 1 = n := by omega
    rw [this, bSeq_one, akn_last]
  | k + 2, n, _, hkn => by
    have ih : bSeq (k + 1) n = akn (n + 1 - (k + 1)) n :=
      bSeq_eq_akn (by omega) (by omega)
    rw [bSeq_succ, ih]
    have hstep := akn_pred_eq (k := n + 1 - (k + 1)) (n := n) (by omega) (by omega)
    have hidx : n + 1 - (k + 1) - 1 = n + 1 - (k + 2) := by omega
    rw [hidx] at hstep
    exact hstep.symm

/-- Viète's sequence: `v_0 = 0`, `v_{k+1} = √(2 + v_k)` (so `v_1 = √2`).
    Note: this matches lines 149 & 160 of `vietes_formula.tex` (fixing the `v_1 = 1`
    typo on line 79). -/
noncomputable def vSeq : ℕ → ℝ
  | 0 => 0
  | k + 1 => Real.sqrt (2 + vSeq k)

@[simp] theorem vSeq_zero : vSeq 0 = 0 := rfl

theorem vSeq_succ (k : ℕ) : vSeq (k + 1) = Real.sqrt (2 + vSeq k) := rfl

theorem vSeq_one : vSeq 1 = Real.sqrt 2 := by
  simp [vSeq]

theorem vSeq_nonneg : ∀ k : ℕ, 0 ≤ vSeq k
  | 0 => le_rfl
  | _ + 1 => Real.sqrt_nonneg _

theorem vSeq_pos {k : ℕ} (hk : 1 ≤ k) : 0 < vSeq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [vSeq_succ]
  exact Real.sqrt_pos.mpr (by linarith [vSeq_nonneg m])

theorem vSeq_lt_two : ∀ k : ℕ, vSeq k < 2
  | 0 => by norm_num
  | k + 1 => by
    rw [vSeq_succ]
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by linarith [vSeq_nonneg k]) (by linarith [vSeq_lt_two k])

theorem bSeq_nonneg : ∀ k n : ℕ, 0 ≤ bSeq k n
  | 0, _ => le_rfl
  | _ + 1, _ => Real.sqrt_nonneg _

theorem bSeq_pos {k n : ℕ} (hk : 1 ≤ k) : 0 < bSeq k n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [bSeq_succ]
  exact Real.sqrt_pos.mpr (by linarith [rho_pos (n := n + 1) (by omega), bSeq_nonneg m n])

/-- Termwise domination (lines 148–157 of `vietes_formula.tex`):
    `b_{k,n} < v_k` for all `k ≥ 1` and all `n`. -/
theorem bSeq_lt_vSeq : ∀ {k : ℕ} (n : ℕ), 1 ≤ k → bSeq k n < vSeq k
  | 0, _, hk => by omega
  | 1, n, _ => by
    rw [bSeq_one, vSeq_one]
    exact Real.sqrt_lt_sqrt (le_of_lt (rho_pos (by omega))) (rho_lt_two (by omega))
  | k + 2, n, _ => by
    have ih : bSeq (k + 1) n < vSeq (k + 1) := bSeq_lt_vSeq n (by omega)
    rw [bSeq_succ, vSeq_succ]
    exact Real.sqrt_lt_sqrt
      (by linarith [rho_pos (n := n + 1) (by omega), bSeq_nonneg (k + 1) n])
      (by linarith [rho_lt_two (n := n + 1) (by omega)])

/-- Monotonicity in `n` (lines 157–158 of `vietes_formula.tex`):
    for each fixed `k ≥ 1`, `n ↦ b_{k,n}` is strictly increasing. -/
theorem bSeq_strictMono_n : ∀ {k : ℕ}, 1 ≤ k → StrictMono (fun n => bSeq k n)
  | 0, hk => by omega
  | 1, _ => by
    intro m n hmn
    simp only [bSeq_one]
    exact Real.sqrt_lt_sqrt (le_of_lt (rho_pos (by omega))) (rho_succ_strictMono hmn)
  | k + 2, _ => by
    intro m n hmn
    have ih : bSeq (k + 1) m < bSeq (k + 1) n := bSeq_strictMono_n (by omega) hmn
    change Real.sqrt (rho (m + 1) + bSeq (k + 1) m) <
           Real.sqrt (rho (n + 1) + bSeq (k + 1) n)
    exact Real.sqrt_lt_sqrt
      (by linarith [rho_pos (n := m + 1) (by omega), bSeq_nonneg (k + 1) m])
      (by linarith [rho_succ_strictMono hmn])

/-- Unconditional termwise limit (lines 160–169 of `vietes_formula.tex`, upgraded using
    `tendsto_rho_two`): for every fixed `k`, `lim_{n → ∞} b_{k,n} = v_k`. -/
theorem tendsto_bSeq_vSeq : ∀ k : ℕ, Tendsto (fun n => bSeq k n) atTop (nhds (vSeq k))
  | 0 => by simp [bSeq, vSeq]
  | k + 1 => by
    have ih := tendsto_bSeq_vSeq k
    have hsum : Tendsto (fun n => rho (n + 1) + bSeq k n) atTop (nhds (2 + vSeq k)) :=
      tendsto_rho_two.add ih
    exact (Real.continuous_sqrt.tendsto (2 + vSeq k)).comp hsum

/-- Partial product `B_n = ∏_{k=1}^n (b_{k,n} / 2)`. -/
noncomputable def B (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, (bSeq k n / 2)

/-- Viète's partial product `V_n = ∏_{k=1}^n (v_k / 2)`. -/
noncomputable def V (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, (vSeq k / 2)

/-- `x_{n+1,1}(ρ_{n+1}) = 2^n * B_n`. -/
theorem xLeading_eq_two_pow_mul_B (n : ℕ) : xLeading n = 2 ^ n * B n := by
  rw [xLeading_eq_prod_akn, B]
  have hprod_eq : ∏ k ∈ Finset.Icc 1 n, bSeq k n = ∏ k ∈ Finset.Icc 1 n, akn k n := by
    have hrew : ∏ k ∈ Finset.Icc 1 n, bSeq k n =
        ∏ k ∈ Finset.Icc 1 n, akn (n + 1 - k) n := by
      refine Finset.prod_congr rfl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk
      exact bSeq_eq_akn hk.1 hk.2
    rw [hrew]
    refine Finset.prod_nbij (fun k => n + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      dsimp only at h
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      refine ⟨n + 1 - j, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_Icc]; omega
      · dsimp only; omega
    · intro _ _; rfl
  rw [← hprod_eq, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc]
  have hcard : n + 1 - 1 = n := by omega
  rw [hcard]
  field_simp

theorem B_pos (n : ℕ) : 0 < B n := by
  apply Finset.prod_pos
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact div_pos (bSeq_pos hk.1) two_pos

/-- Partial product domination (line 173 of `vietes_formula.tex`): `B_n < V_n` for `n ≥ 1`. -/
theorem B_lt_V {n : ℕ} (hn : 1 ≤ n) : B n < V n := by
  have haux : ∀ m : ℕ, 1 ≤ m →
      ∏ k ∈ Finset.Icc 1 m, (bSeq k n / 2) < ∏ k ∈ Finset.Icc 1 m, (vSeq k / 2) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have hstep : bSeq (m + 1) n / 2 < vSeq (m + 1) / 2 :=
        div_lt_div_of_pos_right (bSeq_lt_vSeq n (by omega)) two_pos
      have hb_pos : 0 < bSeq (m + 1) n / 2 := div_pos (bSeq_pos (by omega)) two_pos
      have hv_pos : 0 < vSeq (m + 1) / 2 := div_pos (vSeq_pos (by omega)) two_pos
      cases m with
      | zero => simpa using hstep
      | succ m' =>
        have hih := ih (by omega)
        have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 (m' + 1), (bSeq k n / 2) :=
          Finset.prod_pos (fun k hk => div_pos (bSeq_pos (Finset.mem_Icc.mp hk).1) two_pos)
        exact mul_lt_mul'' hstep hih (le_of_lt hb_pos) (le_of_lt hprod_pos)
  exact haux n hn

/-- Half-angle cosine identity for Viète's sequence (lines 187–191 of `vietes_formula.tex`):
    `v_k = 2 * cos(π / 2^{k+1})` for all `k ≥ 1`. -/
theorem vSeq_eq_two_mul_cos : ∀ {k : ℕ}, 1 ≤ k →
    vSeq k = 2 * Real.cos (Real.pi / 2 ^ (k + 1))
  | 0, hk => by omega
  | 1, _ => by
    rw [vSeq_one]
    have harg : Real.pi / (2 : ℝ) ^ (1 + 1) = Real.pi / 4 := by norm_num
    rw [harg, Real.cos_pi_div_four]
    ring
  | k + 2, _ => by
    have ih : vSeq (k + 1) = 2 * Real.cos (Real.pi / 2 ^ (k + 2)) :=
      vSeq_eq_two_mul_cos (by omega)
    rw [vSeq_succ, ih]
    set θ : ℝ := Real.pi / 2 ^ (k + 3)
    have h2θ : Real.pi / 2 ^ (k + 2) = 2 * θ := by
      simp only [θ, pow_succ]
      ring
    have hθ_nonneg : 0 ≤ θ := by positivity
    have hθ_le : θ ≤ Real.pi / 2 := by
      simp only [θ]
      have h2le : (2 : ℝ) ≤ 2 ^ (k + 3) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 3) := by gcongr; norm_num; omega
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h2le
    have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
    have hsq : 2 + 2 * Real.cos (2 * θ) = (2 * Real.cos θ) ^ 2 := by
      rw [Real.cos_two_mul]
      ring
    rw [h2θ, hsq, Real.sqrt_sq (by linarith)]

/-- Telescoping sine identity for Viète's partial product:
    `2^n * sin(π / 2^{n+1}) * V_n = 1`. -/
theorem two_pow_mul_sin_mul_V (n : ℕ) :
    (2 : ℝ) ^ n * Real.sin (Real.pi / 2 ^ (n + 1)) * V n = 1 := by
  induction n with
  | zero =>
    simp [V]
  | succ n ih =>
    have hV : V (n + 1) = V n * (vSeq (n + 1) / 2) := by
      rw [V, V]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.prod_insert (by simp)]
      ring
    rw [hV, vSeq_eq_two_mul_cos (by omega)]
    have h2θ : Real.pi / (2 : ℝ) ^ (n + 1) = 2 * (Real.pi / (2 : ℝ) ^ (n + 2)) := by
      rw [pow_succ]; ring
    have hsin : Real.sin (Real.pi / 2 ^ (n + 1)) =
        2 * Real.sin (Real.pi / 2 ^ (n + 2)) * Real.cos (Real.pi / 2 ^ (n + 2)) := by
      rw [h2θ, Real.sin_two_mul]
    calc (2 : ℝ) ^ (n + 1) * Real.sin (Real.pi / 2 ^ (n + 2)) *
            (V n * (2 * Real.cos (Real.pi / 2 ^ (n + 2)) / 2))
        = (2 : ℝ) ^ n * (2 * Real.sin (Real.pi / 2 ^ (n + 2)) *
            Real.cos (Real.pi / 2 ^ (n + 2))) * V n := by
          rw [pow_succ]; ring
      _ = (2 : ℝ) ^ n * Real.sin (Real.pi / 2 ^ (n + 1)) * V n := by rw [← hsin]
      _ = 1 := ih

/-- Viète's formula (line 81 of `vietes_formula.tex`): `lim_{n → ∞} V_n = 2 / π`. -/
theorem tendsto_V_two_div_pi : Tendsto V atTop (nhds (2 / Real.pi)) := by
  have harg_tendsto : Tendsto (fun n : ℕ => Real.pi / (2 : ℝ) ^ (n + 1)) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop hpow
  have harg_pos : ∀ n : ℕ, 0 < Real.pi / (2 : ℝ) ^ (n + 1) := fun n =>
    div_pos Real.pi_pos (by positivity)
  have hsin_div : Tendsto (fun n : ℕ =>
      Real.sin (Real.pi / (2 : ℝ) ^ (n + 1)) / (Real.pi / (2 : ℝ) ^ (n + 1)))
      atTop (nhds 1) := by
    have hderiv : HasDerivAt Real.sin 1 0 := by
      simpa using Real.hasDerivAt_sin 0
    have hslope : Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv
      have hfun : (fun x : ℝ => Real.sin x / x) = slope Real.sin 0 := by
        ext x
        simp [slope_def_field]
      rwa [hfun]
    have hwithin : Tendsto (fun n : ℕ => Real.pi / (2 : ℝ) ^ (n + 1))
        atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_tendsto
        (Eventually.of_forall fun n => ne_of_gt (harg_pos n))
    exact hslope.comp hwithin
  have hV_eq : ∀ n : ℕ,
      V n = (2 / Real.pi) /
        (Real.sin (Real.pi / (2 : ℝ) ^ (n + 1)) / (Real.pi / (2 : ℝ) ^ (n + 1))) := by
    intro n
    have hid := two_pow_mul_sin_mul_V n
    have hsin_pos : 0 < Real.sin (Real.pi / (2 : ℝ) ^ (n + 1)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (harg_pos n)
      have h2le : (2 : ℝ) ≤ 2 ^ (n + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := by gcongr; norm_num; omega
      have hle : Real.pi / (2 : ℝ) ^ (n + 1) ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le two_pos h2le
      linarith [Real.pi_pos]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hsin_ne : Real.sin (Real.pi / (2 : ℝ) ^ (n + 1)) ≠ 0 := ne_of_gt hsin_pos
    have hV1 : V n = 1 / ((2 : ℝ) ^ n * Real.sin (Real.pi / (2 : ℝ) ^ (n + 1))) := by
      rw [eq_div_iff (mul_ne_zero hpow_ne hsin_ne)]
      linarith
    rw [hV1, pow_succ]
    field_simp [hpi_ne, hpow_ne, hsin_ne]
  have hlim : Tendsto (fun n : ℕ => (2 / Real.pi) /
      (Real.sin (Real.pi / (2 : ℝ) ^ (n + 1)) / (Real.pi / (2 : ℝ) ^ (n + 1))))
      atTop (nhds ((2 / Real.pi) / 1)) :=
    tendsto_const_nhds.div hsin_div one_ne_zero
  simpa [div_one, ← hV_eq] using hlim

end FractalEigenvector
