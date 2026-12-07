# Fractal Eigenvector — Viète's Formula Addendum & Lean 4 Formalization

Formal Lean 4 (+ Mathlib) verification and quantitative asymptotic addendum for the Mandelbrot-matrix eigenvector identity connecting the dominant eigenvector's leading entry to Viète's infinite product for $2/\pi$.

## Publication Credit & References

- **Original Published Paper (*Maple Transactions*):**  
  Rhett Robinson, *Viète's Formula in ``A Fractal Eigenvector''*, *Maple Transactions* (2021).  
  Published version of record: https://mapletransactions.org/index.php/maple/article/view/14367  
  (Source archived in [`paper/vietes_formula.tex`](paper/vietes_formula.tex) per *Maple Transactions* publication credit guidelines.)
- **Follow-Up Addendum & Corrigendum:**  
  [`Working preprint`](https://github.com/rrhett/fractal_eigenvector/releases/download/latest/vietes_formula_addendum.pdf)
  [`paper/vietes_formula_addendum.tex`](paper/vietes_formula_addendum.tex) — records a minor typo in the initial term of Viète's sequence in the 2021 paper ($v_1 = 1 \to \sqrt{2}$), supplies self-contained proofs of $\lim_{n\to\infty}\rho_n = 2$ and $\lim_{n\to\infty} B_n = 2/\pi$, and establishes an explicit quantitative proof of the $\widetilde{O}(4^{-n})$ asymptotic from equation (15) of Calkin et al.
- **Foundational Paper:**  
  Neil J. Calkin, Eunice Y. S. Chan, Robert M. Corless, David J. Jeffrey, and Piers W. Lawrence, *A Fractal Eigenvector*, *American Mathematical Monthly*.

---

## Repository Layout

- [`lean/`](lean/) — Lean 4.36.0 + Mathlib `v4.36.0` formalization (`FractalEigenvector`, zero `sorry`s, zero custom axioms).
- [`paper/`](paper/) — LaTeX sources (`vietes_formula_addendum.tex`, archival `vietes_formula.tex`, `citations.bib`, `Makefile`) and CC-BY-4.0 license.
- [`scripts/`](scripts/) — High-precision numerical verification script (`check_asymptotics.py`).

---

## Main Results Formalized

For the Mandelbrot characteristic polynomials $C_0(\lambda) = 1$, $C_{n+1}(\lambda) = \lambda C_n(\lambda)^2 - 1$, dominant real root $\rho_n$, and leading eigenvector entry $x_{n+1,1}(\rho_{n+1}) = \rho_{n+1}^n \prod_{k=1}^n C_k(\rho_{n+1}) = 2^n B_n$:

1. **Monotonicity & bounds ([`MandelbrotPoly.lean`](lean/FractalEigenvector/MandelbrotPoly.lean)):** $\rho_1 = 1$, $\rho_n < \rho_{n+1} < 2$, $C_k(\rho_{n+1}) > 0$, and unconditional convergence $\lim_{n\to\infty} \rho_{n+1} = 2$.
2. **Viète connection ([`VieteSequence.lean`](lean/FractalEigenvector/VieteSequence.lean)):** Backward radical recurrence $b_{k,n} = a_{n+1-k,n}$, termwise domination $b_{k,n} < v_k$, monotonicity of $b_{k,n}$ in $n$, $\lim_{n\to\infty} b_{k,n} = v_k$, $B_n < V_n$, and Viète's formula $\lim_{n\to\infty} V_n = 2/\pi$.
3. **Convergence ([`Convergence.lean`](lean/FractalEigenvector/Convergence.lean)):** Uniform contraction $v_k - b_{k,n} \le 2 - \rho_{n+1}$ and unconditional convergence $\lim_{n\to\infty} B_n = 2/\pi$.
4. **Quantitative $\widetilde{O}(4^{-n})$ asymptotic ([`Asymptotics.lean`](lean/FractalEigenvector/Asymptotics.lean)):**
   - $2 - \rho_{n+1} < 4^{-(n-1)}$ for all $n \ge 1$ (`two_sub_rho_lt_inv_four_pow`),
   - $0 < V_n - 2/\pi \le \pi / (6 \cdot 4^n)$ (`V_sub_two_div_pi_bounds`),
   - $0 < V_n - B_n \le 4n / 4^n$ (`V_sub_B_bounds`),
   - $\left|B_n - \frac{2}{\pi}\right| \le \frac{5n}{4^n}$ (`abs_B_sub_two_div_pi_le`),
   - $\left|\frac{x_{n+1,1}(\rho_{n+1})}{2^{n+1}/\pi} - 1\right| \le \frac{8n}{4^n}$ (`abs_xLeading_rel_error_le`).

---

## Building & Verification

### Lean 4 Formalization
Requires Lean `v4.36.0` (managed automatically by `elan` via `lean/lean-toolchain`):
```bash
cd lean
lake exe cache get   # optional: download prebuilt Mathlib oleans
lake build
```

### Asymptotic Sanity Check
```bash
python3 scripts/check_asymptotics.py
```

### LaTeX Manuscripts
Pre-built PDFs are published automatically via GitHub Actions on [Releases](https://github.com/rrhett/fractal_eigenvector/releases) (latest rolling builds: [`vietes_formula_addendum.pdf`](https://github.com/rrhett/fractal_eigenvector/releases/download/latest/vietes_formula_addendum.pdf) and [`vietes_formula.pdf`](https://github.com/rrhett/fractal_eigenvector/releases/download/latest/vietes_formula.pdf)). To compile locally (`MapleTrans.cls` is bundled in `paper/`):
```bash
cd paper
make                             # builds both PDFs
make vietes_formula_addendum.pdf # builds only the addendum
```

---

## AI Assistance & Verification Disclosure

The original paper, Viète-product formulation, and research direction are the author's. AI research and formalization assistants (Google Antigravity / Gemini) were used to explore proof strategies for the convergence and $\widetilde{O}(4^{-n})$ bounds, write and debug the Lean 4 + Mathlib formalization, author the numerical verification script, and assist with drafting and formatting the addendum manuscript.

- **Independent verification:** Every theorem in `lean/` is machine-checked by the Lean 4.36.0 kernel against Mathlib `v4.36.0` with zero `sorry`s and zero custom axioms.
- **Author responsibility:** The author has reviewed the formal theorem statements, verification script, and manuscript, and retains full responsibility for all content and any errors.

---

## License

- **Code** (`lean/` and `scripts/`): GNU General Public License v3.0 ([`LICENSE`](LICENSE)).
- **Manuscripts** (`paper/`): Creative Commons Attribution 4.0 International ([`paper/LICENSE`](paper/LICENSE)).
