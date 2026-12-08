# Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust–Hille Inequalities for Qudit Systems

Companion MIT-licensed formal verification and exact symbolic computation repository for the paper:

> **Lluis Eriksson**, *Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust–Hille Inequalities for Qudit Systems* (2026).

## Main Results Verified

1. **Theorem 2.1 (Basis-Equivalence Principle):** For any two trace-orthonormal bases $\mathcal{B}_1, \mathcal{B}_2$ of $M_K(\mathbb{C})$ containing $I_K$ and any degree-$d$ operator $A \in M_K(\mathbb{C})^{\otimes n}$,
   $$(K^2 - 1)^{-1/2}\|\hat{A}_{\mathcal{B}_1}\|_{\frac{2d}{d+1}} \le \|\hat{A}_{\mathcal{B}_2}\|_{\frac{2d}{d+1}} \le (K^2 - 1)^{1/2}\|\hat{A}_{\mathcal{B}_1}\|_{\frac{2d}{d+1}},$$
   where the $(d,n)$-independent operator-level distortion factor $\sqrt{K^2-1}$ is exact for all $K \ge 2, d \ge 1$ via a real orthogonal Householder rotation.
2. **Theorem 3.3, Proposition 3.4 & Corollary 3.5 (Linear-in-$K$ Gell–Mann BH, Samuelson Bound, and Composite-$K$ Optimal Exponent):** Via cyclic $1$-factorization of $K_K$, optimal non-uniform random coloring over disjoint $2\times 2$-block density matrices, and exact Cartan radius $\mu_0(K) = \sqrt{K}\sum_{m=1}^{K-1}(m(m+1))^{-1/2}$, the Gell–Mann BH base in $d$ drops from $\frac{3}{2}(K^2-K)$ (Slote–Volberg–Zhang, `arXiv:2406.08509`) to $K + O(\ln^2 K)$. Combining Theorems 2.1 and 3.3 implies that every trace-orthonormal basis of $M_K(\mathbb{C})$ (including composite-$K$ Heisenberg–Weyl) obeys the optimal exponent $p = \frac{2d}{d+1}$ with linear-in-$K$ base.
3. **Theorem 4.2 (Prime MUB & Composite Dedekind-$\psi$ Random Coloring):** Random pure-eigenstate coloring cuts prime-$K$ HW bases from $K+1$ to $\sqrt{K+1}$ and composite-$K$ cyclic HW bases from $|\Sigma_K| = \Theta(K^2)$ to $\sqrt{\psi(K)} = O((K\log\log K)^{1/2})$ via the projective line $\mathbb{P}^1(\mathbb{Z}_K)$ of size $\psi(K) = K\prod_{p\mid K}(1+1/p)$.
4. **Theorem 5.2 & Corollary 5.3 (Universal Complex-Hadamard Walk Unitaries & Qudit QFEI Refutation):** Explicit unitaries $\mathbf{U}_{K,d} = H_A D^{(1)}\cdots H_A D^{(k)}$ achieve the exact Parseval limit on $N_K(d) = K^{m(k+2)} \ge K^{d^2/4+d}$ distinct HW monomials for *all* $K \ge 2, d \ge 2$, proving joint tightness $\log \mathrm{BH}_{M_K,\mathrm{HW}}^{\le d} = \Theta(d\log K)$ for all $K \ge 2, d \ge 2$ (Hermitian: $d \ge 3$, or $K \ge 3, d \ge 2$), and $\log \mathrm{BH}_{M_K,\mathcal{B}}^{\le d} = \Theta(d\log K)$ for arbitrary trace-orthonormal $\mathcal{B}$ at $d \ge 5$ (Hermitian: $d \ge 8$), while refuting the qudit QFEI conjecture for all $K \ge 2$, even on Hermitian unitary involutions $S_{K,d}^2 = I$.
5. **Theorem 6.1 ($n=d$ Saturation, $2$-Qubit Nuclear Duality & Rational $n=3$ Separation):** Exact saturation $\mathrm{BH}_{M_2,\mathrm{Pauli}}^{=d}(d) = \sqrt{3}$, exact $2$-qubit nuclear-norm duality $\|H_M\|_{\mathrm{op}} = \|M\|_{S_1}$, and a purely rational order-$3$ $SO(3,\mathbb{Q})$ rotated Heisenberg spin-triangle on $n=3$ qubits with exact spectrum $\{-3^{(4)}, +3^{(4)}\}$ and BH ratio $2.171953\ldots > \frac{21}{10} > \sqrt{3}$.

## Repository Structure

- `lean/QuditBH.lean` & `lean/AuditAxioms.lean` — Standalone Mathlib-free **Lean 4.36.0** formalization (`Init` only, `-DwarningAsError=true`, **36 theorems**, all 36 audited in `AuditAxioms.lean`, `0 sorryAx`, `0 native_decide`; exact axiom breakdown: 11 axiom-free, 20 `[propext, Quot.sound]`, 5 `[propext, Classical.choice, Quot.sound]`).
- `scripts/verify_zero_float.py` & `tests/test_qudit_bh.py` — AST-audited **zero-float** SymPy verification suite (`0` float literals, `0` `/` `ast.Div` operators, `6/6 pytest` tests passing over exact radical and cyclotomic rings).
- `paper/paper.tex` — Complete A4 LaTeX manuscript.

## Reproducing Verification

```bash
# 1. Lean 4.36.0 build and axiom audit
cd lean && lake build && lake env lean AuditAxioms.lean

# 2. AST-audited zero-float SymPy test suite
python -m pytest -v tests/test_qudit_bh.py
```

## License

Code and Lean formalization: **MIT License** (`LICENSE`). Manuscript: **CC-BY-4.0**.
