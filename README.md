# Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust–Hille Inequalities for Qudit Systems

Companion MIT-licensed formal verification and exact symbolic computation repository for the paper:

> **Lluis Eriksson**, *Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust–Hille Inequalities for Qudit Systems* (2026).

## Main Results Verified

1. **Theorem 1 (Universal Basis-Equivalence Principle):** For any two trace-orthonormal bases $\mathcal{B}_1, \mathcal{B}_2$ of $M_K(\mathbb{C})$ containing $I_K$ and any degree-$d$ operator $A \in M_K(\mathbb{C})^{\otimes n}$,
   $$(K^2 - 1)^{-1/2}\|\hat{A}_{\mathcal{B}_1}\|_{\frac{2d}{d+1}} \le \|\hat{A}_{\mathcal{B}_2}\|_{\frac{2d}{d+1}} \le (K^2 - 1)^{1/2}\|\hat{A}_{\mathcal{B}_1}\|_{\frac{2d}{d+1}},$$
   with an exact $(d,n)$-independent constant $\sqrt{K^2-1}$ attained for all $K \ge 2, d \ge 1$ by an explicit real orthogonal Householder rotation.
2. **Theorem 2 & Proposition 2.2 (Linear-in-$K$ Gell–Mann BH & Samuelson Bound):** Via cyclic $1$-factorization of $K_K$, optimal non-uniform random coloring over disjoint $2\times 2$-block density matrices, and exact Cartan radius $\mu_0(K) = \sqrt{K}\sum_{m=1}^{K-1}(m(m+1))^{-1/2}$, the Gell–Mann BH base drops exponentially from $\frac{3}{2}(K^2-K)$ (Slote–Volberg–Zhang, `arXiv:2406.08509`) to $K + O(\ln^2 K)$. Combining Theorems 1 and 2 resolves the composite-$K$ optimal-exponent gap (`Corollary 2.1`): every trace-orthonormal basis of $M_K(\mathbb{C})$ (including composite-$K$ Heisenberg–Weyl) obeys the optimal exponent $p = \frac{2d}{d+1}$ with linear-in-$K$ base.
3. **Theorem 3 (Prime MUB & Composite Dedekind-$\psi$ Random Coloring):** Random pure-eigenstate coloring cuts prime-$K$ HW constants $(K+1)^d \to (K+1)^{\frac{d+1}{2}}$ and composite-$K$ cyclic HW constants $|\Sigma_K|^d = \Theta(K^{2d}) \to \psi(K)^{\frac{d}{2} + \frac{1}{2(K-1)}} = O((K\log\log K)^{d/2})$ via the projective line $\mathbb{P}^1(\mathbb{Z}_K)$ of size $\psi(K) = K\prod_{p\mid K}(1+1/p)$.
4. **Theorem 4 & Corollary 4.1 (Universal Complex-Hadamard Walk Unitaries & Qudit QFEI Refutation):** Explicit unitaries $\mathbf{U}_{K,d} = H_A D^{(1)}\cdots H_A D^{(k)}$ achieve the exact Parseval limit on $N_K(d) = K^{m(k+2)} \ge K^{d^2/4+d}$ distinct HW monomials for *all* $K \ge 2, d \ge 2$, proving joint tightness $\log \mathrm{BH}_{M_K,\mathcal{B}}^{\le d} = \Theta(d\log K)$ (including Hermitian observables via $Z^1/Z^{K-1}$ disjointness for $K \ge 3$) and refuting the qudit QFEI conjecture for all $K \ge 2$, even on Hermitian unitary involutions $S_{K,d}^2 = I$.
5. **Theorem 5 (Exact $n=d$ Saturation & Rational $n=3$ Separation):** Exact saturation $\mathrm{BH}_{M_2,\mathrm{Pauli}}^{=d}(d) = \sqrt{3}$, exact $2$-qubit nuclear-norm duality $\|H_M\|_{\mathrm{op}} = \|M\|_{S_1}$, and a purely rational order-$3$ $SO(3,\mathbb{Q})$ rotated Heisenberg spin-triangle on $n=3$ qubits with exact spectrum $\{-3^{(4)}, +3^{(4)}\}$ and BH ratio $2.171953\ldots > \frac{21}{10} > \sqrt{3}$.

## Repository Structure

- `lean/QuditBH.lean` & `lean/AuditAxioms.lean` — Standalone Mathlib-free **Lean 4.36.0** formalization (`Init` only, `-DwarningAsError=true`, **34 theorems**, `0 sorryAx`, `0 native_decide`; exact axiom breakdown: 11 axiom-free, 19 `[propext, Quot.sound]`, 4 `[propext, Classical.choice, Quot.sound]`).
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
