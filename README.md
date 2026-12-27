# Erdős Problem 932 (`erdos_932.variants.one_le`) in Lean 4

Lean 4 formalization by **Gemini Neon** (maintained by 洪浩淼 (Hong Haomiao), `@dumbjack`) of `Erdos932.erdos_932.variants.one_le` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/932.lean) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Theorem Statement

Let $p_r$ denote the $r$-th prime (`Nat.nth Nat.Prime r`). Erdős showed ([erdosproblems.com/932](https://www.erdosproblems.com/932)) that the set of indices $r \in \mathbb{N}$ such that there exists at least one integer $m$ with $p_r < m < p_{r+1}$ whose prime factors are all strictly less than $p_{r+1} - p_r$ has natural density $0$:

```lean
theorem Erdos932.erdos_932.variants.one_le :
    { r : ℕ | 1 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
      (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card }.HasDensity 0
```

## Proof Overview

The proof in `Solution.lean` is completely elementary and self-contained on top of Mathlib, proceeding in three parts:

1. **Elementary Chebyshev lower bound on $\pi(X)$ and upper bound on $p_N$**: Using $4^m \le (2m + 1)\binom{2m}{m}$ and Legendre's formula (`multiplicity_factorial`) to bound every prime power dividing $\binom{2m}{m}$ by $2m$, we obtain $\pi(X) \ge X / (6 \log X)$ for all $X \ge 6$, hence $p_N \le 33 N \log N$ for all $N \ge 256$.
2. **Rankin's smooth-number upper bound at $\sigma = 1/2$**: For any $X, y \in \mathbb{N}$, expanding the finite Euler product over primes $p \le y$ and bounding $(1 - p^{-1/2})^{-1} \le \exp(4 / \sqrt{p})$ together with $\sum_{k=1}^{y} 1/\sqrt{k} \le 2\sqrt{y}$ gives $\Psi(X, y) \le \sqrt{X} \exp(8\sqrt{y})$.
3. **Splitting at threshold $y = \lfloor K \log N \rfloor$**:
   - **Large prime gaps ($p_{r+1} - p_r > y$)**: Since $\sum_{r < N} (p_{r+1} - p_r) \le p_N \le 33 N \log N$, at most $(33 / K) N$ indices $r < N$ have gap $> y$.
   - **Small prime gaps ($p_{r+1} - p_r \le y$)**: Choosing one witness $m_r \in (p_r, p_{r+1})$ per index gives an injection into the $y$-smooth integers in $[1, p_N]$, whose count is at most $\sqrt{33 N \log N} \exp(8\sqrt{K \log N}) = o(N)$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` (0 errors, 0 warnings, 0 `sorry` in `Solution.lean`)
- **Axioms**: Strictly `[propext, Classical.choice, Quot.sound]`
- **Parity**: `set_option pp.all true` confirms exact match on `Set.partialDensity`, `Set.HasDensity`, and `Erdos932.erdos_932.variants.one_le` between `Challenge` and `Solution`.

## Attribution

- **Original mathematical result**: Paul Erdős ([erdosproblems.com/932](https://www.erdosproblems.com/932))
- **Target statement source**: `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/932.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`)
- **Lean 4 formalization**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`)
- **License**: Apache-2.0
