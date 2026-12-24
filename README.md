# Positive-Characteristic Entropic PFR Inverse Theory, Hochman Dimension, and the $L$-Subspace Saturation Atlas over $\mathbb{F}_q((t))$

A self-contained mathematical paper, Lean 4.36.0 formalization, and deterministic finite-ring verification suite developing an effective asymmetric entropic Polynomial Freiman-Ruzsa (PFR) inverse theory, a positive-characteristic Hochman dimension and $L$-subspace saturation dichotomy, algebraic and generic exponential separation, and sharp structural obstructions over local function fields $K = \mathbb{F}_q((t))$ ($q = p^f$, every prime $p \ge 2$).

- **AMS-LaTeX manuscript:** [`paper/main.tex`](paper/main.tex)
- **Self-contained Markdown companion:** [`paper/charp_entropy_inverse_dimension.md`](paper/charp_entropy_inverse_dimension.md)
- **Lean 4.36.0 library:** [`lean/`](lean/) (`7,099` lines, `198` public theorems/lemmas across 6 modules + root, `104` flagship theorems audited via `#print axioms`, zero `sorry`, standard axioms only)
- **Deterministic numerical suite:** [`scripts/verify_charp_entropy_inverse.py`](scripts/verify_charp_entropy_inverse.py) (Python 3 standard library only; zero third-party packages; zero random seeds)

---

## Core Results

| Result | Key Quantitative / Structural Statement | Effectiveness & Scope |
| :--- | :--- | :--- |
| **Theorem 1.1** | Effective asymmetric entropic PFR inverse on any finite $p$-torsion abelian group $V$: $\delta(\eta) = \eta \cdot 2^{-\lceil 2/\eta \rceil}$ (independent of $\lvert V \rvert$), $C_p = 64p^3$ ($C_2 = 6$), quotient bound $2C_p \eta \log \lvert V \rvert$, coset KL bound $(1 + 2C_p)\eta \log \lvert V \rvert$, plus exact zero-loss graded-filtration decomposition. | Single-exponentially effective ($q = 1$ Shannon entropy; zero unrefereed preprint dependencies). |
| **Proposition 1.2** | Exact constant-$1$ ultrametric Minkowski $L^q$-entropy superadditivity $H_q(\mu; \mathcal{D}_{s+n}) \ge H_q(\mu; \mathcal{D}_s) + H_q(\mu; \mathcal{D}_n)$ for all $q \in [1, \infty]$, and zero-Besicovitch exact-dimensionality $\dim_{\mathrm{H}}(\mu) = \dim_{\mathrm{P}}(\mu) = D_1(\mu)$ on $\mathcal{O}_L^m$ and every $L$-linear quotient. | Unconditional (no separation assumption). |
| **Theorem 1.3** | Positive-characteristic Hochman dimension & $L$-subspace saturation dichotomy under exponential separation: either $\dim_{\mathrm{H}}(\mu) = s_{\mathrm{sim}}(\Phi, \mathbf{p})$ or $\mu$ saturates a unique maximal nonzero $W_{\max} \le L^m$ with $\dim_{\mathrm{H}}(\mu) = (\dim_L W_{\max})/m + \dim_{\mathrm{H}}(\pi_{\max}\mu)$. When $d = [K : L] = fr = 1$, unconditionally $\dim_{\mathrm{H}}(\mu) = \min(1, H(\mathbf{p}) / \log p)$. | Non-effective (uses compactness in $\mathbb{P}^{m-1}(L)$ via repaired quantifier chain). |
| **Theorem 1.4** | Characteristic-free Cayley-Hamilton algebraic exponential separation over $\mathbb{F}_q[t]$ (separable and purely inseparable), plus $\dim_{\mathrm{P}}(\mathcal{E}(D)) = \dim_{\mathrm{H}}(\mathcal{E}(D)) = 0$ for degree-$B$ polynomial digits $D \subset \mathbb{F}_p[t]$ and an exact $B = 1$ Hensel valuation formula. | Explicit separation constant $c_0 = D C_0$; exact root count $\le B$ independent of word length $n$. |
| **Theorem 1.5** | Sharp Artin-Schreier ($p = 2$, $c_0 = 2$) obstruction atlas for $d = 2$: (1) ramified subfield trap in $\mathbb{F}_2((t))$ ($\lambda = t^2$, $\dim_{\mathrm{H}}(\mu) = \frac{1}{2} < 0.792481$), and (2) full $\mathbb{F}_2[[t]]$-span unramified saturation in $\mathbb{F}_4((t))$ ($\lambda = t$, $\dim_{\mathrm{H}}(\mu) \approx 0.505704 < 0.797393 \approx s_{\mathrm{sim}}$). | Proves proper $L$-subspace saturation is unavoidable whenever $d = fr \ge 2$. |
| **Theorem 1.6** | Exact Frobenius slope-collapse obstruction: $1 + u$ has exact order $p^{\lceil \log_p m \rceil} \bmod u^m$, and every $r$-generated ($r \ge 1$) $\Gamma \le (1 + u\mathbb{F}_q[[u]])^\times$ satisfies $\lvert \Gamma \bmod u^m \rvert \le (p^{\lceil \log_p m \rceil})^r < (pm)^r$ and $\dim_{\mathrm{B}}(\overline{\Gamma}) = 0$. | Explains why two-generator Shmerkin-Wu slope rotation fails structurally in characteristic $p$ (unlike $\mathbb{Z}_p^\times$). |

---

## Proof Architecture Highlights

- **Zero-loss multiscale transfer:** Theorem 1.1(iv) pushes global PFR subgroup invariance down any finite subgroup filtration with $|H| = \prod_j |H_j|$ and zero multiplicative loss, replacing Euclidean boundary overlap with exact coset arithmetic.
- **KL data-processing $\lambda$-propagation + next-block $\mathcal{O}_L$-line fill:** Because multiplication by $\lambda^\ell$ is non-injective on $R_M^m$, KL data processing propagates invariance along $\lambda$-shifts (`Lemma 4.1`), and carry-free shifts $\widetilde{H}_{2K} = \sum_{\ell=0}^{2K} \lambda^\ell H$ fill full-rank $\mathcal{O}_L$-lines in the next block (`Lemma 4.2`).
- **Repaired quantifier chain:** Ordering $K_0, \varepsilon \prec N(K_0) \prec K = M_1 K_0 \prec \eta, \delta \prec s, M = (c_0 - 1)s$ (`Lemma 4.3`) eliminates convergence-defect blowup by $N(K_0)/c$ before passing to the $\mathbb{P}^{m-1}(L)$ compactness limit.
- **Characteristic-free separation:** Cayley-Hamilton over the PID $\mathbb{F}_q[t]$ (`Lemma 5.1`) handles separable and purely inseparable extensions uniformly without Galois conjugates.

---

## Repository Layout

```text
charp-entropy-inverse-dimension/
├── README.md
├── LICENSE                                         # MIT License
├── .github/workflows/ci.yml                        # Python + Lean 4.36.0 CI workflow
├── paper/
│   ├── main.tex                                    # Full AMS-LaTeX manuscript (Sections 1-7)
│   └── charp_entropy_inverse_dimension.md          # Synchronized technical Markdown companion
├── lean/
│   ├── lean-toolchain                              # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                               # Depends ONLY on mathlib4 (fc4f59e5) & teorth/pfr (54dc86a9)
│   ├── lake-manifest.json
│   ├── CharpEntropyInverse.lean                    # Root umbrella module + #print axioms audit (104 flagship theorems)
│   └── CharpEntropyInverse/
│       ├── AsymmetricPFRInverse.lean               # Thm. 1.1(i)-(iii), Lem. 2.1-2.4 (PFR inverse + KVM, 965 lines)
│       ├── GradedFiltrationAndKL.lean              # Thm. 1.1(iv), Lem. 2.5, Lem. 4.1 (filtration & KL lambda-prop, 1,005 lines)
│       ├── UltrametricSuperadditivity.lean         # Prop. 1.2 core, Lem. 3.1, 3.2, 3.4 core (L^q submult, shift, Step A, 958 lines)
│       ├── AlgebraicSeparationAndRoots.lean        # Thm. 1.4(a) matrix core, Lem. 5.1, 5.2(i) p=2, Prop. 6.1 (938 lines)
│       ├── ObstructionAtlas.lean                   # Thm. 1.5 ceilings & c_0=2 sep, Thm. 1.6 U_1 core & limit (1,373 lines)
│       └── HochmanSaturationAssembly.lean          # Lem. 4.2, 4.3 & discrete core of Thm. 1.3(a)-(b) on M=N_blk*K (1,727 lines)
└── scripts/
    ├── verify_charp_entropy_inverse.py             # Deterministic zero-seed controls C1-C8 (Python 3 stdlib only)
    └── verify_lean_audit.py                        # Static hygiene + live lake build & #print axioms auditor
```

---

## Honest Verification Boundary

The Lean 4.36.0 library depends **exclusively** on `mathlib4` (commit `fc4f59e5`) and `teorth/pfr` (commit `54dc86a9`), with **zero unrefereed preprint dependencies**, zero `sorry`, and zero custom axioms (`{propext, Classical.choice, Quot.sound}` only).

| Tier | Scope | Paper Results | Verification Method |
| :--- | :--- | :--- | :--- |
| **Tier 1 (Machine-Verified)** | All finite-scale entropic, algebraic, valuation, filtration, quantifier, and obstruction engines (`7,099` Lean lines, `198` public theorems/lemmas across 6 modules + root, `104` `#print axioms`-audited flagship theorems) | Thm. 1.1, Thm. 1.4(a) (matrix Cayley-Hamilton core over $F[[t]]$), Thm. 1.5 (finite-scale ceilings, $c_0=2$ separation, full-span & strict gaps), Thm. 1.6 ($U_1$ core & limit), discrete core of Prop. 1.2 & Thm. 1.3(a)-(b) (zero-remainder grid $M = N_{\mathrm{blk}}K$, restricted to intrinsic `IsBlockOLLine` subslices); Lem. 2.1-2.5, 3.1, 3.2 (finite depth), 3.4 (core), 4.1-4.3, 5.1 (core), 5.2(i) ($p=2$ isometry/uniqueness/distance); Prop. 6.1, 6.2(i)-(iii) ($U_1$ core) | Certified by Lean 4.36.0 kernel (`lake build` + `#print axioms`) |
| **Tier 2 (Paper-Verified)** | Infinite-scale analytic passages, classical algebraic constructions, and $\mathbb{Z}_p^\times$ contrast: (1) Doob/Chung-Neveu/Breiman/Billingsley exact-dimensionality limits, (2) $\mathbb{P}^{m-1}(L)$ compactness limit ($K_0 \to \infty$), sum/intersection closure & merged-IFS formula (Cor. 4.4), (3) PID free-module basis, Banach/Hensel existence & general $B \ge 2$ Weierstrass/Newton-polygon root count over $\overline{K}$, $\mathcal{O}_K^\times \cong \mathbb{F}_q^\times \times U_1$ splitting & Prop. 6.2(iv) | Prop. 1.2 (ergodic limit), Thm. 1.3 ($K_0 \to \infty$ limit & (c)), Thm. 1.4(a) (PID basis), Thm. 1.4(b) (Hensel existence & $B \ge 2$), Thm. 1.5 (exact $\dim_{\mathrm{H}}$ lower bound via Thm. 1.3), Prop. 6.2(iii)-(iv) | Complete proofs audited on paper against primary published literature |
| **Dual-Litmus Numerics (C1-C8)** | Eight exact finite-ring deterministic controls over $\mathbb{F}_q[t]/(t^m)$: positive saturation in $\mathbb{F}_2((t))$ and $\mathbb{F}_3((t))$ with $0.00 \times 10^0$ $L^q$-defect (C1-C3), both sharp Artin-Schreier counterexamples (C4-C5), graded KL bound (C6), exhaustive 1,023-polynomial $B = 1$ Hensel check (C7), and Frobenius unit orders (C8) | Verbatim Table 2 in `paper/main.tex` | 100% reproducible via Python 3 standard library only (`verify_charp_entropy_inverse.py`) |

---

## Exact Reproduction Commands

### 1. Deterministic Zero-Seed Numerical Controls C1-C8

`scripts/verify_charp_entropy_inverse.py` uses **Python 3 standard library only** (zero third-party packages such as NumPy, SciPy, or SymPy are required):

```bash
python scripts/verify_charp_entropy_inverse.py
```

### 2. Static Repository Audit (Lean tokens, LaTeX closure, Markdown hygiene, privacy)

```bash
python scripts/verify_lean_audit.py --static-only
```

### 3. Full Lean 4.36.0 Build and Live `#print axioms` Verification

Requires [`elan`](https://github.com/leanprover/elan) (which automatically selects `leanprover/lean4:v4.36.0` from `lean/lean-toolchain`):

```bash
cd lean
lake exe cache get
lake build
cd ..
python scripts/verify_lean_audit.py
```

### 4. Compile LaTeX Manuscript (Optional)

```bash
cd paper
pdflatex main.tex && pdflatex main.tex
```

---

## Transparent Authorship & AI-Assistance Notice

This work (author: **FWB1997**, December 2026) was developed with AI-assisted mathematical proof engineering, Lean 4.36.0 formalization, and deterministic finite-ring verification. Every Tier 1 claim is independently certified by the Lean 4.36.0 type-checking kernel against `mathlib4` (`fc4f59e5`) and `teorth/pfr` (`54dc86a9`) with zero `sorry` and standard axioms only; every Tier 2 analytic argument and bibliography entry was audited directly against primary published literature; and all numerical controls C1-C8 are deterministically reproducible without random seeds.

## License

Released under the [MIT License](LICENSE).
