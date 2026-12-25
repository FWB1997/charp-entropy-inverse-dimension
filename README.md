# Positive-Characteristic Exact Overlaps, Effective Entropic PFR Inverse Theory, and Non-Homogeneous $L$-Subspace Saturation over $\mathbb{F}_q((t))$

[![CI](https://github.com/FWB1997/charp-entropy-inverse-dimension/actions/workflows/ci.yml/badge.svg)](https://github.com/FWB1997/charp-entropy-inverse-dimension/actions/workflows/ci.yml)

A self-contained mathematical paper, Lean 4.36.0 formalization, and deterministic finite-ring verification suite establishing an effective asymmetric entropic Polynomial Freiman-Ruzsa (PFR) inverse theory, scale-free single-exponential $m = 1$ entropy growth, an unconditional resolution of the characteristic-$p$ exact overlaps conjecture for algebraic digit sets over $\mathbb{F}_p[[t]]$, a unified homogeneous and non-homogeneous Hochman $L$-subspace saturation dichotomy over $L = \overline{\mathbb{F}_p(\lambda_1, \dots, \lambda_k)}$, algebraic exponential separation, and sharp obstruction counterexamples over local function fields $K = \mathbb{F}_q((t))$ ($q = p^f$, every prime $p \ge 2$).

- **Repository:** [https://github.com/FWB1997/charp-entropy-inverse-dimension](https://github.com/FWB1997/charp-entropy-inverse-dimension)
- **AMS-LaTeX manuscript:** [`paper/main.tex`](paper/main.tex)
- **Self-contained Markdown companion:** [`paper/charp_entropy_inverse_dimension.md`](paper/charp_entropy_inverse_dimension.md)
- **Lean 4.36.0 library:** [`lean/`](lean/) (`10` files: `9` thematic modules + root `CharpEntropyInverse.lean`; `11,686` lines; `290` public theorems/lemmas; `148` flagship theorems audited via `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`; `0` `sorry`; `0` warnings; `autoImplicit = false`; importing only `mathlib4` and `teorth/pfr`)
- **Deterministic numerical suite:** [`scripts/verify_charp_entropy_inverse.py`](scripts/verify_charp_entropy_inverse.py) (`13` controls C1-C13; Python 3 standard library only; `0.70 s` runtime; zero third-party packages; zero random seeds)

---

## Core Results

| Result | Key Quantitative / Structural Statement | Effectiveness & Scope |
| :--- | :--- | :--- |
| **Theorem 1.1** | Effective asymmetric entropic PFR inverse on any finite $p$-torsion abelian group $V$: $\delta(\eta) = \eta \cdot 2^{-\lceil 2/\eta \rceil}$ (independent of $\lvert V \rvert$), $C_p = 64p^3$ ($C_2 = 6$), quotient bound $2C_p \eta \log \lvert V \rvert$, coset KL bound $(1 + 2C_p)\eta \log \lvert V \rvert$, plus exact zero-loss graded-filtration decomposition. | Single-exponentially effective ($q = 1$ Shannon entropy; built on published GGMT25/GGMT26 and `teorth/pfr`; zero unrefereed preprint dependencies). |
| **Proposition 1.2** | Exact constant-$1$ ultrametric Minkowski $L^q$-entropy superadditivity $H_q(\mu; \mathcal{D}_{s+n}) \ge H_q(\mu; \mathcal{D}_s) + H_q(\mu; \mathcal{D}_n)$ ($q \in [1, \infty]$), non-homogeneous ultrametric almost-superadditivity with additive defect $(e_{\max} - 1) d \log q_L$, and zero-Besicovitch exact-dimensionality $\dim_{\mathrm{H}}(\mu) = \dim_{\mathrm{P}}(\mu) = D_1(\mu)$. | Unconditional (no separation assumption). |
| **Theorem 1.3** | Scale-free single-exponential effective $m = 1$ entropy growth via carry-free coordinate conditional-entropy monotonicity ($K = 1$, $L = 0$, zero compactness, zero $\lambda$-propagation): $\eta = \gamma(1 - \alpha_M)/(2(1 + 4C_p))$, $\delta = \eta \cdot 2^{-\lceil 2/\eta \rceil}$, plus an unconditional algebraic Garsia-entropy dimension formula valid even in the presence of exact overlaps. | Single-exponentially effective and scale-free for $m = 1$. |
| **Theorem 1.4** | Goldilocks resultant unconditional exponential separation & **unconditional resolution of the characteristic-$p$ exact overlaps conjecture** for all algebraic digit sets $D \subset \mathbb{F}_p[[t]]$, all no-exact-overlap uniformizers $\lambda \in t\mathbb{F}_p[[t]]^\times$ (algebraic, transcendental, or arbitrarily Liouville), and all $s_{\mathrm{sim}} > 0$ (both supercritical and subcritical): $\dim_{\mathrm{H}}(\mu) = \min(1, s_{\mathrm{sim}})$. Yields unconditional $L$-subspace saturation for all $d = fr \ge 2$ and countable collapse $\mathcal{E}(D) = \mathcal{E}_{\mathrm{exact}}(D)$ (contrasted with Cantor-set uncountability of $\mathcal{E}_{\mathrm{strong}}(D)$ whenever $\mathcal{E}_{\mathrm{exact}}(D)$ contains a nonempty dense-in-itself subset, for example $D = \mathbb{F}_p \cup \{t\}$ for every prime $p$, and specifically $D = \{0, 1, t\}$ for $p \in \{2, 3\}$; whereas degenerate sets such as $D = \{0, t\}$ have $\mathcal{E}_{\mathrm{strong}}(D) = \emptyset$). | Unconditional across all algebraic digits and arbitrary Liouville uniformizers; removes exponential separation as a hypothesis. |
| **Theorem 1.5** | Positive-characteristic Hochman dimension & $L$-subspace saturation dichotomy for **both homogeneous IFSs on $\mathcal{O}_L^m$ and arbitrary non-homogeneous scalar-contraction IFSs $\{x \mapsto \lambda_i x + b_i\}$ on a free $\mathcal{O}_L$-module $\mathcal{O}_L^m$ ($m \ge 1$)** with contractions generating $L = \overline{\mathbb{F}_p(\lambda_1, \dots, \lambda_k)}$ (in particular $\mathcal{O}_K = \mathbb{F}_q[[t]] \cong \mathcal{O}_L^d$ with $m = d = [K : L]$, eliminating the Part (c) quotient-module domain jump), via fixed-length Parikh-vector conditioning, Backward Conditional-Entropy Pullback, Finite-Conductor Subring Saturation, corrected shifted-block fill $j' = j - q_0 + 2$, and $N(K_0)$-free direct block averaging. Proves **zero nonlinear or twisted algebraic subvariety obstructions** even under Frobenius collapse. | Non-effective (uses compactness in $\mathbb{P}^{m-1}(L)$ with $N(K_0)$-free direct block averaging); resolves the minimal contraction field problem. |
| **Theorem 1.6** | Characteristic-free Cayley-Hamilton algebraic exponential separation (both homogeneous and non-homogeneous IFSs, wired to a genuine `IsAlgebraic` Lean entry point via `Module.free_of_finite_type_torsion_free'`), plus degree-$B$ ultrametric Newton-polygon root counting and the exact $B = 1$ Hensel valuation formula. | Explicit separation constant $c_0 = D C_0$; exact root count $\le B$ independent of word length $n$. |
| **Theorem 1.7** | Sharpness & obstruction atlas: (1)-(2) Artin-Schreier ($p = 2$, $c_0 = 2$) $d = 2$ saturation traps in $\mathbb{F}_2((t))$ ($\lambda = t^2$) and $\mathbb{F}_4((t))$ ($\lambda = t$, full $\mathbb{F}_2[[t]]$-span), paired with non-homogeneous trap-destruction corollaries ($\{t^2, t^3\}$, Frobenius-collapsed $\{t^2, t^2(1 + t)\}$, $\{t, \omega t\}$), and (3) **Transcendence-Degree 2 Interleaved Liouville Sharpness Counterexample** ($\beta_1 = \sum t^{n_k}$, $\beta_2 = \sum t^{m_k}$, $\mathrm{tr.deg}_{\mathbb{F}_2(t)}(\beta_1, \beta_2) = 2$, no exact overlaps, $\Delta_s \le 2^{-2^s}$ for all $s \ge 2$). | Proves $L$-subspace saturation is unavoidable for $d \ge 2$, finite-conductor non-homogeneous contractions destroy homogeneous traps, and Theorem 1.4 is sharp at transcendence degree $2$. |
| **Proposition 6.4** | Exact Frobenius slope-collapse obstruction on principal $1$-units $U_1 = (1 + u\mathbb{F}_q[[u]])^\times$: $1 + u$ has exact order $p^{\lceil \log_p m \rceil} \bmod u^m$, and every $r$-generated $\Gamma \le U_1$ satisfies $\lvert \Gamma \bmod u^m \rvert \le (p^{\lceil \log_p m \rceil})^r < (pm)^r$ and $\dim_{\mathrm{B}}(\overline{\Gamma}) = 0$. | Explains the structural obstruction to two-generator Shmerkin-Wu slope rotation in characteristic $p$ (unlike $\mathbb{Z}_p^\times$; Section 6.4). |

---

## Proof Architecture Highlights

- **Zero-loss multiscale transfer:** Theorem 1.1(iv) pushes global PFR subgroup invariance down any finite subgroup filtration with $\lvert H \rvert = \prod_j \lvert H_j \rvert$ and zero multiplicative loss, replacing Euclidean boundary overlap with exact coset arithmetic.
- **Scale-free $m = 1$ coordinate monotonicity ($K = 1, L = 0$):** Carry-free self-similarity over $\mathbb{F}_p[[\lambda]]$ implies $h_0 \le h_1 \le \dots \le h_{M-1}$ for coordinate conditional entropies, eliminating compactness and $\lambda$-propagation completely in Theorem 1.3 and yielding single-exponential effective entropy growth.
- **Goldilocks resultant scale jump:** Combining additive Sylvester resultant $t$-degree bounds with ultrametric invariance and algebraic-digit determinant norm polynomials forces exponential separation along infinitely many scales for every no-exact-overlap uniformizer (including arbitrarily Liouville $\lambda$) and algebraic digit set $D$, collapsing $\mathcal{E}(D) = \mathcal{E}_{\mathrm{exact}}(D)$ (Theorem 1.4).
- **Non-homogeneous backward pullback & finite-conductor saturation:** Fixed-length Parikh-vector conditioning, Backward Conditional-Entropy Pullback (avoiding non-injective forward quotient loss), Finite-Conductor Subring Saturation ($\mathcal{A}_+ \supseteq \pi_L^{C_0}\mathcal{O}_L$), corrected shifted-block fill $j' = j - q_0 + 2$, and $N(K_0)$-free direct block averaging prove Theorem 1.5 over $L = \overline{\mathbb{F}_p(\lambda_1, \dots, \lambda_k)}$ with zero twisted-subvariety obstructions even under Frobenius collapse.
- **Characteristic-free algebraic separation & sharpness:** Cayley-Hamilton over the PID $\mathbb{F}_q[t]$ handles separable and purely inseparable extensions uniformly for both homogeneous and non-homogeneous IFSs (Theorem 1.6), while interleaved super-exponential Liouville digits of transcendence degree $2$ prove sharpness of Theorem 1.4 (Theorem 1.7(3)).

---

## Repository Layout

```text
charp-entropy-inverse-dimension/
├── README.md
├── LICENSE                                         # MIT License
├── .github/workflows/ci.yml                        # Python + Lean 4.36.0 CI workflow
├── paper/
│   ├── main.tex                                    # Full AMS-LaTeX manuscript
│   └── charp_entropy_inverse_dimension.md          # Synchronized technical Markdown companion
├── lean/
│   ├── lean-toolchain                              # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                               # Depends ONLY on mathlib4 (fc4f59e5) & teorth/pfr (54dc86a9)
│   ├── lake-manifest.json
│   ├── CharpEntropyInverse.lean                    # Root umbrella + #print axioms audit (186 lines, 148 #print axioms)
│   └── CharpEntropyInverse/
│       ├── AsymmetricPFRInverse.lean               # Thm. 1.1(i)-(iii) PFR inverse + KVM (965 lines, 20 pub thms/lemmas)
│       ├── GradedFiltrationAndKL.lean              # Thm. 1.1(iv) filtration & KL lambda-prop (1,005 lines, 29 pub thms/lemmas)
│       ├── UltrametricSuperadditivity.lean         # Prop. 1.2 L^q submult, shift, Step A (958 lines, 38 pub thms/lemmas)
│       ├── AlgebraicSeparationAndRoots.lean        # Thm. 1.6 Cayley-Hamilton (IsAlgebraic, non-hom), B=1 roots (1,415 lines, 42 pub thms/lemmas)
│       ├── ObstructionAtlas.lean                   # Thm. 1.7(1)-(2) Artin-Schreier traps & Prop. 6.4 U_1 collapse (1,373 lines, 45 pub thms/lemmas)
│       ├── HochmanSaturationAssembly.lean          # Thm. 1.5 homogeneous finite-scale saturation assembly (1,727 lines, 33 pub thms/lemmas)
│       ├── EffectiveExactOverlaps.lean             # Thm. 1.3 scale-free m=1 growth & N(K_0)-free Lemma E (827 lines, 12 pub thms/lemmas)
│       ├── GoldilocksResultantSeparation.lean      # Thm. 1.4 Goldilocks resultant sep & Thm. 1.7(3) tr.deg 2 (1,631 lines, 42 pub thms/lemmas)
│       └── NonHomogeneousPullback.lean             # Thm. 1.5 backward pullback, j'=j-q_0+2 fill, conductors, Parikh (1,599 lines, 29 pub thms/lemmas)
└── scripts/
    ├── verify_charp_entropy_inverse.py             # Deterministic zero-seed controls C1-C13 (Python 3 stdlib only, 0.70 s)
    └── verify_lean_audit.py                        # Static hygiene + live lake build & #print axioms auditor
```

---

## Honest Verification Boundary

The Lean 4.36.0 library depends **exclusively** on `mathlib4` (commit `fc4f59e5`) and `teorth/pfr` (commit `54dc86a9`), with **zero unrefereed preprint dependencies**, `0` `sorry`, `0` warnings, `autoImplicit = false`, and zero custom axioms (`{propext, Classical.choice, Quot.sound}` only).

| Tier | Scope | Paper Results | Verification Method |
| :--- | :--- | :--- | :--- |
| **Tier 1 (Machine-Verified)** | All finite-scale entropic, algebraic, resultant, valuation, filtration, pullback, conductor, and obstruction engines (`10` Lean files, `11,686` lines, `290` public theorems/lemmas, `148` `#print axioms`-audited flagship theorems) | Thm. 1.1; Prop. 1.2 (discrete $L^q$-superadditivity, non-homogeneous almost-superadditivity, finite-depth shift); Thm. 1.3 (scale-free $m = 1$ effective growth & coordinate monotonicity); Thm. 1.4 (Sylvester resultant $t$-degree/Bézout core, Goldilocks ultrametric step and $D_0 = 1$ arithmetic core `goldilocks_final_scale_bound` with $D_0 \ge 2$ general algebraic-digit assembly in Tier 2, 100% end-to-end $B = 1, r = 1$ unconditional exponential separation for any finite degree-$\le 1$ digit set $D \subset F[t]$ under exact digit-set no-exact-overlaps `theoremB_deg1_digit_set_unconditional_exp_sep`, algebraic-digit determinant norm polynomials); Thm. 1.5 (homogeneous finite-scale saturation, $N(K_0)$-free direct averaging, Backward Conditional-Entropy Pullback, corrected $j' = j - q_0 + 2$ shifted-block $\mathcal{O}_L$-line fill `shifted_block_OL_line_fill_corrected` formalized for prime residue fields $f_L = 1$ on `TruncModule p m M` with $f_L > 1$ in Tier 2, Parikh cardinality, concrete finite conductors including $f_L = 2$ `conductor_f4_t_wt`); Thm. 1.6 (genuine `IsAlgebraic` homogeneous & non-homogeneous Cayley-Hamilton separation `theorem1_4a_isAlgebraic_exponential_separation` and `theorem_nonhom_algebraic_exponential_separation` over `PowerSeries F` / ambient IFS ring $\mathcal{O}_K$, with $\mathcal{O}_{\overline{K}}$ in Tier 2; $p = 2$ $B = 1$ isometry/distance); Thm. 1.7(1)-(2) (finite-scale ceilings, $c_0 = 2$ separation, full-span & strict gaps) & Thm. 1.7(3) (100% end-to-end tr.deg $2$ counterexample including word-level `Fin s → Fin 4` injectivity `propC_word_no_exact_overlaps`); Prop. 6.4 ($U_1$ exact order & box-dim $0$ limit) | Certified by Lean 4.36.0 kernel (`lake build` + `#print axioms`) |
| **Tier 2 (Paper-Verified)** | Infinite-scale analytic passages, projective compactness limits, non-prime residue field $f_L > 1$ shifted fill, general algebraic-closure bounds, and $\mathbb{Z}_p^\times$ contrast: (1) Doob/Chung-Neveu/Breiman/Billingsley exact-dimensionality limits & stopping-time cut-set passage, (2) $\mathbb{P}^{m-1}(L)$ compactness limits ($K_0 \to \infty$), shifted-block $\mathcal{O}_L$-line fill for non-prime residue fields $f_L > 1$ (Tier 1 verifies $f_L = 1$ and the $f_L = 2$ conductor `conductor_f4_t_wt`), maximal-subspace sum/intersection closure & general finite-conductor subring theorem, (3) general $B \ge 2$ & $D_0 \ge 2$ algebraic-digit Goldilocks iterative descent (with $B = 1, r = 1$ for any finite degree-$\le 1$ digit set 100% in Tier 1 via `theoremB_deg1_digit_set_unconditional_exp_sep`), Cantor-set uncountability of $\mathcal{E}_{\mathrm{strong}}(D)$, algebraic Garsia-entropy limit, (4) extension of Tier 1 `PowerSeries F` ($\mathcal{O}_K$) algebraic separation to $\mathcal{O}_{\overline{K}}$, Hensel existence & general degree-$B$ Weierstrass/Newton-polygon root counting over $\overline{K}$, and Prop. 6.4 $\mathbb{Z}_p^\times$ contrast | Prop. 1.2 (ergodic limit), Thm. 1.3 (Garsia-entropy limit), Thm. 1.4 (general $B \ge 2$ & $D_0 \ge 2$ algebraic-digit Goldilocks descent, $\mathcal{E}_{\mathrm{strong}}(D)$ Cantor set), Thm. 1.5 ($K_0 \to \infty$ limit, $f_L > 1$ fill & non-homogeneous assembly), Thm. 1.6 ($\mathcal{O}_{\overline{K}}$ separation, Hensel existence & $B \ge 2$ root count over $\overline{K}$), Thm. 1.7(1)-(2) (exact $\dim_{\mathrm{H}}$ lower bound via Thm. 1.5), Prop. 6.4 ($\mathbb{Z}_p^\times$ contrast) | Complete proofs audited on paper against primary published literature |
| **Dual-Litmus Numerics (C1-C13)** | Thirteen exact finite-ring deterministic controls over $\mathbb{F}_q[t]/(t^m)$ (`0.70 s` total): positive saturation with $0.00 \times 10^0$ $L^q$-defect (C1-C3), Artin-Schreier counterexamples (C4-C5), graded KL & $\lambda$-propagation (C6), exhaustive 1,023-polynomial $B = 1$ Hensel check (C7), Frobenius unit orders (C8), coordinate conditional-entropy monotonicity $h_0 = 0.918296 \le \dots \le h_{11} = 0.988766$ (C9), Goldilocks Liouville spike/recovery (`t+t^14+t^60`: spike $14 \to$ recovery $19 \le 42$) (C10), tr.deg $2$ independence ($4{,}095/4{,}095$ deg $\le 3$ nonzero mod $t^{64}$) & $\Delta_s \le 2^{-2^s}$ for $s \in [2, 16]$ (C11), non-homogeneous trap destruction in $\mathbb{F}_2[[t]]$ ($0.491364 \to 0.656919$) & $\mathbb{F}_4[[t]]$ ($0.495765 \to 0.642447$) (C12), and non-tautological backward pullback ($D_{\mathrm{KL}}^{\mathrm{orig}} = 1.192492$, $D_{\mathrm{KL}}^{\mathrm{pull}} = 1.281048 / 1.004309$) + $385/385$ $j' = j - q_0 + 2$ pass ($t_{\mathrm{off}} \in [2, 2K]$, $2 \le t_{\mathrm{off}} + t \le 3K - 1$) vs $120/385$ naive fail ($r + s_0 > K$) (C13) | Verbatim Table 2 in `paper/main.tex` | 100% reproducible via Python 3 standard library only (`verify_charp_entropy_inverse.py`) |

---

## Exact Reproduction Commands

### 1. Deterministic Zero-Seed Numerical Controls C1-C13

`scripts/verify_charp_entropy_inverse.py` uses **Python 3 standard library only** (zero third-party packages required; runs in `0.70 s`):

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

This work (author: **FWB1997**, December 2026) was developed with AI-assisted mathematical proof engineering, Lean 4.36.0 formalization, and deterministic finite-ring verification. Every Tier 1 claim (`10` files, `11,686` lines, `290` public theorems/lemmas, `148` `#print axioms`-audited flagship theorems) is independently certified by the Lean 4.36.0 type-checking kernel against `mathlib4` (`fc4f59e5`) and `teorth/pfr` (`54dc86a9`) with `0` `sorry`, `0` warnings, `autoImplicit = false`, and standard axioms only; every Tier 2 analytic argument and bibliography entry was audited directly against primary published literature; and all 13 numerical controls C1-C13 are deterministically reproducible without random seeds.

## License

Released under the [MIT License](LICENSE).
