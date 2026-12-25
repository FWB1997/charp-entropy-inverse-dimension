module

public import CharpEntropyInverse.AlgebraicSeparationAndRoots
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Goldilocks Resultant Separation, Degree-1 Unconditional Separation, and Transcendence-Degree 2 Sharpness

This module proves unconditionally (ZERO `sorry`, ZERO custom axioms, ZERO warnings):

1. **Section 1 — Additive Sylvester Resultant `t`-Degree Bound & Bézout Core (Theorem B Algebraic Core)**:
   - `tDeg`, `tDeg_mul`: max `t`-degree of coefficients of `P ∈ F[t][X]` and its additivity.
   - `sylvester_resultant_tDegree_le`: `(Polynomial.resultant P Q m n).natDegree ≤ T * n + B * m`.
   - `sylvester_bezout_identity`: existence of Bézout cofactors `U * P + V * Q = C (resultant P Q m n)`.
   - `goldilocks_resultant_ultrametric_step`: ultrametric invariance and resultant degree upper bound
     for `Q_tilde(λ)` when `(λ - α).order > res.natDegree`.
   - `goldilocks_final_scale_bound`: arithmetic core of the Goldilocks scale-jump inequality.

2. **Section 2 — 100% End-to-End `B = 1` Unconditional Goldilocks Separation (`Theorem B`, `B = 1, r = 1`)**:
   - `theoremB_deg1_goldilocks_step`: single Goldilocks scale-jump step via Euclidean GCD in `F[X]`.
   - `theoremB_deg1_unconditional_exp_sep`: existence of infinitely many scales `s` with uniform
     order bound `≤ 6 * s` for all nonzero degree-`< s` linear-in-`t` difference polynomials.
   - `theoremB_deg1_digit_set_unconditional_exp_sep`: general finite degree-`≤ 1` digit-set version
     assuming ONLY the exact digit-set no-exact-overlaps condition on `wordPoint`.

3. **Section 3 — Algebraic-Digits Determinant Norm Polynomial (`Theorem B` Algebraic Digits Core)**:
   - `algDigitsMatrix`: polynomial matrix `M_P(X) ∈ M_{D₀}(F[t][X])` for algebraic digits.
   - `alg_digits_det_X_deg_le`: `F_P.natDegree ≤ D₀ * (n - 1)`.
   - `alg_digits_det_t_deg_le`: `tDeg F_P ≤ D₀ * C₀` (constant independent of `n`).
   - `alg_digits_order_le_det_order`: `(g * P(λ)).order ≤ (F_P(t, λ)).order`.

4. **Section 4 — Proposition C (Transcendence-Degree 2 Sharpness Counterexample, 100% End-to-End)**:
   - `expN`, `expM`, `beta1`, `beta2`: interleaved super-exponential Liouville series over `𝔽₂[[t]]`.
   - `propC_fails_exp_sep_all_scales`: exponential separation fails at EVERY scale `s ≥ 2` with
     order `≥ 2 ^ s`.
   - `propC_algebraic_independence`: `beta1, beta2` are algebraically independent over `𝔽₂(t)`.
   - `propC_no_exact_overlaps`: no exact overlaps (`P₀ + P₁ * beta1 + P₂ * beta2 = 0 → P₀ = P₁ = P₂ = 0`).
   - `propC_word_no_exact_overlaps`: length-`s` word injectivity for `wordPoint X propCDigit` over `Fin 4`.

5. **Section 5 — General `(B', D₀, r)` Goldilocks Resultant Descent Assembly (`paper/main.tex` Lemma 5.5(i) Steps 3–6)**:
   - `goldilocks_final_scale_bound_general`: arbitrary `(B', D₀, r, n)` and rational `R_n` scale-jump inequalities.
   - `theoremB_general_B_D0_goldilocks_assembly`: end-to-end 6-step Goldilocks resultant descent theorem
     over any commutative `F[t]`-algebra `(R_bar, ι)` with a non-archimedean valuation `v : R_bar → WithTop ℚ`.
   - `powerSeries_order_satisfies_val_axioms`: non-vacuousness verification on `PowerSeries F`.
-/

@[expose] public section

open scoped BigOperators
open Polynomial PowerSeries Matrix Finset

namespace CharpEntropyInverse

/-! ## Section 1: Additive Sylvester Resultant `t`-Degree Bound & Bézout Core -/

/-- Maximum `t`-degree among the `F[t]`-coefficients of a bivariate polynomial `P ∈ F[t][X]`. -/
noncomputable def tDeg {F : Type*} [Semiring F] (P : Polynomial (Polynomial F)) : ℕ :=
  P.support.sup (fun i => (P.coeff i).natDegree)

lemma tDeg_coeff_le {F : Type*} [Semiring F] (P : Polynomial (Polynomial F)) (i : ℕ) :
    (P.coeff i).natDegree ≤ tDeg P := by
  by_cases hi : i ∈ P.support
  · exact Finset.le_sup (f := fun j => (P.coeff j).natDegree) hi
  · rw [Polynomial.notMem_support_iff.mp hi, Polynomial.natDegree_zero]
    exact Nat.zero_le _

lemma tDeg_le_iff {F : Type*} [Semiring F] {P : Polynomial (Polynomial F)} {d : ℕ} :
    tDeg P ≤ d ↔ ∀ i, (P.coeff i).natDegree ≤ d := by
  constructor
  · intro h i
    exact (tDeg_coeff_le P i).trans h
  · intro h
    exact Finset.sup_le fun i _ => h i

lemma tDeg_zero {F : Type*} [Semiring F] : tDeg (0 : Polynomial (Polynomial F)) = 0 := by
  simp [tDeg]

lemma tDeg_one {F : Type*} [Semiring F] : tDeg (1 : Polynomial (Polynomial F)) = 0 := by
  refine Nat.le_zero.mp (tDeg_le_iff.mpr fun i => ?_)
  by_cases hi : i = 0
  · subst hi; simp
  · simp [Polynomial.coeff_one, hi]

lemma tDeg_C {F : Type*} [Semiring F] (p : Polynomial F) :
    tDeg (Polynomial.C p) = p.natDegree := by
  apply le_antisymm
  · rw [tDeg_le_iff]
    intro i
    by_cases hi : i = 0
    · subst hi; simp
    · simp [Polynomial.coeff_C, hi]
  · simpa using tDeg_coeff_le (Polynomial.C p) 0

lemma tDeg_add_le {F : Type*} [Semiring F] (P Q : Polynomial (Polynomial F)) :
    tDeg (P + Q) ≤ max (tDeg P) (tDeg Q) := by
  rw [tDeg_le_iff]
  intro i
  rw [Polynomial.coeff_add]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le_max (tDeg_coeff_le P i) (tDeg_coeff_le Q i))

lemma tDeg_finset_sum_le {F ι : Type*} [Semiring F] (s : Finset ι)
    (f : ι → Polynomial (Polynomial F)) {d : ℕ} (h : ∀ i ∈ s, tDeg (f i) ≤ d) :
    tDeg (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tDeg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (tDeg_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma tDeg_mul_le {F : Type*} [Semiring F] (P Q : Polynomial (Polynomial F)) :
    tDeg (P * Q) ≤ tDeg P + tDeg Q := by
  rw [tDeg_le_iff]
  intro k
  rw [Polynomial.coeff_mul]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun ij _ => ?_⟩
  exact Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add (tDeg_coeff_le P ij.1) (tDeg_coeff_le Q ij.2))

lemma tDeg_finset_prod_le {F ι : Type*} [CommSemiring F] (s : Finset ι)
    (f : ι → Polynomial (Polynomial F)) :
    tDeg (∏ i ∈ s, f i) ≤ ∑ i ∈ s, tDeg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tDeg_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (tDeg_mul_le _ _).trans (Nat.add_le_add_left ih _)

/-- Top-degree coefficient multiplication identity in `F[t]`. -/
private lemma coeff_mul_add_of_natDegree_le {F : Type*} [Semiring F]
    {p q : Polynomial F} {d₁ d₂ : ℕ} (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (d₁, d₂)]
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hcases : d₁ < ij.1 ∨ d₂ < ij.2 := by
      by_contra h
      push Not at h
      apply hne
      ext <;> omega
    rcases hcases with h1 | h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro hnot
    exact absurd (by simp : (d₁, d₂) ∈ Finset.antidiagonal (d₁ + d₂)) hnot

/-- Additivity of `tDeg` for nonzero bivariate polynomials over an integral domain `F`. -/
theorem tDeg_mul {F : Type*} [CommRing F] [IsDomain F] {P Q : Polynomial (Polynomial F)}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    tDeg (P * Q) = tDeg P + tDeg Q := by
  refine le_antisymm (tDeg_mul_le P Q) ?_
  let dP := tDeg P
  let dQ := tDeg Q
  let topP : Polynomial F := ∑ i ∈ P.support, Polynomial.monomial i ((P.coeff i).coeff dP)
  let topQ : Polynomial F := ∑ j ∈ Q.support, Polynomial.monomial j ((Q.coeff j).coeff dQ)
  have htopP_coeff : ∀ i, topP.coeff i = (P.coeff i).coeff dP := by
    intro i
    change (Polynomial.lcoeff F i) (∑ x ∈ P.support, Polynomial.monomial x ((P.coeff x).coeff dP)) =
      (P.coeff i).coeff dP
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hi : i ∈ P.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; exact Finsupp.single_eq_of_ne hbi.symm
      · intro hnot; exact absurd hi hnot
    · have h0 : ∑ x ∈ P.support, (Polynomial.monomial x ((P.coeff x).coeff dP)).coeff i = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxi : x ≠ i := fun h => hi (h ▸ hx)
        exact Finsupp.single_eq_of_ne hxi.symm
      rw [h0, Polynomial.notMem_support_iff.mp hi, Polynomial.coeff_zero]
  have htopQ_coeff : ∀ j, topQ.coeff j = (Q.coeff j).coeff dQ := by
    intro j
    change (Polynomial.lcoeff F j) (∑ x ∈ Q.support, Polynomial.monomial x ((Q.coeff x).coeff dQ)) =
      (Q.coeff j).coeff dQ
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hj : j ∈ Q.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; exact Finsupp.single_eq_of_ne hbj.symm
      · intro hnot; exact absurd hj hnot
    · have h0 : ∑ x ∈ Q.support, (Polynomial.monomial x ((Q.coeff x).coeff dQ)).coeff j = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxj : x ≠ j := fun h => hj (h ▸ hx)
        exact Finsupp.single_eq_of_ne hxj.symm
      rw [h0, Polynomial.notMem_support_iff.mp hj, Polynomial.coeff_zero]
  have htopP_ne : topP ≠ 0 := by
    have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
    obtain ⟨i, hi, hid⟩ := Finset.exists_mem_eq_sup P.support hne (fun j => (P.coeff j).natDegree)
    intro h0
    have hc : topP.coeff i = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [htopP_coeff, show dP = (P.coeff i).natDegree from hid] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hi) hc
  have htopQ_ne : topQ ≠ 0 := by
    have hne : Q.support.Nonempty := Polynomial.support_nonempty.mpr hQ
    obtain ⟨j, hj, hjd⟩ := Finset.exists_mem_eq_sup Q.support hne (fun l => (Q.coeff l).natDegree)
    intro h0
    have hc : topQ.coeff j = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [htopQ_coeff, show dQ = (Q.coeff j).natDegree from hjd] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj) hc
  have hprod_ne : topP * topQ ≠ 0 := mul_ne_zero htopP_ne htopQ_ne
  obtain ⟨k, hk⟩ := exists_coeff_ne_zero hprod_ne
  have hcoeff_eq : ((P * Q).coeff k).coeff (dP + dQ) = (topP * topQ).coeff k := by
    rw [Polynomial.coeff_mul, ← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Polynomial.lcoeff_apply,
      coeff_mul_add_of_natDegree_le (tDeg_coeff_le P ij.1) (tDeg_coeff_le Q ij.2),
      htopP_coeff, htopQ_coeff]
  have hne_coeff : ((P * Q).coeff k).coeff (dP + dQ) ≠ 0 := by
    rw [hcoeff_eq]; exact hk
  have hle_k : dP + dQ ≤ ((P * Q).coeff k).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hne_coeff
  exact hle_k.trans (tDeg_coeff_le (P * Q) k)

/-- **Additive Sylvester Resultant `t`-Degree Bound**:
For `P, Q ∈ F[t][X]` with `tDeg P ≤ T` and `tDeg Q ≤ B`, the `(m, n)` Sylvester resultant
`Polynomial.resultant P Q m n ∈ F[t]` has `t`-degree at most `T * n + B * m`. -/
theorem sylvester_resultant_tDegree_le {F : Type*} [CommRing F]
    (P Q : Polynomial (Polynomial F)) {T B m n : ℕ}
    (hP : tDeg P ≤ T) (hQ : tDeg Q ≤ B) :
    (Polynomial.resultant P Q m n).natDegree ≤ T * n + B * m := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  have hsign : (Equiv.Perm.sign σ • ∏ j : Fin (m + n),
      Polynomial.sylvester P Q m n (σ j) j).natDegree ≤
      (∏ j : Fin (m + n), Polynomial.sylvester P Q m n (σ j) j).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsign.trans ?_
  refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
  have hcol : ∀ j : Fin (m + n),
      (Polynomial.sylvester P Q m n (σ j) j).natDegree ≤ if (j : ℕ) < m then B else T := by
    intro j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
        Fin.val_castAdd, j₁.isLt, ↓reduceIte]
      split_ifs
      · exact (tDeg_coeff_le Q _).trans hQ
      · simp
    | right j₂ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right,
        Fin.val_natAdd, show ¬(m + (j₂ : ℕ) < m) by omega, ↓reduceIte]
      split_ifs
      · exact (tDeg_coeff_le P _).trans hP
      · simp
  calc
    ∑ j : Fin (m + n), (Polynomial.sylvester P Q m n (σ j) j).natDegree
        ≤ ∑ j : Fin (m + n), (if (j : ℕ) < m then B else T) :=
          Finset.sum_le_sum fun j _ => hcol j
    _ = ∑ j₁ : Fin m, (if ((Fin.castAdd n j₁ : Fin (m + n)) : ℕ) < m then B else T) +
        ∑ j₂ : Fin n, (if ((Fin.natAdd m j₂ : Fin (m + n)) : ℕ) < m then B else T) :=
          Fin.sum_univ_add _
    _ = ∑ _j₁ : Fin m, B + ∑ _j₂ : Fin n, T := by
          congr 1
          · refine Finset.sum_congr rfl fun j₁ _ => ?_
            simp [j₁.isLt]
          · refine Finset.sum_congr rfl fun j₂ _ => ?_
            simp [show ¬(m + (j₂ : ℕ) < m) by omega]
    _ = T * n + B * m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring

/-- **Sylvester Bézout Identity**:
For `P, Q ∈ R[X]` with `P.natDegree ≤ m`, `Q.natDegree ≤ n`, and `1 ≤ m` or `1 ≤ n`,
there exist `U, V ∈ R[X]` such that `U * P + V * Q = C (resultant P Q m n)`. -/
theorem sylvester_bezout_identity {R : Type*} [CommRing R]
    (P Q : Polynomial R) {m n : ℕ}
    (hm : P.natDegree ≤ m) (hn : Q.natDegree ≤ n) (hmn : 1 ≤ m ∨ 1 ≤ n) :
    ∃ U V : Polynomial R, U * P + V * Q = Polynomial.C (Polynomial.resultant P Q m n) := by
  have hne : m ≠ 0 ∨ n ≠ 0 := by omega
  obtain ⟨U, V, _, _, hUV⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant P Q hm hn hne
  exact ⟨U, V, by rw [mul_comm U P, mul_comm V Q, hUV]⟩

/-- **Goldilocks Resultant Ultrametric Step**:
If `α ∈ F[[t]]` is a root of `P_min ∈ F[t][X]`, `res = resultant P_min Q_tilde D_n d_Q ≠ 0`,
and `(λ - α).order > res.natDegree`, then `Q_tilde(λ)` and `Q_tilde(α)` have the same
power-series order, and this order is at most `res.natDegree`. -/
theorem goldilocks_resultant_ultrametric_step {F : Type*} [Field F]
    (P_min Q_tilde : Polynomial (Polynomial F)) {D_n d_Q : ℕ}
    (hD : P_min.natDegree = D_n) (hd : Q_tilde.natDegree = d_Q)
    (hD1 : 1 ≤ D_n) (_hd1 : 1 ≤ d_Q)
    (lam alpha : PowerSeries F)
    (hroot : P_min.eval₂ (algebraMap (Polynomial F) (PowerSeries F)) alpha = 0)
    (hres : Polynomial.resultant P_min Q_tilde D_n d_Q ≠ 0)
    (hclose : ((Polynomial.resultant P_min Q_tilde D_n d_Q).natDegree : ℕ∞) <
      (lam - alpha).order) :
    let f := algebraMap (Polynomial F) (PowerSeries F)
    (Q_tilde.eval₂ f lam).order = (Q_tilde.eval₂ f alpha).order ∧
      (Q_tilde.eval₂ f lam).order ≤
        ((Polynomial.resultant P_min Q_tilde D_n d_Q).natDegree : ℕ∞) := by
  intro f
  set res := Polynomial.resultant P_min Q_tilde D_n d_Q
  have hroot' : P_min.eval₂ f alpha = 0 := hroot
  obtain ⟨U, V, hUV⟩ := sylvester_bezout_identity P_min Q_tilde (le_of_eq hD) (le_of_eq hd)
    (Or.inl hD1)
  have heval_bezout := congrArg (Polynomial.eval₂RingHom f alpha) hUV
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, hroot', mul_zero, zero_add] at heval_bezout
  have hQalpha_le_res : (Q_tilde.eval₂ f alpha).order ≤ (res.natDegree : ℕ∞) := by
    have h1 : (Q_tilde.eval₂ f alpha).order ≤ (f res).order := by
      rw [← heval_bezout]
      exact le_add_self.trans (PowerSeries.le_order_mul _ _)
    have h2 : (f res).order ≤ (res.natDegree : ℕ∞) := by
      rw [algebraMap_poly_to_powerSeries]
      exact poly_order_le_natDegree hres
    exact h1.trans h2
  have hdvd : (lam - alpha) ∣ (Q_tilde.eval₂ f lam - Q_tilde.eval₂ f alpha) := by
    rw [← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub lam alpha (Q_tilde.map f)
  have hdiff_ge : (lam - alpha).order ≤ (Q_tilde.eval₂ f lam - Q_tilde.eval₂ f alpha).order := by
    obtain ⟨w, hw⟩ := hdvd
    rw [hw]
    exact le_self_add.trans (PowerSeries.le_order_mul _ _)
  have hlt : (Q_tilde.eval₂ f alpha).order <
      (Q_tilde.eval₂ f lam - Q_tilde.eval₂ f alpha).order :=
    lt_of_le_of_lt hQalpha_le_res (lt_of_lt_of_le hclose hdiff_ge)
  have heq : (Q_tilde.eval₂ f lam).order = (Q_tilde.eval₂ f alpha).order := by
    have hsplit : Q_tilde.eval₂ f lam =
        Q_tilde.eval₂ f alpha + (Q_tilde.eval₂ f lam - Q_tilde.eval₂ f alpha) := by ring
    rw [hsplit, PowerSeries.order_add_of_order_ne _ _ (ne_of_lt hlt),
      min_eq_left (le_of_lt hlt)]
  exact ⟨heq, heq.symm ▸ hQalpha_le_res⟩

/-- **Goldilocks Final Scale Bound (Theorem B Steps 4–6 Arithmetic Core)**:
For `C_B = 2*B^3 + 4*B + 4` and `s = R_n / (2*B)`, if `R_n > (2*B^2 + 4)*r*n - 1` and
`n ≥ 2*B^3 + B^2 + 2*B + 1`, then `e * v_Pmin + v_Qtilde ≤ C_B * r * s` and `s ≥ n`. -/
theorem goldilocks_final_scale_bound {B r n R_n e v_Pmin v_Qtilde : ℕ}
    (hB : 1 ≤ B) (hr : 1 ≤ r)
    (hn : 2 * B ^ 3 + B ^ 2 + 2 * B + 1 ≤ n)
    (hR : (2 * B ^ 2 + 4) * r * n - 1 < R_n)
    (he : e ≤ B)
    (hP : v_Pmin ≤ r * n + B + B * R_n)
    (hQ : v_Qtilde < R_n) :
    let C_B := 2 * B ^ 3 + 4 * B + 4
    let s := R_n / (2 * B)
    e * v_Pmin + v_Qtilde ≤ C_B * r * s ∧ n ≤ s := by
  intro C_B s
  have h2B_pos : 0 < 2 * B := by omega
  have hR_ge : (2 * B ^ 2 + 4) * r * n ≤ R_n := by omega
  have hs_ge_n : n ≤ s := by
    rw [Nat.le_div_iff_mul_le h2B_pos]
    have hB2 : 2 * B ≤ (2 * B ^ 2 + 4) * r := by nlinarith
    calc
      n * (2 * B) = (2 * B) * n := Nat.mul_comm _ _
      _ ≤ (2 * B ^ 2 + 4) * r * n := Nat.mul_le_mul_right n hB2
      _ ≤ R_n := hR_ge
  have hR_le : R_n ≤ 2 * B * s + (2 * B - 1) := by
    have hdiv := Nat.div_add_mod R_n (2 * B)
    have hmod : R_n % (2 * B) < 2 * B := Nat.mod_lt R_n h2B_pos
    change 2 * B * s + R_n % (2 * B) = R_n at hdiv
    omega
  have hQ_le : v_Qtilde ≤ R_n := le_of_lt hQ
  have hmain : e * v_Pmin + v_Qtilde ≤ C_B * r * s := by
    have h1 : e * v_Pmin ≤ B * (r * n + B + B * R_n) := Nat.mul_le_mul he hP
    have h2 : B * (r * n + B + B * R_n) + R_n ≤
        B * r * s + B ^ 2 + (B ^ 2 + 1) * (2 * B * s + 2 * B) := by
      have hRn_le : R_n ≤ 2 * B * s + 2 * B := by omega
      have hns : B * (r * n) ≤ B * r * s := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left B (Nat.mul_le_mul_left r hs_ge_n)
      nlinarith
    have h3 : B * r * s + B ^ 2 + (B ^ 2 + 1) * (2 * B * s + 2 * B) ≤ C_B * r * s := by
      have hCB : C_B = 2 * B ^ 3 + 4 * B + 4 := rfl
      have htail : B ^ 2 + (B ^ 2 + 1) * (2 * B) ≤ s := by
        calc
          B ^ 2 + (B ^ 2 + 1) * (2 * B) = 2 * B ^ 3 + B ^ 2 + 2 * B := by ring
          _ ≤ n := by omega
          _ ≤ s := hs_ge_n
      have hs_r : s ≤ r * s := Nat.le_mul_of_pos_left s hr
      have hBs_r : (2 * B ^ 3 + 2 * B) * s ≤ (2 * B ^ 3 + 2 * B) * (r * s) :=
        Nat.mul_le_mul_left _ hs_r
      nlinarith
    omega
  exact ⟨hmain, hs_ge_n⟩

/-! ## Section 2: 100% End-to-End `B = 1` Unconditional Goldilocks Separation -/

/-- Evaluating a nonzero polynomial `g ∈ F[X]` at a uniformizer `λ ∈ F[[t]]` (`λ.order = 1`)
produces a power series of order equal to `minCoeffIndex g hg ≤ g.natDegree`. -/
lemma poly_aeval_order_le_natDegree {F : Type*} [Field F]
    {lam : PowerSeries F} (hlam : lam.order = 1) {g : Polynomial F} (hg : g ≠ 0) :
    (Polynomial.aeval lam g).order ≤ (g.natDegree : ℕ∞) := by
  let j₀ := minCoeffIndex g hg
  have hj₀_ne : g.coeff j₀ ≠ 0 := coeff_minCoeffIndex_ne_zero g hg
  have hj₀_le : j₀ ≤ g.natDegree := Polynomial.le_natDegree_of_ne_zero hj₀_ne
  have hsum : Polynomial.aeval lam g =
      PowerSeries.C (g.coeff j₀) * lam ^ j₀ +
        ∑ j ∈ Finset.Ico (j₀ + 1) (g.natDegree + 1), PowerSeries.C (g.coeff j) * lam ^ j := by
    rw [Polynomial.aeval_eq_sum_range]
    have hsplit : Finset.range (g.natDegree + 1) =
        Finset.range j₀ ∪ ({j₀} ∪ Finset.Ico (j₀ + 1) (g.natDegree + 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hd1 : Disjoint (Finset.range j₀) ({j₀} ∪ Finset.Ico (j₀ + 1) (g.natDegree + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hj1 hj2
      omega
    have hd2 : Disjoint ({j₀} : Finset ℕ) (Finset.Ico (j₀ + 1) (g.natDegree + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_singleton, Finset.mem_Ico] at hj1 hj2
      omega
    have hlow : ∑ j ∈ Finset.range j₀, g.coeff j • lam ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [coeff_lt_minCoeffIndex_eq_zero g hg hj, zero_smul]
    rw [hsplit, Finset.sum_union hd1, hlow, zero_add, Finset.sum_union hd2, Finset.sum_singleton]
    simp only [Algebra.smul_def, PowerSeries.algebraMap_eq]
  have hC0 : (PowerSeries.C (g.coeff j₀)).order = 0 := by
    refine le_antisymm ?_ bot_le
    have hle : (PowerSeries.C (g.coeff j₀)).order ≤ ((0 : ℕ) : ℕ∞) := by
      apply PowerSeries.order_le
      simpa using hj₀_ne
    simpa using hle
  have hmain_ord : (PowerSeries.C (g.coeff j₀) * lam ^ j₀).order = (j₀ : ℕ∞) := by
    rw [PowerSeries.order_mul, hC0, zero_add, PowerSeries.order_pow, hlam, nsmul_eq_mul, mul_one]
  have htail_ord : ((j₀ + 1 : ℕ) : ℕ∞) ≤
      (∑ j ∈ Finset.Ico (j₀ + 1) (g.natDegree + 1), PowerSeries.C (g.coeff j) * lam ^ j).order := by
    refine order_finset_sum_ge _ _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [PowerSeries.order_mul, PowerSeries.order_pow, hlam, nsmul_eq_mul, mul_one]
    exact le_trans (by exact_mod_cast hj.1) le_add_self
  have hlt : (PowerSeries.C (g.coeff j₀) * lam ^ j₀).order <
      (∑ j ∈ Finset.Ico (j₀ + 1) (g.natDegree + 1), PowerSeries.C (g.coeff j) * lam ^ j).order := by
    rw [hmain_ord]
    exact lt_of_lt_of_le (by exact_mod_cast (Nat.lt_succ_self j₀)) htail_ord
  rw [hsum, PowerSeries.order_add_of_order_ne _ _ (ne_of_lt hlt),
    min_eq_left (le_of_lt hlt), hmain_ord]
  exact_mod_cast hj₀_le

private lemma coprime_proportional_of_mul_eq {F : Type*} [Field F]
    {a b U V : Polynomial F} {s : ℕ}
    (hab_ne : a ≠ 0 ∨ b ≠ 0) (hcop : IsCoprime a b)
    (hU : U.natDegree < s) (hV : V.natDegree < s) (hUV : U ≠ 0 ∨ V ≠ 0)
    (hEq : a * V = b * U) :
    ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree < s ∧ U = q * a ∧ V = q * b := by
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := hab_ne.resolve_left (not_not.mpr ha0)
    have hU0 : U = 0 :=
      (mul_eq_zero.mp (by rw [ha0, zero_mul] at hEq; exact hEq.symm)).resolve_left hb0
    have hV0 : V ≠ 0 := hUV.resolve_left (not_not.mpr hU0)
    have hb_unit : IsUnit b := isCoprime_zero_left.mp (ha0 ▸ hcop)
    obtain ⟨u, hu⟩ := hb_unit
    let q := V * (u⁻¹ : (Polynomial F)ˣ).1
    have hVbq : V = q * b := by simp [q, ← hu, mul_assoc]
    have hq0 : q ≠ 0 := fun h => hV0 (by rw [hVbq, h, zero_mul])
    have hqdeg : q.natDegree < s := by
      have := Polynomial.natDegree_mul hq0 hb0
      rw [← hVbq] at this
      omega
    exact ⟨q, hq0, hqdeg, by simp [hU0, ha0], hVbq⟩
  · obtain ⟨q, hqU⟩ := hcop.dvd_of_dvd_mul_left ⟨V, hEq.symm⟩
    have hVeq : V = q * b := by
      have h1 : a * V = a * (q * b) := by
        calc
          a * V = b * U := hEq
          _ = b * (a * q) := by rw [hqU]
          _ = a * (q * b) := by ring
      exact mul_left_cancel₀ ha0 h1
    have hUeq : U = q * a := by rw [hqU, mul_comm]
    have hq0 : q ≠ 0 := by
      intro hq
      rcases hUV with hU0 | hV0
      · exact hU0 (by rw [hUeq, hq, zero_mul])
      · exact hV0 (by rw [hVeq, hq, zero_mul])
    have hqdeg : q.natDegree < s := by
      have := Polynomial.natDegree_mul hq0 ha0
      rw [← hUeq] at this
      omega
    exact ⟨q, hq0, hqdeg, hUeq, hVeq⟩

/-- **Theorem B (`B = 1`) Goldilocks Scale-Jump Step**:
If at scale `n ≥ 1` there is a bad linear-in-`t` difference polynomial `A₀(λ) + t * B₀(λ)`
with `deg A₀, deg B₀ < n` and order `> 6 * n`, then dividing by `gcd(A₀, B₀)` yields a larger
scale `s ≥ 2 * n` at which EVERY nonzero linear-in-`t` difference polynomial of degree `< s`
has order `≤ 6 * s`. -/
theorem theoremB_deg1_goldilocks_step {F : Type*} [Field F]
    (lam : PowerSeries F) (hlam : lam.order = 1)
    (hno_overlap : ∀ (A B : Polynomial F), (A ≠ 0 ∨ B ≠ 0) →
      Polynomial.aeval lam A + PowerSeries.X * Polynomial.aeval lam B ≠ 0)
    {n : ℕ} (hn : 1 ≤ n)
    {A₀ B₀ : Polynomial F} (hA₀ : A₀.natDegree < n) (hB₀ : B₀.natDegree < n)
    (hAB₀ : A₀ ≠ 0 ∨ B₀ ≠ 0)
    (hbad : ((6 * n : ℕ) : ℕ∞) <
      (Polynomial.aeval lam A₀ + PowerSeries.X * Polynomial.aeval lam B₀).order) :
    ∃ s : ℕ, 2 * n ≤ s ∧ ∀ (U V : Polynomial F),
      U.natDegree < s → V.natDegree < s → (U ≠ 0 ∨ V ≠ 0) →
      (Polynomial.aeval lam U + PowerSeries.X * Polynomial.aeval lam V).order ≤
        ((6 * s : ℕ) : ℕ∞) := by
  classical
  set g := EuclideanDomain.gcd A₀ B₀ with hg_def
  have hg_ne : g ≠ 0 := by
    intro hg0
    rcases hAB₀ with hA | hB
    · obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left A₀ B₀
      exact hA (by rw [hq, ← hg_def, hg0, zero_mul])
    · obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right A₀ B₀
      exact hB (by rw [hq, ← hg_def, hg0, zero_mul])
  obtain ⟨a, ha_eq⟩ := EuclideanDomain.gcd_dvd_left A₀ B₀
  obtain ⟨b, hb_eq⟩ := EuclideanDomain.gcd_dvd_right A₀ B₀
  rw [← hg_def] at ha_eq hb_eq
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    rcases hAB₀ with hA | hB
    · exact hA (by rw [ha_eq, h.1, mul_zero])
    · exact hB (by rw [hb_eq, h.2, mul_zero])
  have ha_deg : a.natDegree < n := by
    by_cases ha0 : a = 0
    · rw [ha0, Polynomial.natDegree_zero]; omega
    · have := Polynomial.natDegree_mul hg_ne ha0; rw [← ha_eq] at this; omega
  have hb_deg : b.natDegree < n := by
    by_cases hb0 : b = 0
    · rw [hb0, Polynomial.natDegree_zero]; omega
    · have := Polynomial.natDegree_mul hg_ne hb0; rw [← hb_eq] at this; omega
  have hg_deg : g.natDegree < n := by
    rcases hAB₀ with hA | hB
    · have ha0 : a ≠ 0 := fun h => hA (by rw [ha_eq, h, mul_zero])
      have := Polynomial.natDegree_mul hg_ne ha0; rw [← ha_eq] at this; omega
    · have hb0 : b ≠ 0 := fun h => hB (by rw [hb_eq, h, mul_zero])
      have := Polynomial.natDegree_mul hg_ne hb0; rw [← hb_eq] at this; omega
  have hcop : IsCoprime a b := by
    refine ⟨EuclideanDomain.gcdA A₀ B₀, EuclideanDomain.gcdB A₀ B₀, ?_⟩
    have hmul : g * (EuclideanDomain.gcdA A₀ B₀ * a + EuclideanDomain.gcdB A₀ B₀ * b) = g * 1 := by
      calc
        g * (EuclideanDomain.gcdA A₀ B₀ * a + EuclideanDomain.gcdB A₀ B₀ * b)
            = g * a * EuclideanDomain.gcdA A₀ B₀ + g * b * EuclideanDomain.gcdB A₀ B₀ := by ring
        _ = A₀ * EuclideanDomain.gcdA A₀ B₀ + B₀ * EuclideanDomain.gcdB A₀ B₀ := by
              rw [← ha_eq, ← hb_eq]
        _ = g := (EuclideanDomain.gcd_eq_gcd_ab A₀ B₀).symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  obtain ⟨R, hR_eq⟩ : ∃ R : ℕ,
      (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b).order = (R : ℕ∞) := by
    cases hord : (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b).order with
    | top => exact absurd (PowerSeries.order_eq_top.mp hord) (hno_overlap a b hab_ne)
    | coe R => exact ⟨R, rfl⟩
  have hfactor : Polynomial.aeval lam A₀ + PowerSeries.X * Polynomial.aeval lam B₀ =
      Polynomial.aeval lam g *
        (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b) := by
    rw [ha_eq, hb_eq, map_mul, map_mul]; ring
  have hR_gt : 5 * n < R := by
    have hg_ord := poly_aeval_order_le_natDegree hlam hg_ne
    have hord_sum : ((6 * n : ℕ) : ℕ∞) < (g.natDegree : ℕ∞) + (R : ℕ∞) := by
      rw [hfactor, PowerSeries.order_mul, hR_eq] at hbad
      exact lt_of_lt_of_le hbad (add_le_add hg_ord le_rfl)
    rw [← Nat.cast_add] at hord_sum
    have hnat : 6 * n < g.natDegree + R := by exact_mod_cast hord_sum
    omega
  let s := R / 2
  refine ⟨s, by omega, fun U V hU hV hUV => ?_⟩
  let det : Polynomial F := a * V - b * U
  by_cases hdet : det = 0
  · obtain ⟨q, hq0, hqdeg, hUeq, hVeq⟩ :=
      coprime_proportional_of_mul_eq hab_ne hcop hU hV hUV (sub_eq_zero.mp hdet)
    have hUV_fac : Polynomial.aeval lam U + PowerSeries.X * Polynomial.aeval lam V =
        Polynomial.aeval lam q *
          (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b) := by
      rw [hUeq, hVeq, map_mul, map_mul]; ring
    rw [hUV_fac, PowerSeries.order_mul, hR_eq]
    calc
      (Polynomial.aeval lam q).order + (R : ℕ∞) ≤ (q.natDegree : ℕ∞) + (R : ℕ∞) :=
        add_le_add (poly_aeval_order_le_natDegree hlam hq0) le_rfl
      _ = ((q.natDegree + R : ℕ) : ℕ∞) := by rw [Nat.cast_add]
      _ ≤ (6 * s : ℕ) := by exact_mod_cast (show q.natDegree + R ≤ 6 * s by omega)
  · have hdet_deg : det.natDegree ≤ n + s - 2 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_mul_le.trans (by omega))
          (Polynomial.natDegree_mul_le.trans (by omega)))
    have hXdet_ord : (PowerSeries.X * Polynomial.aeval lam det).order ≤ ((n + s - 1 : ℕ) : ℕ∞) := by
      rw [PowerSeries.order_mul, PowerSeries.order_X]
      calc
        (1 : ℕ∞) + (Polynomial.aeval lam det).order ≤ (1 : ℕ∞) + (det.natDegree : ℕ∞) :=
          add_le_add le_rfl (poly_aeval_order_le_natDegree hlam hdet)
        _ = ((1 + det.natDegree : ℕ) : ℕ∞) := by norm_cast
        _ ≤ ((n + s - 1 : ℕ) : ℕ∞) := by exact_mod_cast (show 1 + det.natDegree ≤ n + s - 1 by omega)
    have helim : Polynomial.aeval lam a *
        (Polynomial.aeval lam U + PowerSeries.X * Polynomial.aeval lam V) =
        PowerSeries.X * Polynomial.aeval lam det +
          Polynomial.aeval lam U *
            (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b) := by
      simp only [det, map_sub, map_mul]; ring
    have hsec_ord : (R : ℕ∞) ≤
        (Polynomial.aeval lam U *
          (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b)).order := by
      rw [PowerSeries.order_mul, hR_eq]; exact le_add_self
    have hlt : (PowerSeries.X * Polynomial.aeval lam det).order <
        (Polynomial.aeval lam U *
          (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b)).order :=
      lt_of_le_of_lt hXdet_ord (lt_of_lt_of_le (by exact_mod_cast (show n + s - 1 < R by omega)) hsec_ord)
    have hprod_ord : (Polynomial.aeval lam a *
        (Polynomial.aeval lam U + PowerSeries.X * Polynomial.aeval lam V)).order ≤
        ((n + s - 1 : ℕ) : ℕ∞) := by
      rw [helim, PowerSeries.order_add_of_order_ne _ _ (ne_of_lt hlt),
        min_eq_left (le_of_lt hlt)]
      exact hXdet_ord
    exact (le_add_self.trans (PowerSeries.le_order_mul _ _)).trans
      (hprod_ord.trans (by exact_mod_cast (show n + s - 1 ≤ 6 * s by omega)))

/-- **Theorem B (`B = 1`, `r = 1`) — Unconditional Exponential Separation Along Infinitely Many Scales**:
For ANY uniformizer `λ ∈ F[[t]]` (`λ.order = 1`) with no exact linear-in-`t` overlaps
`A(λ) + t * B(λ) = 0`, there exist infinitely many scales `s` at which every nonzero
`A(λ) + t * B(λ)` with `deg A, deg B < s` has power-series order `≤ 6 * s`. -/
theorem theoremB_deg1_unconditional_exp_sep {F : Type*} [Field F]
    (lam : PowerSeries F) (hlam : lam.order = 1)
    (hno_overlap : ∀ (A B : Polynomial F), (A ≠ 0 ∨ B ≠ 0) →
      Polynomial.aeval lam A + PowerSeries.X * Polynomial.aeval lam B ≠ 0) :
    ∀ N : ℕ, ∃ s ≥ N, ∀ (A B : Polynomial F),
      A.natDegree < s → B.natDegree < s → (A ≠ 0 ∨ B ≠ 0) →
      (Polynomial.aeval lam A + PowerSeries.X * Polynomial.aeval lam B).order ≤
        ((6 * s : ℕ) : ℕ∞) := by
  intro N
  let n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnN : N ≤ n := le_max_left N 1
  by_cases hgood : ∀ (A B : Polynomial F),
      A.natDegree < n → B.natDegree < n → (A ≠ 0 ∨ B ≠ 0) →
      (Polynomial.aeval lam A + PowerSeries.X * Polynomial.aeval lam B).order ≤
        ((6 * n : ℕ) : ℕ∞)
  · exact ⟨n, hnN, hgood⟩
  · push Not at hgood
    obtain ⟨A₀, B₀, hA₀, hB₀, hAB₀, hbad⟩ := hgood
    obtain ⟨s, hs_ge, hs_good⟩ :=
      theoremB_deg1_goldilocks_step lam hlam hno_overlap hn1 hA₀ hB₀ hAB₀ hbad
    exact ⟨s, by omega, hs_good⟩

/-- A degree-`≤ 1` polynomial digit `b_i(t) = b0 i + t * b1 i` embedded in `F[[t]]`. -/
noncomputable def deg1Digit {F : Type*} [CommRing F] {k : ℕ}
    (b0 b1 : Fin k → F) (i : Fin k) : PowerSeries F :=
  PowerSeries.C (b0 i) + PowerSeries.X * PowerSeries.C (b1 i)

/-- Constant-in-`t` difference polynomial `A_{u,v}(X) = ∑ j, (b0 (u j) - b0 (v j)) * X^j`. -/
noncomputable def deg1DiffA {F : Type*} [CommRing F] {k : ℕ}
    (b0 : Fin k → F) {s : ℕ} (u v : Fin s → Fin k) : Polynomial F :=
  ∑ j : Fin s, Polynomial.C (b0 (u j) - b0 (v j)) * Polynomial.X ^ j.1

/-- Linear-in-`t` difference polynomial `B_{u,v}(X) = ∑ j, (b1 (u j) - b1 (v j)) * X^j`. -/
noncomputable def deg1DiffB {F : Type*} [CommRing F] {k : ℕ}
    (b1 : Fin k → F) {s : ℕ} (u v : Fin s → Fin k) : Polynomial F :=
  ∑ j : Fin s, Polynomial.C (b1 (u j) - b1 (v j)) * Polynomial.X ^ j.1

private lemma deg1Diff_natDegree_lt {F : Type*} [CommRing F] {k s : ℕ} (hs : 1 ≤ s)
    (c : Fin k → F) (u v : Fin s → Fin k) :
    (∑ j : Fin s, Polynomial.C (c (u j) - c (v j)) * Polynomial.X ^ j.1).natDegree < s := by
  refine lt_of_le_of_lt ((Polynomial.natDegree_sum_le Finset.univ _).trans ?_)
    (by omega : s - 1 < s)
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ => ?_⟩
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact (Polynomial.natDegree_X_pow_le j.1).trans (by omega)

/-- Decomposition of the difference of two degree-`≤ 1` digit words into
`A_{u,v}(λ) + t * B_{u,v}(λ)`. -/
lemma wordPoint_deg1Digit_sub {F : Type*} [CommRing F] {k s : ℕ}
    (lam : PowerSeries F) (b0 b1 : Fin k → F) (u v : Fin s → Fin k) :
    wordPoint lam (deg1Digit b0 b1) u - wordPoint lam (deg1Digit b0 b1) v =
      Polynomial.aeval lam (deg1DiffA b0 u v) +
        PowerSeries.X * Polynomial.aeval lam (deg1DiffB b1 u v) := by
  simp only [wordPoint, deg1Digit, deg1DiffA, deg1DiffB, map_sum, map_mul, map_pow,
    Polynomial.aeval_C, Polynomial.aeval_X, PowerSeries.algebraMap_eq,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_sub]
  ring

/-- Single-pair Goldilocks scale-jump step requiring ONLY non-vanishing of the single bad
linear-in-`t` difference polynomial `A₀(λ) + t * B₀(λ) ≠ 0` (no global non-vanishing on `F[X]^2`). -/
private lemma theoremB_deg1_goldilocks_step_single {F : Type*} [Field F]
    (lam : PowerSeries F) (hlam : lam.order = 1)
    {n : ℕ} (hn : 1 ≤ n)
    {A₀ B₀ : Polynomial F} (hA₀ : A₀.natDegree < n) (hB₀ : B₀.natDegree < n)
    (hAB₀_ne : Polynomial.aeval lam A₀ + PowerSeries.X * Polynomial.aeval lam B₀ ≠ 0)
    (hbad : ((6 * n : ℕ) : ℕ∞) <
      (Polynomial.aeval lam A₀ + PowerSeries.X * Polynomial.aeval lam B₀).order) :
    ∃ s : ℕ, 2 * n ≤ s ∧ ∀ (U V : Polynomial F),
      U.natDegree < s → V.natDegree < s → (U ≠ 0 ∨ V ≠ 0) →
      (Polynomial.aeval lam U + PowerSeries.X * Polynomial.aeval lam V).order ≤
        ((6 * s : ℕ) : ℕ∞) := by
  classical
  have hAB₀ : A₀ ≠ 0 ∨ B₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hAB₀_ne (by simp [h.1, h.2])
  set g := EuclideanDomain.gcd A₀ B₀ with hg_def
  have hg_ne : g ≠ 0 := by
    intro hg0
    rcases hAB₀ with hA | hB
    · obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left A₀ B₀
      exact hA (by rw [hq, ← hg_def, hg0, zero_mul])
    · obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right A₀ B₀
      exact hB (by rw [hq, ← hg_def, hg0, zero_mul])
  obtain ⟨a, ha_eq⟩ := EuclideanDomain.gcd_dvd_left A₀ B₀
  obtain ⟨b, hb_eq⟩ := EuclideanDomain.gcd_dvd_right A₀ B₀
  rw [← hg_def] at ha_eq hb_eq
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    rcases hAB₀ with hA | hB
    · exact hA (by rw [ha_eq, h.1, mul_zero])
    · exact hB (by rw [hb_eq, h.2, mul_zero])
  have ha_deg : a.natDegree < n := by
    by_cases ha0 : a = 0
    · rw [ha0, Polynomial.natDegree_zero]; omega
    · have := Polynomial.natDegree_mul hg_ne ha0; rw [← ha_eq] at this; omega
  have hb_deg : b.natDegree < n := by
    by_cases hb0 : b = 0
    · rw [hb0, Polynomial.natDegree_zero]; omega
    · have := Polynomial.natDegree_mul hg_ne hb0; rw [← hb_eq] at this; omega
  have hg_deg : g.natDegree < n := by
    rcases hAB₀ with hA | hB
    · have ha0 : a ≠ 0 := fun h => hA (by rw [ha_eq, h, mul_zero])
      have := Polynomial.natDegree_mul hg_ne ha0; rw [← ha_eq] at this; omega
    · have hb0 : b ≠ 0 := fun h => hB (by rw [hb_eq, h, mul_zero])
      have := Polynomial.natDegree_mul hg_ne hb0; rw [← hb_eq] at this; omega
  have hcop : IsCoprime a b := by
    refine ⟨EuclideanDomain.gcdA A₀ B₀, EuclideanDomain.gcdB A₀ B₀, ?_⟩
    have hmul : g * (EuclideanDomain.gcdA A₀ B₀ * a + EuclideanDomain.gcdB A₀ B₀ * b) = g * 1 := by
      calc
        g * (EuclideanDomain.gcdA A₀ B₀ * a + EuclideanDomain.gcdB A₀ B₀ * b)
            = g * a * EuclideanDomain.gcdA A₀ B₀ + g * b * EuclideanDomain.gcdB A₀ B₀ := by ring
        _ = A₀ * EuclideanDomain.gcdA A₀ B₀ + B₀ * EuclideanDomain.gcdB A₀ B₀ := by
              rw [← ha_eq, ← hb_eq]
        _ = g := (EuclideanDomain.gcd_eq_gcd_ab A₀ B₀).symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  have hfactor : Polynomial.aeval lam A₀ + PowerSeries.X * Polynomial.aeval lam B₀ =
      Polynomial.aeval lam g *
        (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b) := by
    rw [ha_eq, hb_eq, map_mul, map_mul]; ring
  have hab_eval_ne : Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b ≠ 0 := by
    intro h0
    exact hAB₀_ne (by rw [hfactor, h0, mul_zero])
  obtain ⟨R, hR_eq⟩ : ∃ R : ℕ,
      (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b).order = (R : ℕ∞) := by
    cases hord : (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b).order with
    | top => exact absurd (PowerSeries.order_eq_top.mp hord) hab_eval_ne
    | coe R => exact ⟨R, rfl⟩
  have hR_gt : 5 * n < R := by
    have hg_ord := poly_aeval_order_le_natDegree hlam hg_ne
    have hord_sum : ((6 * n : ℕ) : ℕ∞) < (g.natDegree : ℕ∞) + (R : ℕ∞) := by
      rw [hfactor, PowerSeries.order_mul, hR_eq] at hbad
      exact lt_of_lt_of_le hbad (add_le_add hg_ord le_rfl)
    rw [← Nat.cast_add] at hord_sum
    have hnat : 6 * n < g.natDegree + R := by exact_mod_cast hord_sum
    omega
  let s := R / 2
  refine ⟨s, by omega, fun U V hU hV hUV => ?_⟩
  let det : Polynomial F := a * V - b * U
  by_cases hdet : det = 0
  · obtain ⟨q, hq0, hqdeg, hUeq, hVeq⟩ :=
      coprime_proportional_of_mul_eq hab_ne hcop hU hV hUV (sub_eq_zero.mp hdet)
    have hUV_fac : Polynomial.aeval lam U + PowerSeries.X * Polynomial.aeval lam V =
        Polynomial.aeval lam q *
          (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b) := by
      rw [hUeq, hVeq, map_mul, map_mul]; ring
    rw [hUV_fac, PowerSeries.order_mul, hR_eq]
    calc
      (Polynomial.aeval lam q).order + (R : ℕ∞) ≤ (q.natDegree : ℕ∞) + (R : ℕ∞) :=
        add_le_add (poly_aeval_order_le_natDegree hlam hq0) le_rfl
      _ = ((q.natDegree + R : ℕ) : ℕ∞) := by rw [Nat.cast_add]
      _ ≤ (6 * s : ℕ) := by exact_mod_cast (show q.natDegree + R ≤ 6 * s by omega)
  · have hdet_deg : det.natDegree ≤ n + s - 2 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_mul_le.trans (by omega))
          (Polynomial.natDegree_mul_le.trans (by omega)))
    have hXdet_ord : (PowerSeries.X * Polynomial.aeval lam det).order ≤ ((n + s - 1 : ℕ) : ℕ∞) := by
      rw [PowerSeries.order_mul, PowerSeries.order_X]
      calc
        (1 : ℕ∞) + (Polynomial.aeval lam det).order ≤ (1 : ℕ∞) + (det.natDegree : ℕ∞) :=
          add_le_add le_rfl (poly_aeval_order_le_natDegree hlam hdet)
        _ = ((1 + det.natDegree : ℕ) : ℕ∞) := by norm_cast
        _ ≤ ((n + s - 1 : ℕ) : ℕ∞) := by exact_mod_cast (show 1 + det.natDegree ≤ n + s - 1 by omega)
    have helim : Polynomial.aeval lam a *
        (Polynomial.aeval lam U + PowerSeries.X * Polynomial.aeval lam V) =
        PowerSeries.X * Polynomial.aeval lam det +
          Polynomial.aeval lam U *
            (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b) := by
      simp only [det, map_sub, map_mul]; ring
    have hsec_ord : (R : ℕ∞) ≤
        (Polynomial.aeval lam U *
          (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b)).order := by
      rw [PowerSeries.order_mul, hR_eq]; exact le_add_self
    have hlt : (PowerSeries.X * Polynomial.aeval lam det).order <
        (Polynomial.aeval lam U *
          (Polynomial.aeval lam a + PowerSeries.X * Polynomial.aeval lam b)).order :=
      lt_of_le_of_lt hXdet_ord (lt_of_lt_of_le (by exact_mod_cast (show n + s - 1 < R by omega)) hsec_ord)
    have hprod_ord : (Polynomial.aeval lam a *
        (Polynomial.aeval lam U + PowerSeries.X * Polynomial.aeval lam V)).order ≤
        ((n + s - 1 : ℕ) : ℕ∞) := by
      rw [helim, PowerSeries.order_add_of_order_ne _ _ (ne_of_lt hlt),
        min_eq_left (le_of_lt hlt)]
      exact hXdet_ord
    exact (le_add_self.trans (PowerSeries.le_order_mul _ _)).trans
      (hprod_ord.trans (by exact_mod_cast (show n + s - 1 ≤ 6 * s by omega)))

/-- **Theorem B (`B = 1`, `r = 1`, General Finite Degree-`≤ 1` Digit Set)**:
For ANY uniformizer `λ ∈ F[[t]]` (`λ.order = 1`) and ANY finite degree-`≤ 1` digit set
`b_i(t) = b0 i + t * b1 i ∈ F[t]` (`i : Fin k`) satisfying ONLY the exact no-exact-overlaps
hypothesis on `wordPoint` (no global non-vanishing assumption on `F[X]^2`), there exist
infinitely many scales `s` at which every pair of distinct length-`s` words `u ≠ v` has
`(wordPoint lam (deg1Digit b0 b1) u - wordPoint lam (deg1Digit b0 b1) v).order ≤ 6 * s`. -/
theorem theoremB_deg1_digit_set_unconditional_exp_sep {F : Type*} [Field F]
    (lam : PowerSeries F) (hlam : lam.order = 1)
    {k : ℕ} (b0 b1 : Fin k → F)
    (hno_overlap : ∀ (n : ℕ) (u v : Fin n → Fin k), u ≠ v →
      wordPoint lam (deg1Digit b0 b1) u ≠ wordPoint lam (deg1Digit b0 b1) v) :
    ∀ N : ℕ, ∃ s ≥ N, ∀ (u v : Fin s → Fin k), u ≠ v →
      (wordPoint lam (deg1Digit b0 b1) u - wordPoint lam (deg1Digit b0 b1) v).order ≤
        ((6 * s : ℕ) : ℕ∞) := by
  intro N
  let n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnN : N ≤ n := le_max_left N 1
  by_cases hgood : ∀ (u v : Fin n → Fin k), u ≠ v →
      (wordPoint lam (deg1Digit b0 b1) u - wordPoint lam (deg1Digit b0 b1) v).order ≤
        ((6 * n : ℕ) : ℕ∞)
  · exact ⟨n, hnN, hgood⟩
  · push Not at hgood
    obtain ⟨u₀, v₀, hu₀v₀, hbad_w⟩ := hgood
    let A₀ := deg1DiffA b0 u₀ v₀
    let B₀ := deg1DiffB b1 u₀ v₀
    have hsub₀ := wordPoint_deg1Digit_sub lam b0 b1 u₀ v₀
    have hAB₀_ne : Polynomial.aeval lam A₀ + PowerSeries.X * Polynomial.aeval lam B₀ ≠ 0 := by
      rw [← hsub₀]
      exact sub_ne_zero.mpr (hno_overlap n u₀ v₀ hu₀v₀)
    have hbad : ((6 * n : ℕ) : ℕ∞) <
        (Polynomial.aeval lam A₀ + PowerSeries.X * Polynomial.aeval lam B₀).order := by
      rwa [← hsub₀]
    obtain ⟨s, hs_ge, hs_good⟩ := theoremB_deg1_goldilocks_step_single lam hlam hn1
      (deg1Diff_natDegree_lt hn1 b0 u₀ v₀) (deg1Diff_natDegree_lt hn1 b1 u₀ v₀) hAB₀_ne hbad
    have hs1 : 1 ≤ s := by omega
    refine ⟨s, by omega, fun u v huv => ?_⟩
    rw [wordPoint_deg1Digit_sub]
    have hUV_ne : deg1DiffA b0 u v ≠ 0 ∨ deg1DiffB b1 u v ≠ 0 := by
      by_contra h
      push Not at h
      have hdiff_ne : wordPoint lam (deg1Digit b0 b1) u - wordPoint lam (deg1Digit b0 b1) v ≠ 0 :=
        sub_ne_zero.mpr (hno_overlap s u v huv)
      rw [wordPoint_deg1Digit_sub, h.1, h.2] at hdiff_ne
      simp at hdiff_ne
    exact hs_good (deg1DiffA b0 u v) (deg1DiffB b1 u v)
      (deg1Diff_natDegree_lt hs1 b0 u v) (deg1Diff_natDegree_lt hs1 b1 u v) hUV_ne

/-! ## Section 3: Algebraic-Digits Determinant Norm Polynomial -/

/-- The polynomial matrix `M_P(X) = ∑_{j < n} M(c j) * X^j ∈ M_{D₀}(F[t][X])` associated to a
digit word `c : Fin n → Fin k` with algebraic-digit representation matrices `M`. -/
noncomputable def algDigitsMatrix {F : Type*} [CommRing F] {k D₀ n : ℕ}
    (M : Fin k → Matrix (Fin D₀) (Fin D₀) (Polynomial F)) (c : Fin n → Fin k) :
    Matrix (Fin D₀) (Fin D₀) (Polynomial (Polynomial F)) :=
  ∑ j : Fin n,
    (M (c j)).map Polynomial.C *
      (((Polynomial.X : Polynomial (Polynomial F)) ^ j.1) •
        (1 : Matrix (Fin D₀) (Fin D₀) (Polynomial (Polynomial F))))

lemma algDigitsMatrix_apply {F : Type*} [CommRing F] {k D₀ n : ℕ}
    (M : Fin k → Matrix (Fin D₀) (Fin D₀) (Polynomial F)) (c : Fin n → Fin k)
    (p q : Fin D₀) :
    algDigitsMatrix M c p q =
      ∑ j : Fin n, Polynomial.C (M (c j) p q) * Polynomial.X ^ j.1 := by
  simp only [algDigitsMatrix, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]

/-- **`X`-Degree Bound for the Algebraic-Digits Determinant Norm Polynomial**:
`(algDigitsMatrix M c).det.natDegree ≤ D₀ * (n - 1)`. -/
theorem alg_digits_det_X_deg_le {F : Type*} [CommRing F] {k D₀ n : ℕ}
    (M : Fin k → Matrix (Fin D₀) (Fin D₀) (Polynomial F)) (c : Fin n → Fin k) :
    (algDigitsMatrix M c).det.natDegree ≤ D₀ * (n - 1) := by
  refine matrix_det_natDegree_le (algDigitsMatrix M c) fun p q => ?_
  rw [algDigitsMatrix_apply]
  refine (Polynomial.natDegree_sum_le Finset.univ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ => ?_⟩
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact Polynomial.natDegree_X_pow_le j.1 |>.trans (by omega)

/-- **`t`-Degree Bound for the Algebraic-Digits Determinant Norm Polynomial**:
`tDeg (algDigitsMatrix M c).det ≤ D₀ * C₀`, a CONSTANT independent of the word length `n`! -/
theorem alg_digits_det_t_deg_le {F : Type*} [CommRing F] {k D₀ n C₀ : ℕ}
    (M : Fin k → Matrix (Fin D₀) (Fin D₀) (Polynomial F)) (c : Fin n → Fin k)
    (hdeg : ∀ r p q, (M r p q).natDegree ≤ C₀) :
    tDeg (algDigitsMatrix M c).det ≤ D₀ * C₀ := by
  have hentry : ∀ p q : Fin D₀, tDeg (algDigitsMatrix M c p q) ≤ C₀ := by
    intro p q
    rw [algDigitsMatrix_apply]
    refine tDeg_finset_sum_le Finset.univ _ fun j _ => ?_
    rw [tDeg_le_iff]
    intro m
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · rw [mul_one]; exact hdeg (c j) p q
    · simp
  rw [Matrix.det_apply]
  refine tDeg_finset_sum_le Finset.univ _ fun σ _ => ?_
  have hsign : tDeg (Equiv.Perm.sign σ • ∏ i : Fin D₀, algDigitsMatrix M c (σ i) i) ≤
      tDeg (∏ i : Fin D₀, algDigitsMatrix M c (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · have hneg : Equiv.Perm.sign σ • ∏ i : Fin D₀, algDigitsMatrix M c (σ i) i =
          -(∏ i : Fin D₀, algDigitsMatrix M c (σ i) i) := by
        rw [h, Units.smul_def]
        simp
      rw [hneg, tDeg_le_iff]
      intro m
      rw [Polynomial.coeff_neg, Polynomial.natDegree_neg]
      exact tDeg_coeff_le _ m
  refine hsign.trans ?_
  refine (tDeg_finset_prod_le Finset.univ _).trans ?_
  calc
    ∑ i : Fin D₀, tDeg (algDigitsMatrix M c (σ i) i) ≤ ∑ _i : Fin D₀, C₀ :=
      Finset.sum_le_sum fun i _ => hentry (σ i) i
    _ = D₀ * C₀ := by simp

/-- Helper: if `N ∈ M_{D₀}(F[[t]])` satisfies `N *ᵥ v = Δ • v` for `v ≠ 0`, then `Δ ∣ N.det`. -/
private lemma dvd_det_of_mulVec_eq_smul_powerSeries {F : Type*} [Field F] {D₀ : ℕ}
    (N : Matrix (Fin D₀) (Fin D₀) (PowerSeries F)) (v : Fin D₀ → PowerSeries F)
    (Δ : PowerSeries F) (hv : v ≠ 0) (hN : N *ᵥ v = Δ • v) :
    Δ ∣ N.det := by
  have hsub : (Δ • (1 : Matrix (Fin D₀) (Fin D₀) (PowerSeries F)) - N) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hN, sub_self]
  have hadj : (Δ • (1 : Matrix (Fin D₀) (Fin D₀) (PowerSeries F)) - N).det • v = 0 := by
    have h1 := congrArg (fun u => (Δ • (1 : Matrix (Fin D₀) (Fin D₀) (PowerSeries F)) - N).adjugate *ᵥ u) hsub
    rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have hdet0 : (Δ • (1 : Matrix (Fin D₀) (Fin D₀) (PowerSeries F)) - N).det = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hci : (Δ • (1 : Matrix (Fin D₀) (Fin D₀) (PowerSeries F)) - N).det * v i = 0 := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hadj i
    exact (mul_eq_zero.mp hci).resolve_right hi
  have hmap_charmatrix :
      (Polynomial.evalRingHom Δ).mapMatrix (Matrix.charmatrix N) =
        Δ • (1 : Matrix (Fin D₀) (Fin D₀) (PowerSeries F)) - N := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix, Matrix.scalar_apply]
    · simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
  have hchar : N.charpoly.eval Δ = 0 := by
    change (Polynomial.evalRingHom Δ) (Matrix.charmatrix N).det = 0
    rw [RingHom.map_det, hmap_charmatrix, hdet0]
  have hsplit := congrArg (Polynomial.eval Δ) (Polynomial.divX_mul_X_add N.charpoly)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, hchar] at hsplit
  have hconst : N.charpoly.coeff 0 = Δ * -(N.charpoly.divX.eval Δ) := by
    have h1 := eq_neg_of_add_eq_zero_right hsplit
    rw [h1, mul_neg, mul_comm]
  have hdet : N.det = (-1 : PowerSeries F) ^ D₀ * N.charpoly.coeff 0 := by
    simpa [Fintype.card_fin] using Matrix.det_eq_sign_charpoly_coeff N
  refine ⟨(-1 : PowerSeries F) ^ D₀ * -(N.charpoly.divX.eval Δ), ?_⟩
  rw [hdet, hconst]
  ring

/-- **Algebraic-Digits Order Bound via Determinant Norm Polynomial**:
If `M r` represents multiplication by `g * b r` on a nonzero vector `v : Fin D₀ → F[[t]]`,
then for `F_P = (algDigitsMatrix M c).det` and `P(λ) = ∑ j, λ^j * b(c j)`, we have
`(g * P(λ)).order ≤ (F_P(t, λ)).order`. -/
theorem alg_digits_order_le_det_order {F : Type*} [Field F] {k D₀ n : ℕ}
    (g : Polynomial F)
    (b : Fin k → PowerSeries F)
    (M : Fin k → Matrix (Fin D₀) (Fin D₀) (Polynomial F))
    (v : Fin D₀ → PowerSeries F) (hv : v ≠ 0)
    (hM : ∀ r, ((M r).map (algebraMap (Polynomial F) (PowerSeries F))) *ᵥ v =
      ((g : PowerSeries F) * b r) • v)
    (c : Fin n → Fin k) (lam : PowerSeries F) :
    let F_P := (algDigitsMatrix M c).det
    let P_lam := ∑ j : Fin n, lam ^ j.1 * b (c j)
    ((g : PowerSeries F) * P_lam).order ≤
      (F_P.eval₂ (algebraMap (Polynomial F) (PowerSeries F)) lam).order := by
  intro F_P P_lam
  let f := algebraMap (Polynomial F) (PowerSeries F)
  let ev : Polynomial (Polynomial F) →+* PowerSeries F := Polynomial.eval₂RingHom f lam
  let N : Matrix (Fin D₀) (Fin D₀) (PowerSeries F) := ev.mapMatrix (algDigitsMatrix M c)
  have hN_eq : N = ∑ j : Fin n, (lam ^ j.1) • ((M (c j)).map f) := by
    refine Matrix.ext fun p q => ?_
    change ev (algDigitsMatrix M c p q) =
      (∑ j : Fin n, (lam ^ j.1) • ((M (c j)).map f)) p q
    rw [algDigitsMatrix_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ev, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    exact mul_comm _ _
  have hsum_mulVec : ∀ (s : Finset (Fin n)) (A : Fin n → Matrix (Fin D₀) (Fin D₀) (PowerSeries F)),
      (∑ j ∈ s, A j) *ᵥ v = ∑ j ∈ s, (A j) *ᵥ v := by
    intro s A
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  have hN_act : N *ᵥ v = ((g : PowerSeries F) * P_lam) • v := by
    rw [hN_eq, hsum_mulVec]
    have hterm : ∀ j : Fin n,
        ((lam ^ j.1) • ((M (c j)).map f)) *ᵥ v =
          ((g : PowerSeries F) * (lam ^ j.1 * b (c j))) • v := by
      intro j
      rw [Matrix.smul_mulVec, hM (c j), smul_smul]
      congr 1
      ring
    simp_rw [hterm]
    rw [← Finset.sum_smul, ← Finset.mul_sum]
  obtain ⟨Q, hQ⟩ := dvd_det_of_mulVec_eq_smul_powerSeries N v ((g : PowerSeries F) * P_lam) hv hN_act
  have hdet_eval : N.det = F_P.eval₂ f lam := by
    change (ev.mapMatrix (algDigitsMatrix M c)).det = ev F_P
    rw [← RingHom.map_det]
  rw [← hdet_eval, hQ]
  exact le_self_add.trans (PowerSeries.le_order_mul _ _)

/-! ## Section 4: Proposition C — Transcendence-Degree 2 Sharpness Counterexample -/

/-- Interleaved super-exponential exponent sequence `N_k` with `N_0 = 2`, `N_{k+1} = 2^{2^{N_k}}`. -/
def expN : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 ^ (2 ^ expN k)

/-- Companion interleaved sequence `M_k = 2^{N_k}` (so `M_0 = 4`, `N_1 = 16`, `M_1 = 65536`, ...). -/
def expM (k : ℕ) : ℕ := 2 ^ expN k

lemma expN_ge_two : ∀ k, 2 ≤ expN k
  | 0 => le_rfl
  | k + 1 => by
    have h1 : 1 ≤ 2 ^ expN k := Nat.one_le_two_pow
    have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ expN k) := Nat.pow_le_pow_right (by omega) h1
    simpa [expN] using h2

lemma expN_lt_expM (k : ℕ) : expN k < expM k :=
  Nat.lt_two_pow_self

lemma expM_lt_expN_succ (k : ℕ) : expM k < expN (k + 1) :=
  Nat.lt_two_pow_self

lemma expN_strictMono : StrictMono expN :=
  strictMono_nat_of_lt_succ fun k => (expN_lt_expM k).trans (expM_lt_expN_succ k)

lemma expM_strictMono : StrictMono expM :=
  strictMono_nat_of_lt_succ fun k => (expM_lt_expN_succ k).trans (expN_lt_expM (k + 1))

lemma expN_ge_add_two : ∀ k, k + 2 ≤ expN k
  | 0 => le_rfl
  | k + 1 => by
    have ih := expN_ge_add_two k
    have hlt := (expN_lt_expM k).trans (expM_lt_expN_succ k)
    omega

lemma sq_lt_two_pow {x : ℕ} (hx : 5 ≤ x) : x ^ 2 < 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : (m + 1) ^ 2 < 2 * m ^ 2 := by nlinarith
    have h2 : 2 * m ^ 2 < 2 ^ (m + 1) := by
      rw [pow_succ' 2 m]
      exact Nat.mul_lt_mul_of_pos_left ih (Nat.two_pos)
    exact lt_trans h1 h2

/-- First lacunary power series `β₁ = ∑_{k ≥ 0} t^{N_k} ∈ 𝔽₂[[t]]`. -/
noncomputable def beta1 : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun r => open Classical in if ∃ k, expN k = r then 1 else 0

/-- Second lacunary power series `β₂ = ∑_{k ≥ 0} t^{M_k} ∈ 𝔽₂[[t]]`. -/
noncomputable def beta2 : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun r => open Classical in if ∃ k, expM k = r then 1 else 0

/-- Partial sum `R_k = ∑_{i ≤ k} t^{N_i} ∈ 𝔽₂[t]`. -/
noncomputable def partialR (k : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (k + 1), Polynomial.X ^ expN i

/-- Partial sum `S_k = ∑_{i ≤ k} t^{M_i} ∈ 𝔽₂[t]`. -/
noncomputable def partialS (k : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (k + 1), Polynomial.X ^ expM i

lemma coeff_partialR (k r : ℕ) :
    (partialR k).coeff r = open Classical in if ∃ i ≤ k, expN i = r then 1 else 0 := by
  classical
  rw [partialR, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  split_ifs with h
  · obtain ⟨i, hi, hir⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [hir]
    · intro j _ hji
      have hne : r ≠ expN j := fun heq => hji (expN_strictMono.injective (hir.trans heq).symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hne : r ≠ expN j := fun heq => h ⟨j, Nat.lt_succ_iff.mp hj, heq.symm⟩
    simp [hne]

lemma coeff_partialS (k r : ℕ) :
    (partialS k).coeff r = open Classical in if ∃ i ≤ k, expM i = r then 1 else 0 := by
  classical
  rw [partialS, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  split_ifs with h
  · obtain ⟨i, hi, hir⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [hir]
    · intro j _ hji
      have hne : r ≠ expM j := fun heq => hji (expM_strictMono.injective (hir.trans heq).symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hne : r ≠ expM j := fun heq => h ⟨j, Nat.lt_succ_iff.mp hj, heq.symm⟩
    simp [hne]

lemma natDegree_partialR (k : ℕ) : (partialR k).natDegree = expN k := by
  apply le_antisymm
  · rw [partialR]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi => ?_⟩
    rw [Finset.mem_range] at hi
    exact (Polynomial.natDegree_X_pow_le _).trans (expN_strictMono.monotone (by omega))
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_partialR]
    have hex : ∃ i ≤ k, expN i = expN k := ⟨k, le_rfl, rfl⟩
    simp [hex]

lemma natDegree_partialS (k : ℕ) : (partialS k).natDegree = expM k := by
  apply le_antisymm
  · rw [partialS]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi => ?_⟩
    rw [Finset.mem_range] at hi
    exact (Polynomial.natDegree_X_pow_le _).trans (expM_strictMono.monotone (by omega))
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_partialS]
    have hex : ∃ i ≤ k, expM i = expM k := ⟨k, le_rfl, rfl⟩
    simp [hex]

lemma partialS_ne_zero (k : ℕ) : partialS k ≠ 0 := by
  intro h0
  have hd := natDegree_partialS k
  rw [h0, Polynomial.natDegree_zero] at hd
  have h2 := expN_ge_two k
  have hlt := expN_lt_expM k
  omega

lemma order_beta2 : beta2.order = (4 : ℕ∞) := by
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) by rfl, PowerSeries.order_eq_nat]
  refine ⟨?_, ?_⟩
  · simp only [beta2, PowerSeries.coeff_mk]
    have h0 : ∃ k, expM k = 4 := ⟨0, rfl⟩
    simp [h0]
  · intro i hi
    simp only [beta2, PowerSeries.coeff_mk]
    have hno : ¬ ∃ k, expM k = i := by
      rintro ⟨k, rfl⟩
      have h0 : 4 ≤ expM k := expM_strictMono.monotone (Nat.zero_le k)
      omega
    simp [hno]

lemma order_beta1_sub_partialR (k : ℕ) :
    (beta1 - (partialR k : PowerSeries (ZMod 2))).order = (expN (k + 1) : ℕ∞) := by
  rw [PowerSeries.order_eq_nat]
  refine ⟨?_, ?_⟩
  · rw [map_sub, beta1, PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_partialR]
    have h1 : ∃ i, expN i = expN (k + 1) := ⟨k + 1, rfl⟩
    have h2 : ¬ ∃ i ≤ k, expN i = expN (k + 1) := by
      rintro ⟨i, hi, heq⟩
      have := expN_strictMono.injective heq
      omega
    simp [h1, h2]
  · intro r hr
    rw [map_sub, beta1, PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_partialR]
    have hiff : (∃ i, expN i = r) ↔ (∃ i ≤ k, expN i = r) := by
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_, rfl⟩
        by_contra hge
        have hle : expN (k + 1) ≤ expN i := expN_strictMono.monotone (by omega)
        omega
      · rintro ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩
    by_cases h : ∃ i ≤ k, expN i = r
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]

lemma order_beta2_sub_partialS (k : ℕ) :
    (beta2 - (partialS k : PowerSeries (ZMod 2))).order = (expM (k + 1) : ℕ∞) := by
  rw [PowerSeries.order_eq_nat]
  refine ⟨?_, ?_⟩
  · rw [map_sub, beta2, PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_partialS]
    have h1 : ∃ i, expM i = expM (k + 1) := ⟨k + 1, rfl⟩
    have h2 : ¬ ∃ i ≤ k, expM i = expM (k + 1) := by
      rintro ⟨i, hi, heq⟩
      have := expM_strictMono.injective heq
      omega
    simp [h1, h2]
  · intro r hr
    rw [map_sub, beta2, PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_partialS]
    have hiff : (∃ i, expM i = r) ↔ (∃ i ≤ k, expM i = r) := by
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_, rfl⟩
        by_contra hge
        have hle : expM (k + 1) ≤ expM i := expM_strictMono.monotone (by omega)
        omega
      · rintro ⟨i, _, rfl⟩
        exact ⟨i, rfl⟩
    by_cases h : ∃ i ≤ k, expM i = r
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]

/-- The 4-digit alphabet `D = {0, 1, β₁, β₂}` for Proposition C. -/
noncomputable def propCDigit : Fin 4 → PowerSeries (ZMod 2)
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => beta1
  | ⟨3, _⟩ => beta2

private lemma propC_indicator_word_diff {s : ℕ} (hs : 1 ≤ s) (d : Fin 4)
    (P : ℕ → Prop) [DecidablePred P] (poly : Polynomial (ZMod 2))
    (hcoeff : ∀ r, poly.coeff r = if P r then 1 else 0)
    (hbound : ∀ r, P r → r < s)
    (hP0 : ¬ P 0) (hd0 : d ≠ 0) :
    ∃ w w' : Fin s → Fin 4, w ≠ w' ∧
      (∑ j : Fin s, (PowerSeries.X : PowerSeries (ZMod 2)) ^ j.1 *
        (propCDigit (w j) - propCDigit (w' j))) =
        propCDigit d - (poly : PowerSeries (ZMod 2)) := by
  let w : Fin s → Fin 4 := fun j => if j.1 = 0 then d else 0
  let w' : Fin s → Fin 4 := fun j => if P j.1 then 1 else 0
  refine ⟨w, w', ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, hs⟩
    simp [w, w', hP0] at h0
    exact hd0 h0
  · have hsum_w : (∑ j : Fin s, (PowerSeries.X : PowerSeries (ZMod 2)) ^ j.1 *
        propCDigit (w j)) = propCDigit d := by
      rw [Finset.sum_eq_single ⟨0, hs⟩]
      · simp [w]
      · intro j _ hj0
        have hne : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
        simp [w, hne, propCDigit]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hsum_w' : (∑ j : Fin s, (PowerSeries.X : PowerSeries (ZMod 2)) ^ j.1 *
        propCDigit (w' j)) = (poly : PowerSeries (ZMod 2)) := by
      ext r
      rw [map_sum, Polynomial.coeff_coe, hcoeff r]
      by_cases hrs : r < s
      · rw [Finset.sum_eq_single ⟨r, hrs⟩]
        · by_cases hcond : P r <;> simp [w', hcond, propCDigit]
        · intro j _ hjr
          have hne : j.1 ≠ r := fun h => hjr (Fin.ext h)
          by_cases hcond : P j.1
          · simp only [w', hcond, ↓reduceIte, propCDigit, mul_one, PowerSeries.coeff_X_pow]
            simp [hne.symm]
          · simp [w', hcond, propCDigit]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have hno : ¬ P r := fun hPr => hrs (hbound r hPr)
        simp only [hno, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : j.1 ≠ r := by omega
        by_cases hcond : P j.1
        · simp only [w', hcond, ↓reduceIte, propCDigit, mul_one, PowerSeries.coeff_X_pow]
          simp [hne.symm]
        · simp [w', hcond, propCDigit]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsum_w, hsum_w']

/-- **Proposition C (Failure of Exponential Separation at EVERY Scale `s ≥ 2`)**:
For every scale `s ≥ 2`, there exist distinct length-`s` words `w ≠ w'` over `{0, 1, β₁, β₂}`
whose difference polynomial evaluated at `λ = t` has power-series order at least `2 ^ s`. -/
theorem propC_fails_exp_sep_all_scales {s : ℕ} (hs : 2 ≤ s) :
    ∃ w w' : Fin s → Fin 4, w ≠ w' ∧
      ((2 ^ s : ℕ) : ℕ∞) ≤
        (∑ j : Fin s, (PowerSeries.X : PowerSeries (ZMod 2)) ^ j.1 *
          (propCDigit (w j) - propCDigit (w' j))).order := by
  by_cases hs2 : s = 2
  · subst hs2
    let w : Fin 2 → Fin 4 := fun j => if j.1 = 1 then 3 else 0
    let w' : Fin 2 → Fin 4 := fun _ => 0
    refine ⟨w, w', ?_, ?_⟩
    · intro h
      have := congrFun h ⟨1, by omega⟩
      simp [w, w'] at this
    · have hsum : (∑ j : Fin 2, (PowerSeries.X : PowerSeries (ZMod 2)) ^ j.1 *
          (propCDigit (w j) - propCDigit (w' j))) = PowerSeries.X * beta2 := by
        rw [Fin.sum_univ_two]; simp [w, w', propCDigit]
      rw [hsum, PowerSeries.order_mul, PowerSeries.order_X, order_beta2]
      norm_cast
  · have hs3 : 3 ≤ s := by omega
    have hex : ∃ m, s ≤ expN m := ⟨s, by have := expN_ge_add_two s; omega⟩
    classical
    let m := Nat.find hex
    have hm_le : s ≤ expN m := Nat.find_spec hex
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, expN] at hm_le; omega
    let k := m - 1
    have hk_lt : expN k < s := by
      have := Nat.find_min hex (show k < m by omega); omega
    have hs_le_Nsucc : s ≤ expN (k + 1) := (show m = k + 1 by omega) ▸ hm_le
    by_cases hs_le_M : s ≤ expM k
    · obtain ⟨w, w', hne, hdiff⟩ := propC_indicator_word_diff (by omega : 1 ≤ s) 2
        (fun r => ∃ i ≤ k, expN i = r) (partialR k) (coeff_partialR k)
        (fun r ⟨i, hi, hir⟩ => by have := expN_strictMono.monotone hi; omega)
        (fun ⟨i, _, hi⟩ => by have := expN_ge_two i; omega) (by decide)
      refine ⟨w, w', hne, ?_⟩
      rw [hdiff, show propCDigit 2 = beta1 from rfl, order_beta1_sub_partialR k]
      exact_mod_cast (Nat.pow_le_pow_right (by omega) hs_le_M : 2 ^ s ≤ expN (k + 1))
    · have hM_lt_s : expM k < s := by omega
      obtain ⟨w, w', hne, hdiff⟩ := propC_indicator_word_diff (by omega : 1 ≤ s) 3
        (fun r => ∃ i ≤ k, expM i = r) (partialS k) (coeff_partialS k)
        (fun r ⟨i, hi, hir⟩ => by have := expM_strictMono.monotone hi; omega)
        (fun ⟨i, _, hi⟩ => by have := expN_ge_two i; have := expN_lt_expM i; omega) (by decide)
      refine ⟨w, w', hne, ?_⟩
      rw [hdiff, show propCDigit 3 = beta2 from rfl, order_beta2_sub_partialS k]
      exact_mod_cast (Nat.pow_le_pow_right (by omega) hs_le_Nsucc : 2 ^ s ≤ expM (k + 1))

/-- Evaluate `P(t, X) ∈ 𝔽₂[t][X]` at `X ↦ x ∈ 𝔽₂[[t]]`. -/
noncomputable def eval1 (x : PowerSeries (ZMod 2)) :
    Polynomial (Polynomial (ZMod 2)) →+* PowerSeries (ZMod 2) :=
  Polynomial.eval₂RingHom (algebraMap (Polynomial (ZMod 2)) (PowerSeries (ZMod 2))) x

/-- Evaluate `F(t, X, Y) ∈ 𝔽₂[t][X][Y]` at `(X, Y) ↦ (x, y) ∈ 𝔽₂[[t]]²`. -/
noncomputable def eval2 (x y : PowerSeries (ZMod 2)) :
    Polynomial (Polynomial (Polynomial (ZMod 2))) →+* PowerSeries (ZMod 2) :=
  Polynomial.eval₂RingHom (eval1 x) y

private lemma eval2_eq_eval1_eval_C (x : PowerSeries (ZMod 2)) (s : Polynomial (ZMod 2))
    (F : Polynomial (Polynomial (Polynomial (ZMod 2)))) :
    eval2 x (s : PowerSeries (ZMod 2)) F = eval1 x (F.eval (Polynomial.C s)) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.eval_monomial, map_mul, map_pow]
    simp only [eval2, eval1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.eval₂_C, algebraMap_poly_to_powerSeries]

private lemma eval_natDegree_le {G : Polynomial (Polynomial (ZMod 2))} {r : Polynomial (ZMod 2)}
    {T dX : ℕ} (hT : tDeg G ≤ T) (hdX : G.natDegree ≤ dX) :
    (G.eval r).natDegree ≤ T + dX * r.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  rw [Finset.mem_range] at hi
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (G.coeff i).natDegree ≤ T := (tDeg_coeff_le G i).trans hT
  have h2 : (r ^ i).natDegree ≤ i * r.natDegree := Polynomial.natDegree_pow_le
  have h3 : i * r.natDegree ≤ dX * r.natDegree := Nat.mul_le_mul_right _ (by omega)
  omega

private lemma eval2_beta_sub_partial_order_ge
    (F : Polynomial (Polynomial (Polynomial (ZMod 2)))) (k : ℕ) :
    (expN (k + 1) : ℕ∞) ≤
      (eval2 beta1 beta2 F -
        eval2 (partialR k : PowerSeries (ZMod 2)) (partialS k : PowerSeries (ZMod 2)) F).order := by
  have hdvd1 : (beta2 - (partialS k : PowerSeries (ZMod 2))) ∣
      (eval2 beta1 beta2 F - eval2 beta1 (partialS k : PowerSeries (ZMod 2)) F) := by
    change (beta2 - (partialS k : PowerSeries (ZMod 2))) ∣
      (F.eval₂ (eval1 beta1) beta2 - F.eval₂ (eval1 beta1) (partialS k : PowerSeries (ZMod 2)))
    rw [← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub beta2 (partialS k : PowerSeries (ZMod 2)) (F.map (eval1 beta1))
  have hdvd2 : (beta1 - (partialR k : PowerSeries (ZMod 2))) ∣
      (eval2 beta1 (partialS k : PowerSeries (ZMod 2)) F -
        eval2 (partialR k : PowerSeries (ZMod 2)) (partialS k : PowerSeries (ZMod 2)) F) := by
    rw [eval2_eq_eval1_eval_C, eval2_eq_eval1_eval_C]
    set H := F.eval (Polynomial.C (partialS k))
    change (beta1 - (partialR k : PowerSeries (ZMod 2))) ∣
      (H.eval₂ (algebraMap (Polynomial (ZMod 2)) (PowerSeries (ZMod 2))) beta1 -
        H.eval₂ (algebraMap (Polynomial (ZMod 2)) (PowerSeries (ZMod 2)))
          (partialR k : PowerSeries (ZMod 2)))
    rw [← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub beta1 (partialR k : PowerSeries (ZMod 2))
      (H.map (algebraMap (Polynomial (ZMod 2)) (PowerSeries (ZMod 2))))
  have hord1 : (expN (k + 1) : ℕ∞) ≤
      (eval2 beta1 beta2 F - eval2 beta1 (partialS k : PowerSeries (ZMod 2)) F).order := by
    obtain ⟨w, hw⟩ := hdvd1
    rw [hw]
    refine le_trans ?_ (le_self_add.trans (PowerSeries.le_order_mul _ _))
    rw [order_beta2_sub_partialS k]
    exact_mod_cast (le_of_lt (expN_lt_expM (k + 1)))
  have hord2 : (expN (k + 1) : ℕ∞) ≤
      (eval2 beta1 (partialS k : PowerSeries (ZMod 2)) F -
        eval2 (partialR k : PowerSeries (ZMod 2)) (partialS k : PowerSeries (ZMod 2)) F).order := by
    obtain ⟨w, hw⟩ := hdvd2
    rw [hw]
    refine le_trans ?_ (le_self_add.trans (PowerSeries.le_order_mul _ _))
    rw [order_beta1_sub_partialR k]
  have hsplit : eval2 beta1 beta2 F -
        eval2 (partialR k : PowerSeries (ZMod 2)) (partialS k : PowerSeries (ZMod 2)) F =
      (eval2 beta1 beta2 F - eval2 beta1 (partialS k : PowerSeries (ZMod 2)) F) +
      (eval2 beta1 (partialS k : PowerSeries (ZMod 2)) F -
        eval2 (partialR k : PowerSeries (ZMod 2)) (partialS k : PowerSeries (ZMod 2)) F) := by
    ring
  rw [hsplit]
  exact (le_min hord1 hord2).trans (PowerSeries.min_order_le_order_add _ _)

private lemma eval2_partial_order_le
    (F : Polynomial (Polynomial (Polynomial (ZMod 2)))) (k : ℕ)
    {T₀ dX : ℕ}
    (hcoeff_deg : ∀ j, ((F.coeff j).eval (partialR k)).natDegree ≤ T₀ + dX * expN k)
    (hcTop_eval_ne : F.leadingCoeff.eval (partialR k) ≠ 0)
    (hgap1 : T₀ + dX * expN k < expM k) :
    (eval2 (partialR k : PowerSeries (ZMod 2)) (partialS k : PowerSeries (ZMod 2)) F).order ≤
      ((T₀ + dX * expN k + F.natDegree * expM k : ℕ) : ℕ∞) := by
  let dY := F.natDegree
  let F_poly : Polynomial (ZMod 2) :=
    ∑ j ∈ Finset.range (dY + 1), (F.coeff j).eval (partialR k) * (partialS k) ^ j
  have hterm_deg : ∀ j, ((F.coeff j).eval (partialR k) * (partialS k) ^ j).natDegree ≤
      T₀ + dX * expN k + j * expM k := by
    intro j
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := hcoeff_deg j
    have h2 : ((partialS k) ^ j).natDegree ≤ j * expM k := by
      rw [← natDegree_partialS k]; exact Polynomial.natDegree_pow_le
    omega
  have hF_poly_ne : F_poly ≠ 0 := by
    have hsplit_F : F_poly =
        (∑ j ∈ Finset.range dY, (F.coeff j).eval (partialR k) * (partialS k) ^ j) +
        F.leadingCoeff.eval (partialR k) * (partialS k) ^ dY := by
      dsimp only [F_poly, Polynomial.leadingCoeff, dY]
      exact Finset.sum_range_succ _ _
    rw [hsplit_F]
    set p_low := ∑ j ∈ Finset.range dY, (F.coeff j).eval (partialR k) * (partialS k) ^ j
    set p_top := F.leadingCoeff.eval (partialR k) * (partialS k) ^ dY
    have htop_ne : p_top ≠ 0 := mul_ne_zero hcTop_eval_ne (pow_ne_zero dY (partialS_ne_zero k))
    by_cases hdY0 : dY = 0
    · simp [p_low, hdY0, htop_ne]
    · have htop_deg : dY * expM k ≤ p_top.natDegree := by
        rw [Polynomial.natDegree_mul hcTop_eval_ne (pow_ne_zero dY (partialS_ne_zero k)),
          Polynomial.natDegree_pow, natDegree_partialS k]
        omega
      have hlow_deg : p_low.natDegree < dY * expM k := by
        have hle_b : p_low.natDegree ≤ T₀ + dX * expN k + (dY - 1) * expM k := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun j hj => ?_⟩
          rw [Finset.mem_range] at hj
          have h3 : j * expM k ≤ (dY - 1) * expM k := Nat.mul_le_mul_right _ (by omega)
          exact (hterm_deg j).trans (by omega)
        have : 1 * expM k + (dY - 1) * expM k = dY * expM k := by
          rw [← Nat.add_mul, show 1 + (dY - 1) = dY by omega]
        omega
      intro h0
      have hdeg_eq : p_top.natDegree = p_low.natDegree := by
        rw [eq_neg_of_add_eq_zero_right h0, Polynomial.natDegree_neg]
      omega
  have hF_poly_deg : F_poly.natDegree ≤ T₀ + dX * expN k + dY * expM k := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj => ?_⟩
    rw [Finset.mem_range] at hj
    have h3 : j * expM k ≤ dY * expM k := Nat.mul_le_mul_right _ (by omega)
    exact (hterm_deg j).trans (by omega)
  have hF_poly_coe : (F_poly : PowerSeries (ZMod 2)) =
      eval2 (partialR k : PowerSeries (ZMod 2)) (partialS k : PowerSeries (ZMod 2)) F := by
    rw [eval2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range,
      ← algebraMap_poly_to_powerSeries]
    dsimp only [F_poly, dY]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, algebraMap_poly_to_powerSeries]
    congr 1
    rw [eval1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval_eq_sum_range, ← algebraMap_poly_to_powerSeries, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, algebraMap_poly_to_powerSeries, algebraMap_poly_to_powerSeries]
  rw [← hF_poly_coe]
  exact (poly_order_le_natDegree hF_poly_ne).trans (by exact_mod_cast hF_poly_deg)

/-- **Proposition C (Algebraic Independence of `β₁, β₂` over `𝔽₂(t)`)**:
For EVERY nonzero bivariate polynomial `F ∈ 𝔽₂[t][X][Y]`, evaluating `(X, Y) ↦ (β₁, β₂)` yields
a nonzero power series `F(t, β₁, β₂) ≠ 0` in `𝔽₂[[t]]`. -/
theorem propC_algebraic_independence
    (F : Polynomial (Polynomial (Polynomial (ZMod 2)))) (hF : F ≠ 0) :
    eval2 beta1 beta2 F ≠ 0 := by
  intro hzero
  let dY := F.natDegree
  let dX := F.support.sup fun j => (F.coeff j).natDegree
  let T₀ := F.support.sup fun j => tDeg (F.coeff j)
  have hcTop_ne : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF
  classical
  let M₀ := F.leadingCoeff.roots.toFinset.sup Polynomial.natDegree
  let k := max 5 (max (M₀ + 1) (T₀ + dX + dY + 1))
  have hk_N : k ≤ expN k := by have := expN_ge_add_two k; omega
  have hNk_5 : 5 ≤ expN k := le_trans (le_max_left _ _) hk_N
  have hNk_M0 : M₀ < expN k := by
    have : M₀ + 1 ≤ expN k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_N
    omega
  have hNk_T : T₀ + dX + dY + 1 ≤ expN k :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk_N
  have hcTop_eval_ne : F.leadingCoeff.eval (partialR k) ≠ 0 := by
    intro h0
    have hmem : partialR k ∈ F.leadingCoeff.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hcTop_ne]; exact h0
    have hle := Finset.le_sup (f := Polynomial.natDegree) hmem
    rw [natDegree_partialR k] at hle; omega
  have hgap1 : T₀ + dX * expN k < expM k := by
    have h1 : T₀ + dX * expN k ≤ (T₀ + dX) * expN k := by nlinarith
    have h2 : (T₀ + dX) * expN k < (expN k) ^ 2 := by nlinarith
    exact lt_of_le_of_lt h1 (lt_trans h2 (sq_lt_two_pow hNk_5))
  have hcoeff_deg : ∀ j, ((F.coeff j).eval (partialR k)).natDegree ≤ T₀ + dX * expN k := by
    intro j
    by_cases hj : j ∈ F.support
    · rw [← natDegree_partialR k]
      exact eval_natDegree_le
        (Finset.le_sup (f := fun l => tDeg (F.coeff l)) hj)
        (Finset.le_sup (f := fun l => (F.coeff l).natDegree) hj)
    · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.eval_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hord_le := eval2_partial_order_le F k hcoeff_deg hcTop_eval_ne hgap1
  have hord_ge : (expN (k + 1) : ℕ∞) ≤
      (eval2 (partialR k : PowerSeries (ZMod 2)) (partialS k : PowerSeries (ZMod 2)) F).order := by
    have h := eval2_beta_sub_partial_order_ge F k
    rwa [hzero, zero_sub, PowerSeries.order_neg] at h
  have hcontra : expN (k + 1) ≤ T₀ + dX * expN k + dY * expM k := by
    exact_mod_cast hord_ge.trans hord_le
  have hMk_5 : 5 ≤ expM k := le_trans hNk_5 (le_of_lt (expN_lt_expM k))
  have hgap2 : T₀ + dX * expN k + dY * expM k < expN (k + 1) := by
    have h1 : T₀ + dX * expN k + dY * expM k < (dY + 1) * expM k := by
      have : expM k + dY * expM k = (dY + 1) * expM k := by ring
      omega
    have h2 : (dY + 1) * expM k < (expM k) ^ 2 := by
      have hdY_lt : dY + 1 < expM k := lt_of_le_of_lt (by omega) (expN_lt_expM k)
      nlinarith
    exact lt_trans (lt_trans h1 h2) (sq_lt_two_pow hMk_5)
  omega

/-- **Proposition C (No Exact Overlaps for `D = {0, 1, β₁, β₂}`)**:
If `P₀(t) + P₁(t) * β₁ + P₂(t) * β₂ = 0` in `𝔽₂[[t]]` for `P₀, P₁, P₂ ∈ 𝔽₂[t]`, then
`P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0`. -/
theorem propC_no_exact_overlaps (P₀ P₁ P₂ : Polynomial (ZMod 2))
    (h : (P₀ : PowerSeries (ZMod 2)) + (P₁ : PowerSeries (ZMod 2)) * beta1 +
      (P₂ : PowerSeries (ZMod 2)) * beta2 = 0) :
    P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0 := by
  let F : Polynomial (Polynomial (Polynomial (ZMod 2))) :=
    Polynomial.C (Polynomial.C P₀ + Polynomial.C P₁ * Polynomial.X) +
      Polynomial.C (Polynomial.C P₂) * Polynomial.X
  have heval : eval2 beta1 beta2 F = 0 := by
    simp only [F, eval2, eval1, map_add, map_mul, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X, algebraMap_poly_to_powerSeries]
    exact h
  have hF0 : F = 0 := by
    by_contra hne
    exact propC_algebraic_independence F hne heval
  have hcoeff1 : F.coeff 1 = 0 := by rw [hF0, Polynomial.coeff_zero]
  have hcoeff0 : F.coeff 0 = 0 := by rw [hF0, Polynomial.coeff_zero]
  have hP2 : P₂ = 0 := by
    have h1 : (Polynomial.C P₂ : Polynomial (Polynomial (ZMod 2))) = 0 := by
      simpa [F] using hcoeff1
    exact Polynomial.C_eq_zero.mp h1
  have hlin : Polynomial.C P₀ + Polynomial.C P₁ * Polynomial.X = 0 := by
    simpa [F] using hcoeff0
  have hP0 : P₀ = 0 := by
    have := congrArg (fun q : Polynomial (Polynomial (ZMod 2)) => q.coeff 0) hlin
    simpa using this
  have hP1 : P₁ = 0 := by
    have := congrArg (fun q : Polynomial (Polynomial (ZMod 2)) => q.coeff 1) hlin
    simpa using this
  exact ⟨hP0, hP1, hP2⟩

/-- **Proposition C (Exact Word-Level No Exact Overlaps for `D = {0, 1, β₁, β₂}`)**:
Distinct length-`s` words `u ≠ v : Fin s → Fin 4` evaluate to distinct points under
`wordPoint PowerSeries.X propCDigit`. -/
theorem propC_word_no_exact_overlaps (s : ℕ) (u v : Fin s → Fin 4) (huv : u ≠ v) :
    wordPoint PowerSeries.X propCDigit u ≠ wordPoint PowerSeries.X propCDigit v := by
  intro hEq
  let bit (w : Fin s → Fin 4) (d : Fin 4) (j : Fin s) : ZMod 2 := if w j = d then 1 else 0
  let P (d : Fin 4) : Polynomial (ZMod 2) :=
    ∑ j : Fin s, Polynomial.C (bit u d j - bit v d j) * Polynomial.X ^ j.1
  have hdigit : ∀ x : Fin 4,
      propCDigit x =
        PowerSeries.C (if x = 1 then (1 : ZMod 2) else 0) +
        PowerSeries.C (if x = 2 then (1 : ZMod 2) else 0) * beta1 +
        PowerSeries.C (if x = 3 then (1 : ZMod 2) else 0) * beta2 := by
    intro x
    fin_cases x <;> simp [propCDigit]
  have hP_coe : ∀ d : Fin 4,
      (P d : PowerSeries (ZMod 2)) =
        ∑ j : Fin s, PowerSeries.C (bit u d j - bit v d j) *
          (PowerSeries.X : PowerSeries (ZMod 2)) ^ j.1 := by
    intro d
    dsimp only [P]
    rw [← algebraMap_poly_to_powerSeries, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, algebraMap_poly_to_powerSeries, algebraMap_poly_to_powerSeries,
      Polynomial.coe_C, Polynomial.coe_X]
  have hzero :
      (P 1 : PowerSeries (ZMod 2)) + (P 2 : PowerSeries (ZMod 2)) * beta1 +
        (P 3 : PowerSeries (ZMod 2)) * beta2 = 0 := by
    have hdecomp :
        (P 1 : PowerSeries (ZMod 2)) + (P 2 : PowerSeries (ZMod 2)) * beta1 +
          (P 3 : PowerSeries (ZMod 2)) * beta2 =
        wordPoint PowerSeries.X propCDigit u - wordPoint PowerSeries.X propCDigit v := by
      rw [hP_coe 1, hP_coe 2, hP_coe 3, wordPoint, wordPoint,
        Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdigit (u j), hdigit (v j)]
      simp only [bit, map_sub]
      ring
    exact hdecomp.trans (sub_eq_zero.mpr hEq)
  obtain ⟨hP1, hP2, hP3⟩ := propC_no_exact_overlaps (P 1) (P 2) (P 3) hzero
  have hP_coeff : ∀ (d : Fin 4) (j : Fin s), (P d).coeff j.1 = bit u d j - bit v d j := by
    intro d j
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  obtain ⟨j, hj⟩ := Function.ne_iff.mp huv
  have h1 : bit u 1 j = bit v 1 j := sub_eq_zero.mp (by rw [← hP_coeff 1 j, hP1, Polynomial.coeff_zero])
  have h2 : bit u 2 j = bit v 2 j := sub_eq_zero.mp (by rw [← hP_coeff 2 j, hP2, Polynomial.coeff_zero])
  have h3 : bit u 3 j = bit v 3 j := sub_eq_zero.mp (by rw [← hP_coeff 3 j, hP3, Polynomial.coeff_zero])
  dsimp only [bit] at h1 h2 h3
  generalize hu : u j = a at hj h1 h2 h3
  generalize hv : v j = b at hj h1 h2 h3
  fin_cases a <;> fin_cases b <;> simp_all

/-! ## Section 5: General `(B', D₀, r)` Goldilocks Resultant Descent Assembly -/

/-- **General `(B', D₀, r)` Goldilocks Scale-Jump Arithmetic Core (`paper/main.tex` Lemma 5.5(i) Steps 3, 5, 6)**:
For arbitrary `B', D₀, r ≥ 1`, `n ≥ 2 * B'^3 * D₀ + B'^2 + 2 * B' * D₀`, and rational
`R_n > (2 * B'^2 * D₀ + 3 * D₀) * r * n`, setting `C_BD = 2 * B'^3 * D₀ + 4 * B' * D₀ + 4` and
`s = ⌊R_n / (2 * B' * D₀)⌋`, all six Goldilocks scale-jump inequalities hold. -/
theorem goldilocks_final_scale_bound_general {B' D₀ r n : ℕ} {R_n : ℚ}
    (hB' : 1 ≤ B') (hD₀ : 1 ≤ D₀) (hr : 1 ≤ r)
    (hn : 2 * B' ^ 3 * D₀ + B' ^ 2 + 2 * B' * D₀ ≤ n)
    (hR : (((2 * B' ^ 2 * D₀ + 3 * D₀) * r * n : ℕ) : ℚ) < R_n) :
    let C_BD : ℕ := 2 * B' ^ 3 * D₀ + 4 * B' * D₀ + 4
    let s : ℕ := Nat.floor (R_n / ((2 * B' * D₀ : ℕ) : ℚ))
    2 * n ≤ s ∧
    ((2 * B' * D₀ * s : ℕ) : ℚ) ≤ R_n ∧
    R_n < ((2 * B' * D₀ * (s + 1) : ℕ) : ℚ) ∧
    ((B' * D₀ * s + B' * D₀ * n : ℕ) : ℚ) < R_n ∧
    (B' : ℚ) < R_n ∧
    (∀ (e : ℕ) (v_Pmin v_Qtilde : ℚ),
      e ≤ B' → 0 ≤ v_Pmin → v_Pmin ≤ (B' : ℚ) + (B' : ℚ) * R_n → v_Qtilde < R_n →
      (e : ℚ) * v_Pmin + v_Qtilde < ((C_BD * r * s : ℕ) : ℚ)) := by
  intro C_BD s
  have h2BD_pos_nat : 0 < 2 * B' * D₀ :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h2BD_pos : (0 : ℚ) < ((2 * B' * D₀ : ℕ) : ℚ) := by exact_mod_cast h2BD_pos_nat
  have hn_pos : 1 ≤ n := by
    have hsq : 1 ≤ B' ^ 2 := Nat.one_le_pow 2 B' (by omega)
    omega
  have hquad : 4 * B' ≤ 2 * B' ^ 2 + 3 := by nlinarith only [hB']
  have h4BD_le : 4 * B' * D₀ ≤ (2 * B' ^ 2 * D₀ + 3 * D₀) * r := by
    calc
      4 * B' * D₀ ≤ (2 * B' ^ 2 + 3) * D₀ := Nat.mul_le_mul_right D₀ hquad
      _ = 2 * B' ^ 2 * D₀ + 3 * D₀ := by ring
      _ ≤ (2 * B' ^ 2 * D₀ + 3 * D₀) * r := Nat.le_mul_of_pos_right _ hr
  have h4BDn_le : 4 * B' * D₀ * n ≤ (2 * B' ^ 2 * D₀ + 3 * D₀) * r * n :=
    Nat.mul_le_mul_right n h4BD_le
  have h4BDn_lt : ((4 * B' * D₀ * n : ℕ) : ℚ) < R_n :=
    lt_of_le_of_lt (by exact_mod_cast h4BDn_le) hR
  have h2n_le_div : ((2 * n : ℕ) : ℚ) ≤ R_n / ((2 * B' * D₀ : ℕ) : ℚ) := by
    rw [le_div_iff₀ h2BD_pos]
    have hmul : ((2 * n : ℕ) : ℚ) * ((2 * B' * D₀ : ℕ) : ℚ) = ((4 * B' * D₀ * n : ℕ) : ℚ) := by
      push_cast; ring
    rw [hmul]
    exact le_of_lt h4BDn_lt
  have hs_ge_2n : 2 * n ≤ s := Nat.le_floor h2n_le_div
  have hR_div_nonneg : 0 ≤ R_n / ((2 * B' * D₀ : ℕ) : ℚ) :=
    le_trans (Nat.cast_nonneg _) h2n_le_div
  have h2BDs_le : ((2 * B' * D₀ * s : ℕ) : ℚ) ≤ R_n := by
    have hfl : (s : ℚ) ≤ R_n / ((2 * B' * D₀ : ℕ) : ℚ) := Nat.floor_le hR_div_nonneg
    have hmul := (le_div_iff₀ h2BD_pos).mp hfl
    have heq : ((2 * B' * D₀ * s : ℕ) : ℚ) = (s : ℚ) * ((2 * B' * D₀ : ℕ) : ℚ) := by
      push_cast; ring
    rw [heq]; exact hmul
  have hR_lt_succ : R_n < ((2 * B' * D₀ * (s + 1) : ℕ) : ℚ) := by
    have hfl : R_n / ((2 * B' * D₀ : ℕ) : ℚ) < (s : ℚ) + 1 := Nat.lt_floor_add_one _
    have hmul := (div_lt_iff₀ h2BD_pos).mp hfl
    have heq : ((2 * B' * D₀ * (s + 1) : ℕ) : ℚ) = ((s : ℚ) + 1) * ((2 * B' * D₀ : ℕ) : ℚ) := by
      push_cast; ring
    rw [heq]; exact hmul
  have hres_lt : ((B' * D₀ * s + B' * D₀ * n : ℕ) : ℚ) < R_n := by
    have hBD_pos : 0 < B' * D₀ := Nat.mul_pos (by omega) (by omega)
    have hn_lt_s : n < s := by omega
    have hnat : B' * D₀ * s + B' * D₀ * n < 2 * B' * D₀ * s := by
      have h1 : B' * D₀ * n < B' * D₀ * s := Nat.mul_lt_mul_of_pos_left hn_lt_s hBD_pos
      have h2 : B' * D₀ * s + B' * D₀ * s = 2 * B' * D₀ * s := by ring
      omega
    exact lt_of_lt_of_le (by exact_mod_cast hnat) h2BDs_le
  have hB'_lt : (B' : ℚ) < R_n := by
    have hnat : B' ≤ 4 * B' * D₀ * n := by
      calc
        B' = B' * 1 := (Nat.mul_one B').symm
        _ ≤ B' * (4 * D₀ * n) := Nat.mul_le_mul_left B' (by nlinarith only [hD₀, hn_pos])
        _ = 4 * B' * D₀ * n := by ring
    exact lt_of_le_of_lt (by exact_mod_cast hnat) h4BDn_lt
  refine ⟨hs_ge_2n, h2BDs_le, hR_lt_succ, hres_lt, hB'_lt, ?_⟩
  intro e v_Pmin v_Qtilde he hv_nonneg hv_le hvQ_lt
  have he_q : (e : ℚ) ≤ (B' : ℚ) := by exact_mod_cast he
  have h1 : (e : ℚ) * v_Pmin ≤ (B' : ℚ) * ((B' : ℚ) + (B' : ℚ) * R_n) :=
    le_trans (mul_le_mul_of_nonneg_right he_q hv_nonneg)
      (mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg B'))
  have h1_eq : (B' : ℚ) * ((B' : ℚ) + (B' : ℚ) * R_n) + R_n =
      (B' : ℚ) ^ 2 + ((B' : ℚ) ^ 2 + 1) * R_n := by ring
  have h2 : (e : ℚ) * v_Pmin + v_Qtilde < (B' : ℚ) ^ 2 + ((B' : ℚ) ^ 2 + 1) * R_n := by
    linarith only [h1, hvQ_lt, h1_eq]
  have h3 : (B' : ℚ) ^ 2 + ((B' : ℚ) ^ 2 + 1) * R_n <
      (B' : ℚ) ^ 2 + ((B' : ℚ) ^ 2 + 1) * ((2 * B' * D₀ * (s + 1) : ℕ) : ℚ) := by
    have hpos : (0 : ℚ) < (B' : ℚ) ^ 2 + 1 := by positivity
    have hmul := mul_lt_mul_of_pos_left hR_lt_succ hpos
    linarith only [hmul]
  have h4_eq : (B' : ℚ) ^ 2 + ((B' : ℚ) ^ 2 + 1) * ((2 * B' * D₀ * (s + 1) : ℕ) : ℚ) =
      (((2 * B' ^ 3 * D₀ + 2 * B' * D₀) * s +
        (2 * B' ^ 3 * D₀ + B' ^ 2 + 2 * B' * D₀) : ℕ) : ℚ) := by
    push_cast; ring
  have h4_nat : (2 * B' ^ 3 * D₀ + 2 * B' * D₀) * s +
      (2 * B' ^ 3 * D₀ + B' ^ 2 + 2 * B' * D₀) ≤ C_BD * r * s := by
    have htail : 2 * B' ^ 3 * D₀ + B' ^ 2 + 2 * B' * D₀ ≤ s := by omega
    have hcoeff : 2 * B' ^ 3 * D₀ + 2 * B' * D₀ + 1 ≤ C_BD := by
      dsimp only [C_BD]
      have h42 : 4 * B' * D₀ = 2 * B' * D₀ + 2 * B' * D₀ := by ring
      omega
    calc
      (2 * B' ^ 3 * D₀ + 2 * B' * D₀) * s + (2 * B' ^ 3 * D₀ + B' ^ 2 + 2 * B' * D₀)
          ≤ (2 * B' ^ 3 * D₀ + 2 * B' * D₀) * s + s := Nat.add_le_add_left htail _
      _ = (2 * B' ^ 3 * D₀ + 2 * B' * D₀ + 1) * s := by ring
      _ ≤ C_BD * s := Nat.mul_le_mul_right s hcoeff
      _ ≤ C_BD * (r * s) := Nat.mul_le_mul_left C_BD (Nat.le_mul_of_pos_left s hr)
      _ = C_BD * r * s := by ring
  exact lt_of_lt_of_le (lt_trans h2 h3) (by rw [h4_eq]; exact_mod_cast h4_nat)

/-- `tDeg` of a power of a nonzero bivariate polynomial over an integral domain. -/
lemma tDeg_pow {F : Type*} [CommRing F] [IsDomain F] {P : Polynomial (Polynomial F)}
    (hP : P ≠ 0) (e : ℕ) : tDeg (P ^ e) = e * tDeg P := by
  induction e with
  | zero => simp [tDeg_one]
  | succ k ih =>
    rw [pow_succ, tDeg_mul (pow_ne_zero k hP) hP, ih]
    ring

private lemma val_neg_one {R : Type*} [CommRing R] (v : R → WithTop ℚ)
    (hv_one : v 1 = 0) (hv_mul : ∀ x y, v (x * y) = v x + v y) :
    v (-1) = 0 := by
  have hsq : v (-1) + v (-1) = 0 := by
    rw [← hv_mul (-1) (-1), show (-1 : R) * (-1) = 1 by ring, hv_one]
  cases h : v (-1) with
  | top =>
    rw [h] at hsq
    simp at hsq
  | coe q =>
    rw [h, ← WithTop.coe_add, ← WithTop.coe_zero] at hsq
    have hq : q + q = 0 := WithTop.coe_eq_coe.mp hsq
    have hq_zero : q = 0 := by linarith only [hq]
    subst hq_zero
    rfl

private lemma val_neg {R : Type*} [CommRing R] (v : R → WithTop ℚ)
    (hv_one : v 1 = 0) (hv_mul : ∀ x y, v (x * y) = v x + v y) (x : R) :
    v (-x) = v x := by
  rw [show -x = (-1 : R) * x by ring, hv_mul, val_neg_one v hv_one hv_mul, zero_add]

private lemma val_add_eq_left_of_lt {R : Type*} [CommRing R] (v : R → WithTop ℚ)
    (hv_one : v 1 = 0) (hv_mul : ∀ x y, v (x * y) = v x + v y)
    (hv_add : ∀ x y, min (v x) (v y) ≤ v (x + y))
    {x y : R} (hlt : v x < v y) :
    v (x + y) = v x := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hmin : v x < min (v (x + y)) (v (-y)) := by
      rw [val_neg v hv_one hv_mul]
      exact lt_min hgt hlt
    have htri : min (v (x + y)) (v (-y)) ≤ v x := by
      have h := hv_add (x + y) (-y)
      rwa [add_neg_cancel_right] at h
    exact not_lt_of_ge htri hmin
  · exact (min_eq_left (le_of_lt hlt)) ▸ hv_add x y

private lemma val_le_of_dvd {R : Type*} [CommRing R] (v : R → WithTop ℚ)
    (hv_nonneg : ∀ x, (0 : WithTop ℚ) ≤ v x)
    (hv_mul : ∀ x y, v (x * y) = v x + v y)
    {a b : R} (hdvd : a ∣ b) :
    v a ≤ v b := by
  obtain ⟨c, rfl⟩ := hdvd
  rw [hv_mul]
  simpa using add_le_add le_rfl (hv_nonneg c)

private lemma val_pow_coe {R : Type*} [CommRing R] (v : R → WithTop ℚ)
    (hv_one : v 1 = 0) (hv_mul : ∀ x y, v (x * y) = v x + v y)
    {x : R} {q : ℚ} (hx : v x = (q : WithTop ℚ)) (e : ℕ) :
    v (x ^ e) = (((e : ℚ) * q : ℚ) : WithTop ℚ) := by
  induction e with
  | zero => simp [hv_one]
  | succ k ih =>
    rw [pow_succ, hv_mul, ih, hx, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

/-- **Theorem B — General `(B', D₀, r)` End-to-End 6-Step Goldilocks Resultant Descent Assembly
(`paper/main.tex` Lemma 5.5(i) Steps 3–6)**:
Over ANY field `F` and ANY commutative `F[t]`-algebra `(R_bar, ι)` equipped with a non-archimedean
valuation `v : R_bar → WithTop ℚ` satisfying the standard valuation axioms (e.g. `𝒪_{\overline{K}}`
with `v_t`, or `PowerSeries F` via `WithTop.map Nat.cast ∘ PowerSeries.order`), given a minimal
factor `P_min ∈ F[t][X]` with root `α ∈ R_bar` close to `λ` at scale `R_n > (2 B'^2 D₀ + 3 D₀) r n`,
the Goldilocks scale `s = ⌊R_n / (2 B' D₀)⌋ ≥ 2 n` uniformly bounds `v(Q(λ)) < C_BD * r * s` for
EVERY nonzero `Q ∈ F[t][X]` with `deg_X Q < D₀ * s`, `tDeg Q ≤ B'`, and multiplicity decomposition
`Q = P_min ^ e * Q_tilde` having non-vanishing resultant whenever `deg_X Q_tilde ≥ 1`. -/
theorem theoremB_general_B_D0_goldilocks_assembly
    {F R_bar : Type*} [Field F] [CommRing R_bar]
    (ι : Polynomial F →+* R_bar)
    (v : R_bar → WithTop ℚ)
    (hv_zero : v 0 = ⊤)
    (hv_one : v 1 = 0)
    (hv_nonneg : ∀ x, (0 : WithTop ℚ) ≤ v x)
    (hv_mul : ∀ x y, v (x * y) = v x + v y)
    (hv_add : ∀ x y, min (v x) (v y) ≤ v (x + y))
    (hv_poly : ∀ f : Polynomial F, f ≠ 0 → v (ι f) ≤ ((f.natDegree : ℚ) : WithTop ℚ))
    {B' D₀ r n : ℕ} (hB' : 1 ≤ B') (hD₀ : 1 ≤ D₀) (hr : 1 ≤ r)
    (hn : 2 * B' ^ 3 * D₀ + B' ^ 2 + 2 * B' * D₀ ≤ n)
    (lam alpha : R_bar)
    (P_min : Polynomial (Polynomial F))
    (hP_min_ne : P_min ≠ 0)
    (hP_min_X_ge : 1 ≤ P_min.natDegree) (hP_min_X_lt : P_min.natDegree < D₀ * n)
    (hP_min_t_ge : 1 ≤ tDeg P_min) (hP_min_t_le : tDeg P_min ≤ B')
    (halpha_root : P_min.eval₂ ι alpha = 0)
    {R_n : ℚ} (hR : (((2 * B' ^ 2 * D₀ + 3 * D₀) * r * n : ℕ) : ℚ) < R_n)
    (hclose : (R_n : WithTop ℚ) ≤ v (lam - alpha))
    (hP_min_val : v (P_min.eval₂ ι lam) ≤ (((B' : ℚ) + (B' : ℚ) * R_n : ℚ) : WithTop ℚ)) :
    let C_BD : ℕ := 2 * B' ^ 3 * D₀ + 4 * B' * D₀ + 4
    let s : ℕ := Nat.floor (R_n / ((2 * B' * D₀ : ℕ) : ℚ))
    2 * n ≤ s ∧ ∀ (Q Q_tilde : Polynomial (Polynomial F)) (e : ℕ),
      Q ≠ 0 → Q.natDegree < D₀ * s → tDeg Q ≤ B' →
      Q = P_min ^ e * Q_tilde →
      (1 ≤ Q_tilde.natDegree →
        Polynomial.resultant P_min Q_tilde P_min.natDegree Q_tilde.natDegree ≠ 0) →
      v (Q.eval₂ ι lam) < (((C_BD * r * s : ℕ) : ℚ) : WithTop ℚ) := by
  intro C_BD s
  have _ : v (P_min.eval₂ ι alpha) = ⊤ := halpha_root ▸ hv_zero
  obtain ⟨hs_ge_2n, _h2BDs_le, _hR_lt_succ, hres_lt, hB'_lt, hfinal⟩ :=
    goldilocks_final_scale_bound_general hB' hD₀ hr hn hR
  refine ⟨hs_ge_2n, fun Q Q_tilde e hQ_ne hQ_deg hQ_tDeg hQ_fac hres_ne => ?_⟩
  have hQ_tilde_ne : Q_tilde ≠ 0 := by
    intro h0
    exact hQ_ne (by rw [hQ_fac, h0, mul_zero])
  have hP_pow_ne : P_min ^ e ≠ 0 := pow_ne_zero e hP_min_ne
  -- Step 4a: Multiplicity and `t`-degree bounds via additivity `tDeg_mul`
  have htDeg_fac : tDeg Q = e * tDeg P_min + tDeg Q_tilde := by
    rw [hQ_fac, tDeg_mul hP_pow_ne hQ_tilde_ne, tDeg_pow hP_min_ne e]
  have he_le : e ≤ B' := by
    have h1 : e ≤ e * tDeg P_min := Nat.le_mul_of_pos_right e hP_min_t_ge
    omega
  have hQ_tilde_tDeg : tDeg Q_tilde ≤ B' := by omega
  have hQ_tilde_X_lt : Q_tilde.natDegree < D₀ * s := by
    have hdeg_mul : Q.natDegree = (P_min ^ e).natDegree + Q_tilde.natDegree := by
      rw [hQ_fac, Polynomial.natDegree_mul hP_pow_ne hQ_tilde_ne]
    omega
  -- Step 4b–5: Upper bound `v (Q_tilde.eval₂ ι lam) < R_n`
  have hQ_tilde_val_lt : v (Q_tilde.eval₂ ι lam) < (R_n : WithTop ℚ) := by
    by_cases hdeg0 : Q_tilde.natDegree = 0
    · -- Constant-in-`X` case: `Q_tilde = C (Q_tilde.coeff 0)`
      have hC : Q_tilde = Polynomial.C (Q_tilde.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc_ne : Q_tilde.coeff 0 ≠ 0 := by
        intro hc0
        apply hQ_tilde_ne
        rw [hC, hc0, map_zero]
      have heval_C : Q_tilde.eval₂ ι lam = ι (Q_tilde.coeff 0) := by
        conv_lhs => rw [hC]
        simp [Polynomial.eval₂_C]
      have hc_deg : (Q_tilde.coeff 0).natDegree ≤ B' :=
        (tDeg_coeff_le Q_tilde 0).trans hQ_tilde_tDeg
      have hle_B' : v (Q_tilde.eval₂ ι lam) ≤ ((B' : ℚ) : WithTop ℚ) := by
        rw [heval_C]
        refine (hv_poly (Q_tilde.coeff 0) hc_ne).trans ?_
        exact WithTop.coe_le_coe.mpr (by exact_mod_cast hc_deg)
      exact lt_of_le_of_lt hle_B' (WithTop.coe_lt_coe.mpr hB'_lt)
    · -- Non-constant-in-`X` case: Sylvester resultant + Bézout + strict ultrametric invariance
      have hQ_tilde_X_ge : 1 ≤ Q_tilde.natDegree := Nat.pos_of_ne_zero hdeg0
      set res : Polynomial F :=
        Polynomial.resultant P_min Q_tilde P_min.natDegree Q_tilde.natDegree
      have hres_nonzero : res ≠ 0 := hres_ne hQ_tilde_X_ge
      have hres_tDeg : res.natDegree ≤ B' * Q_tilde.natDegree + B' * P_min.natDegree :=
        sylvester_resultant_tDegree_le P_min Q_tilde hP_min_t_le hQ_tilde_tDeg
      have hres_deg_lt : ((res.natDegree : ℚ) : WithTop ℚ) < (R_n : WithTop ℚ) := by
        have hnat : res.natDegree ≤ B' * D₀ * s + B' * D₀ * n := by
          have h1 : B' * Q_tilde.natDegree ≤ B' * (D₀ * s) :=
            Nat.mul_le_mul_left B' (le_of_lt hQ_tilde_X_lt)
          have h2 : B' * P_min.natDegree ≤ B' * (D₀ * n) :=
            Nat.mul_le_mul_left B' (le_of_lt hP_min_X_lt)
          calc
            res.natDegree ≤ B' * Q_tilde.natDegree + B' * P_min.natDegree := hres_tDeg
            _ ≤ B' * (D₀ * s) + B' * (D₀ * n) := Nat.add_le_add h1 h2
            _ = B' * D₀ * s + B' * D₀ * n := by ring
        have hq : (res.natDegree : ℚ) < R_n :=
          lt_of_le_of_lt (by exact_mod_cast hnat) hres_lt
        exact WithTop.coe_lt_coe.mpr hq
      obtain ⟨U, V, hUV⟩ :=
        sylvester_bezout_identity P_min Q_tilde le_rfl le_rfl (Or.inl hP_min_X_ge)
      have heval_bezout := congrArg (Polynomial.eval₂RingHom ι alpha) hUV
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, halpha_root, mul_zero, zero_add] at heval_bezout
      have hQalpha_dvd : Q_tilde.eval₂ ι alpha ∣ ι res :=
        ⟨V.eval₂ ι alpha, by rw [mul_comm]; exact heval_bezout.symm⟩
      have hQalpha_le_res : v (Q_tilde.eval₂ ι alpha) ≤ ((res.natDegree : ℚ) : WithTop ℚ) :=
        (val_le_of_dvd v hv_nonneg hv_mul hQalpha_dvd).trans (hv_poly res hres_nonzero)
      have hQalpha_lt_Rn : v (Q_tilde.eval₂ ι alpha) < (R_n : WithTop ℚ) :=
        lt_of_le_of_lt hQalpha_le_res hres_deg_lt
      have hdiff_dvd : (lam - alpha) ∣ (Q_tilde.eval₂ ι lam - Q_tilde.eval₂ ι alpha) := by
        rw [← Polynomial.eval_map, ← Polynomial.eval_map]
        exact Polynomial.sub_dvd_eval_sub lam alpha (Q_tilde.map ι)
      have hdiff_ge : (R_n : WithTop ℚ) ≤ v (Q_tilde.eval₂ ι lam - Q_tilde.eval₂ ι alpha) :=
        hclose.trans (val_le_of_dvd v hv_nonneg hv_mul hdiff_dvd)
      have hlt : v (Q_tilde.eval₂ ι alpha) < v (Q_tilde.eval₂ ι lam - Q_tilde.eval₂ ι alpha) :=
        lt_of_lt_of_le hQalpha_lt_Rn hdiff_ge
      have hsplit : Q_tilde.eval₂ ι lam =
          Q_tilde.eval₂ ι alpha + (Q_tilde.eval₂ ι lam - Q_tilde.eval₂ ι alpha) := by ring
      rw [hsplit, val_add_eq_left_of_lt v hv_one hv_mul hv_add hlt]
      exact hQalpha_lt_Rn
  -- Step 6: Extract rational valuations and apply `goldilocks_final_scale_bound_general`
  have hQ_eval : Q.eval₂ ι lam = (P_min.eval₂ ι lam) ^ e * Q_tilde.eval₂ ι lam := by
    change (Polynomial.eval₂RingHom ι lam) Q =
      ((Polynomial.eval₂RingHom ι lam) P_min) ^ e * (Polynomial.eval₂RingHom ι lam) Q_tilde
    rw [hQ_fac, map_mul, map_pow]
  cases hvP : v (P_min.eval₂ ι lam) with
  | top =>
    rw [hvP] at hP_min_val
    exact absurd (top_le_iff.mp hP_min_val) WithTop.coe_ne_top
  | coe v_Pmin =>
    cases hvQ : v (Q_tilde.eval₂ ι lam) with
    | top =>
      rw [hvQ] at hQ_tilde_val_lt
      exact absurd hQ_tilde_val_lt (by simp)
    | coe v_Qtilde =>
      have hvP_nonneg : 0 ≤ v_Pmin := by
        have h0 := hv_nonneg (P_min.eval₂ ι lam)
        rw [hvP, ← WithTop.coe_zero] at h0
        exact WithTop.coe_le_coe.mp h0
      have hvP_le : v_Pmin ≤ (B' : ℚ) + (B' : ℚ) * R_n := by
        rw [hvP] at hP_min_val
        exact WithTop.coe_le_coe.mp hP_min_val
      have hvQ_lt : v_Qtilde < R_n := by
        rw [hvQ] at hQ_tilde_val_lt
        exact WithTop.coe_lt_coe.mp hQ_tilde_val_lt
      have hbound := hfinal e v_Pmin v_Qtilde he_le hvP_nonneg hvP_le hvQ_lt
      rw [hQ_eval, hv_mul, val_pow_coe v hv_one hv_mul hvP e, hvQ, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr hbound

/-- Non-vacuousness check: `v_t = WithTop.map (Nat.cast : ℕ → ℚ) ∘ PowerSeries.order` on
`PowerSeries F` satisfies all six non-archimedean valuation axioms required by
`theoremB_general_B_D0_goldilocks_assembly`. -/
theorem powerSeries_order_satisfies_val_axioms {F : Type*} [Field F] :
    let ι := algebraMap (Polynomial F) (PowerSeries F)
    let v : PowerSeries F → WithTop ℚ := fun x => WithTop.map (Nat.cast : ℕ → ℚ) x.order
    v 0 = ⊤ ∧
    v 1 = 0 ∧
    (∀ x, (0 : WithTop ℚ) ≤ v x) ∧
    (∀ x y, v (x * y) = v x + v y) ∧
    (∀ x y, min (v x) (v y) ≤ v (x + y)) ∧
    (∀ f : Polynomial F, f ≠ 0 → v (ι f) ≤ ((f.natDegree : ℚ) : WithTop ℚ)) := by
  intro ι v
  have hmono : Monotone (WithTop.map (Nat.cast : ℕ → ℚ)) := by
    intro a b hab
    cases a with
    | top =>
      cases b with
      | top => exact le_rfl
      | coe n => exact absurd hab (by simp)
    | coe m =>
      cases b with
      | top => exact le_top
      | coe n =>
        simp only [WithTop.map_coe, WithTop.coe_le_coe]
        exact_mod_cast (WithTop.coe_le_coe.mp hab)
  have hf_nonneg : ∀ a : WithTop ℕ, (0 : WithTop ℚ) ≤ WithTop.map (Nat.cast : ℕ → ℚ) a := by
    intro a
    cases a with
    | top => simp
    | coe n =>
      simp only [WithTop.map_coe, ← WithTop.coe_zero, WithTop.coe_le_coe]
      exact Nat.cast_nonneg n
  have hf_add : ∀ a b : WithTop ℕ,
      WithTop.map (Nat.cast : ℕ → ℚ) (a + b) =
        WithTop.map (Nat.cast : ℕ → ℚ) a + WithTop.map (Nat.cast : ℕ → ℚ) b := by
    intro a b
    cases a with
    | top => simp
    | coe m =>
      cases b with
      | top => simp
      | coe n =>
        rw [← WithTop.coe_add, WithTop.map_coe, WithTop.map_coe, WithTop.map_coe,
          ← WithTop.coe_add]
        simp
  have hf_nat : ∀ n : ℕ,
      WithTop.map (Nat.cast : ℕ → ℚ) ((n : ℕ) : WithTop ℕ) = ((n : ℚ) : WithTop ℚ) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, ← WithTop.coe_zero, WithTop.map_coe]
    | succ k ih =>
      have h1 : WithTop.map (Nat.cast : ℕ → ℚ) (1 : WithTop ℕ) = ((1 : ℚ) : WithTop ℚ) := by
        rw [← WithTop.coe_one, WithTop.map_coe]
        simp
      rw [Nat.cast_succ, hf_add, ih, h1, ← WithTop.coe_add, Nat.cast_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [v]
    rw [PowerSeries.order_zero]
    rfl
  · have h1 : (1 : PowerSeries F).order = ((0 : ℕ) : ℕ∞) := by
      rw [PowerSeries.order_eq_nat]
      exact ⟨by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    dsimp only [v]
    rw [h1]
    exact (hf_nat 0).trans (by simp)
  · intro x
    exact hf_nonneg x.order
  · intro x y
    dsimp only [v]
    rw [PowerSeries.order_mul]
    exact hf_add x.order y.order
  · intro x y
    dsimp only [v]
    have hmin : min (WithTop.map (Nat.cast : ℕ → ℚ) x.order)
        (WithTop.map (Nat.cast : ℕ → ℚ) y.order) =
        WithTop.map (Nat.cast : ℕ → ℚ) (min x.order y.order) :=
      (hmono.map_min).symm
    rw [hmin]
    exact hmono (PowerSeries.min_order_le_order_add x y)
  · intro f hf
    dsimp only [v, ι]
    rw [algebraMap_poly_to_powerSeries]
    have hle : WithTop.map (Nat.cast : ℕ → ℚ) (f : PowerSeries F).order ≤
        WithTop.map (Nat.cast : ℕ → ℚ) ((f.natDegree : ℕ) : WithTop ℕ) :=
      hmono (poly_order_le_natDegree hf)
    exact (hf_nat f.natDegree) ▸ hle

end CharpEntropyInverse
