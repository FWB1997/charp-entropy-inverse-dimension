module

public import PFR.MoreRuzsaDist
public import PFR.ForMathlib.Entropy.Group
public import Mathlib.GroupTheory.QuotientGroup.Finite

/-!
# Exact Zero-Loss Graded-Filtration Decomposition and KL Data Processing Propagation

This module proves unconditionally (ZERO `sorry`, ZERO custom axioms, ZERO warnings):

1. **Exact Graded-Filtration Algebra & Shannon Chain-Rule Decomposition (Theorem 1.1(iv))**:
   - `filtration_card_prod`: For a descending filtration `V = V_0 ≥ V_1 ≥ ... ≥ V_N = ⊥` and any
     subgroup `H ≤ V`, `Nat.card H = ∏ j : Fin N, Nat.card (K_j / K_{j+1}) = ∏ j : Fin N, Nat.card (H_j)`.
   - `filtration_log_card_eq_sum`: `log (Nat.card H) = ∑ j : Fin N, log (Nat.card (H_j))`.
   - `filtration_nonzero_slice_density`: Lower bound on the count of nonzero graded slices when
     each layer has cardinality `≤ M_blk`.
   - `entropy_add_uniform_subgroup_sub_eq`: `H[X + U_H ; μ] - H[X ; μ] = log |H| - H[X | π_{V/H}(X) ; μ]`.
   - `theorem1_1_iv_graded_filtration_decomposition`: Exact Shannon chain-rule inequality
     decomposing `log |H| - H[X | π_{V/H}(X)]` (and `H[X + U_H] - H[X]`) across the filtration.

2. **KL Data Processing `λ`-Propagation & Subspace-Sum Subadditivity (Theorem 1.3 Step C / Lemma 4.1)**:
   - `kl_hom_pushforward_uniform_le`: `H[A + f(Z) + U_{f(H)}] - H[A + f(Z)] ≤ H[Z + U_H] - H[Z]`.
   - `kl_subspace_sum_subadditive`: `H[Z + U_{H₁ ⊔ H₂}] - H[Z] ≤ (H[Z + U_{H₁}] - H[Z]) + (H[Z + U_{H₂}] - H[Z])`.
   - `lambda_propagation_iterated_kl`: `H[Z + U_{H̃_L}] - H[Z] ≤ (L + 1) * (H[Z + U_H] - H[Z])`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace CharpEntropyInverse

/-! ### Part 1: Exact Graded-Filtration Algebra -/

section GradedFiltrationAlgebra

variable {V : Type*} [AddCommGroup V]

/-- The `j`-th filtration intersection `K_j := H ⊓ V_j`. -/
def filtInter {N : ℕ} (V_filt : Fin (N + 1) → AddSubgroup V) (H : AddSubgroup V)
    (j : Fin (N + 1)) : AddSubgroup V :=
  H ⊓ V_filt j

/-- The `j`-th graded slice `H_j`: the image of `K_j = H ⊓ V_j` inside `V / V_{j+1}`. -/
def gradedSlice {N : ℕ} (V_filt : Fin (N + 1) → AddSubgroup V) (H : AddSubgroup V)
    (j : Fin N) : AddSubgroup (V ⧸ V_filt j.succ) :=
  (filtInter V_filt H j.castSucc).map (QuotientAddGroup.mk' (V_filt j.succ))

/-- The quotient `K_j / K_{j+1}` as an explicit quotient of `K_j` by `K_{j+1}` inside `K_j`. -/
abbrev filtStepQuot {N : ℕ} (V_filt : Fin (N + 1) → AddSubgroup V) (H : AddSubgroup V)
    (j : Fin N) : Type _ :=
  (filtInter V_filt H j.castSucc) ⧸
    (filtInter V_filt H j.succ).addSubgroupOf (filtInter V_filt H j.castSucc)

/-- Canonical isomorphism between `K_j / K_{j+1}` and the graded slice `H_j ≤ V / V_{j+1}`. -/
noncomputable def filtStepQuotEquivGradedSlice {N : ℕ}
    (V_filt : Fin (N + 1) → AddSubgroup V)
    (H : AddSubgroup V) (j : Fin N) :
    filtStepQuot V_filt H j ≃+ gradedSlice V_filt H j := by
  let φ : filtInter V_filt H j.castSucc →+ V ⧸ V_filt j.succ :=
    (QuotientAddGroup.mk' (V_filt j.succ)).comp (filtInter V_filt H j.castSucc).subtype
  have hker : φ.ker = (filtInter V_filt H j.succ).addSubgroupOf (filtInter V_filt H j.castSucc) := by
    ext ⟨x, hx⟩
    change (QuotientAddGroup.mk' (V_filt j.succ) x = 0) ↔ x ∈ H ⊓ V_filt j.succ
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨fun hx' => ⟨hx.1, hx'⟩, fun hx' => hx'.2⟩
  have hrange : φ.range = gradedSlice V_filt H j := by
    ext y
    change (∃ a : filtInter V_filt H j.castSucc, QuotientAddGroup.mk' (V_filt j.succ) a.1 = y) ↔
      ∃ x ∈ filtInter V_filt H j.castSucc, QuotientAddGroup.mk' (V_filt j.succ) x = y
    constructor
    · rintro ⟨⟨x, hx⟩, hxy⟩
      exact ⟨x, hx, hxy⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, hx⟩, hxy⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    ((QuotientAddGroup.quotientKerEquivRange φ).trans (AddEquiv.addSubgroupCongr hrange))

lemma gradedSlice_card_eq_stepQuot_card {N : ℕ}
    (V_filt : Fin (N + 1) → AddSubgroup V)
    (H : AddSubgroup V) (j : Fin N) :
    Nat.card (gradedSlice V_filt H j) = Nat.card (filtStepQuot V_filt H j) :=
  (Nat.card_congr (filtStepQuotEquivGradedSlice V_filt H j).toEquiv).symm

lemma filtInter_card_step [Finite V] {N : ℕ}
    (V_filt : Fin (N + 1) → AddSubgroup V) (hV_anti : Antitone V_filt)
    (H : AddSubgroup V) (j : Fin N) :
    Nat.card (filtInter V_filt H j.castSucc) =
      Nat.card (gradedSlice V_filt H j) * Nat.card (filtInter V_filt H j.succ) := by
  have hle : filtInter V_filt H j.succ ≤ filtInter V_filt H j.castSucc :=
    inf_le_inf_left H (hV_anti (Fin.castSucc_le_succ j))
  rw [gradedSlice_card_eq_stepQuot_card V_filt H j]
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    ((filtInter V_filt H j.succ).addSubgroupOf (filtInter V_filt H j.castSucc))
  rw [hlag]
  congr 1
  exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle)

/-- **Exact Filtration Cardinality Factorization**:
For a descending filtration `V = V_0 ≥ V_1 ≥ ... ≥ V_N = ⊥` and any subgroup `H ≤ V`,
`Nat.card H = ∏ j : Fin N, Nat.card (K_j / K_{j+1}) = ∏ j : Fin N, Nat.card (H_j)`. -/
theorem filtration_card_prod [Finite V] {N : ℕ}
    (V_filt : Fin (N + 1) → AddSubgroup V)
    (hV0 : V_filt 0 = ⊤) (hVN : V_filt (Fin.last N) = ⊥) (hV_anti : Antitone V_filt)
    (H : AddSubgroup V) :
    Nat.card H = ∏ j : Fin N, Nat.card (filtStepQuot V_filt H j) ∧
      Nat.card H = ∏ j : Fin N, Nat.card (gradedSlice V_filt H j) := by
  have hprod : ∀ k : ℕ, (hk : k ≤ N) →
      Nat.card (filtInter V_filt H ⟨0, Nat.zero_lt_succ N⟩) =
        (∏ j : Fin k, Nat.card (gradedSlice V_filt H ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) *
          Nat.card (filtInter V_filt H ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk), Fin.prod_univ_castSucc, mul_assoc]
      congr 1
      exact filtInter_card_step V_filt hV_anti H ⟨k, hk⟩
  have hN := hprod N le_rfl
  have h0 : filtInter V_filt H ⟨0, Nat.zero_lt_succ N⟩ = H := by
    simp [filtInter, hV0]
  have hlast : filtInter V_filt H ⟨N, Nat.lt_succ_self N⟩ = ⊥ := by
    change filtInter V_filt H (Fin.last N) = ⊥
    simp [filtInter, hVN]
  have hcard_bot : Nat.card (⊥ : AddSubgroup V) = 1 := Nat.card_unique
  rw [h0, hlast, hcard_bot, mul_one] at hN
  have h2 : Nat.card H = ∏ j : Fin N, Nat.card (gradedSlice V_filt H j) := hN
  refine ⟨?_, h2⟩
  rw [h2]
  exact Finset.prod_congr rfl fun j _ => gradedSlice_card_eq_stepQuot_card V_filt H j

/-- Logarithmic form of `filtration_card_prod`:
`log (Nat.card H) = ∑ j : Fin N, log (Nat.card (H_j))`. -/
theorem filtration_log_card_eq_sum [Finite V] {N : ℕ}
    (V_filt : Fin (N + 1) → AddSubgroup V)
    (hV0 : V_filt 0 = ⊤) (hVN : V_filt (Fin.last N) = ⊥) (hV_anti : Antitone V_filt)
    (H : AddSubgroup V) :
    Real.log (Nat.card H : ℝ) = ∑ j : Fin N, Real.log (Nat.card (gradedSlice V_filt H j) : ℝ) := by
  rw [(filtration_card_prod V_filt hV0 hVN hV_anti H).2, Nat.cast_prod, Real.log_prod]
  intro j _
  exact Nat.cast_ne_zero.mpr (Nat.card_pos.ne')

/-- Each graded slice `H_j` has cardinality at most `|V_j / V_{j+1}|`. -/
lemma gradedSlice_card_le_layer [Finite V] {N : ℕ}
    (V_filt : Fin (N + 1) → AddSubgroup V)
    (H : AddSubgroup V) (j : Fin N) :
    Nat.card (gradedSlice V_filt H j) ≤
      Nat.card (V_filt j.castSucc ⧸ (V_filt j.succ).addSubgroupOf (V_filt j.castSucc)) := by
  let ψ : V_filt j.castSucc →+ V ⧸ V_filt j.succ :=
    (QuotientAddGroup.mk' (V_filt j.succ)).comp (V_filt j.castSucc).subtype
  have hker : ψ.ker = (V_filt j.succ).addSubgroupOf (V_filt j.castSucc) := by
    ext ⟨x, hx⟩
    change (QuotientAddGroup.mk' (V_filt j.succ) x = 0) ↔ x ∈ V_filt j.succ
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  have hsub : gradedSlice V_filt H j ≤ ψ.range := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.2⟩, rfl⟩
  have hle : Nat.card (gradedSlice V_filt H j) ≤ Nat.card ψ.range :=
    Nat.card_mono (Set.toFinite _) hsub
  have heq : Nat.card ψ.range =
      Nat.card (V_filt j.castSucc ⧸ (V_filt j.succ).addSubgroupOf (V_filt j.castSucc)) := by
    have e := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivRange ψ)
    exact (Nat.card_congr e.toEquiv).symm
  exact hle.trans_eq heq

open Classical in
/-- **Nonzero Graded-Slice Density**:
If every layer `|V_j / V_{j+1}| ≤ M_blk` (with `1 < M_blk`) and
`log |H| ≥ c * N * log M_blk`, then at least `c * N` graded slices `H_j` are nontrivial. -/
theorem filtration_nonzero_slice_density [Finite V] {N : ℕ}
    (V_filt : Fin (N + 1) → AddSubgroup V)
    (hV0 : V_filt 0 = ⊤) (hVN : V_filt (Fin.last N) = ⊥) (hV_anti : Antitone V_filt)
    (H : AddSubgroup V) (M_blk c : ℝ) (hM : 1 < M_blk)
    (h_layer : ∀ j : Fin N,
      (Nat.card (V_filt j.castSucc ⧸ (V_filt j.succ).addSubgroupOf (V_filt j.castSucc)) : ℝ) ≤ M_blk)
    (hH_card : c * (N : ℝ) * Real.log M_blk ≤ Real.log (Nat.card H : ℝ)) :
    c * (N : ℝ) ≤
      ((Finset.univ.filter fun j : Fin N => gradedSlice V_filt H j ≠ ⊥).card : ℝ) := by
  have hlogM_pos : 0 < Real.log M_blk := Real.log_pos hM
  have hsum_le :
      Real.log (Nat.card H : ℝ) ≤
        ((Finset.univ.filter fun j : Fin N => gradedSlice V_filt H j ≠ ⊥).card : ℝ) *
          Real.log M_blk := by
    rw [filtration_log_card_eq_sum V_filt hV0 hVN hV_anti H]
    calc
      ∑ j : Fin N, Real.log (Nat.card (gradedSlice V_filt H j) : ℝ)
          ≤ ∑ j : Fin N, (if gradedSlice V_filt H j ≠ ⊥ then Real.log M_blk else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hj : gradedSlice V_filt H j = ⊥
            · simp only [hj, ne_eq, not_true_eq_false, ↓reduceIte]
              have hcard1 : Nat.card (⊥ : AddSubgroup (V ⧸ V_filt j.succ)) = 1 := Nat.card_unique
              rw [hcard1]
              simp
            · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte]
              apply Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos)
              exact le_trans (Nat.cast_le.mpr (gradedSlice_card_le_layer V_filt H j)) (h_layer j)
      _ = ((Finset.univ.filter fun j : Fin N => gradedSlice V_filt H j ≠ ⊥).card : ℝ) *
            Real.log M_blk := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  exact le_of_mul_le_mul_right (hH_card.trans hsum_le) hlogM_pos

/-- **Algebraic Determination Lemma** for Theorem 1.1(iv):
If `π_{V/V_j}(x) = π_{V/V_j}(y)` and `π_{V/H}(x) = π_{V/H}(y)`, then
`π_{V/(K_j ⊔ V_{j+1})}(x) = π_{V/(K_j ⊔ V_{j+1})}(y)`. -/
lemma filtration_quotient_determines_slice_quotient {N : ℕ}
    (V_filt : Fin (N + 1) → AddSubgroup V) (H : AddSubgroup V) (j : Fin N)
    {x y : V}
    (hV : QuotientAddGroup.mk' (V_filt j.castSucc) x = QuotientAddGroup.mk' (V_filt j.castSucc) y)
    (hH : QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H y) :
    QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) x =
      QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) y := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hV hH ⊢
  exact AddSubgroup.mem_sup_left ⟨hH, hV⟩

end GradedFiltrationAlgebra

/-! ### Part 1B: Exact Subgroup KL Deficit & Theorem 1.1(iv) Shannon Chain-Rule Decomposition -/

section GradedFiltrationEntropy

variable {Ω V : Type*} [MeasurableSpace Ω] [AddCommGroup V] [Finite V]
  [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- Discrete measurable space on any quotient `V ⧸ K` of a discrete group `V`. -/
local instance instDiscreteMeasurableSpaceQuotient (K : AddSubgroup V) :
    DiscreteMeasurableSpace (V ⧸ K) :=
  ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩

omit [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- Every fiber of `QuotientAddGroup.mk' K` has cardinality `Nat.card K`. -/
lemma nat_card_quotient_preimage (K : AddSubgroup V) (c : V ⧸ K) :
    Nat.card ((QuotientAddGroup.mk' K ⁻¹' {c} : Set V)) = Nat.card K := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk'_surjective K c
  let e : K ≃ (QuotientAddGroup.mk' K ⁻¹' {QuotientAddGroup.mk' K x₀} : Set V) :=
    { toFun := fun k => ⟨x₀ + k.1, by
        simp [Set.mem_preimage, QuotientAddGroup.mk'_apply, k.2]⟩
      invFun := fun ⟨v, hv⟩ => ⟨v - x₀, by
        have hq : QuotientAddGroup.mk' K v = QuotientAddGroup.mk' K x₀ := hv
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hq
        simpa [sub_eq_add_neg, add_comm] using K.neg_mem hq⟩
      left_inv := fun k => by ext; simp
      right_inv := fun ⟨v, hv⟩ => by ext; simp }
  exact (Nat.card_congr e).symm

omit [AddCommGroup V] in
/-- Conditional entropy of `X` given `Y` is at most `log M` whenever on every positive-measure
fiber `Y = y`, `X` is a.s. supported on a set of cardinality at most `M`. -/
lemma condEntropy_le_log_card_of_fiber_card {S : Type*} [Finite S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → V} {Y : Ω → S} (hX : Measurable X) (hY : Measurable Y)
    {M : ℕ}
    (hfiber : ∀ y : S, μ (Y ⁻¹' {y}) ≠ 0 →
      ∃ A : Set V, Nat.card A ≤ M ∧ ∀ᵐ ω ∂(μ[|Y ← y]), X ω ∈ A) :
    H[X | Y ; μ] ≤ Real.log (M : ℝ) := by
  cases nonempty_fintype S
  rw [condEntropy_eq_sum_fintype _ _ _ hY]
  have hsum1 : ∑ y : S, μ.real (Y ⁻¹' {y}) = 1 := by
    rw [sum_measureReal_preimage_singleton _ fun y _ => hY (.singleton y)]
    simp
  calc
    ∑ y : S, μ.real (Y ⁻¹' {y}) * H[X | Y ← y ; μ]
        ≤ ∑ y : S, μ.real (Y ⁻¹' {y}) * Real.log (M : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hy : μ (Y ⁻¹' {y}) = 0
          · simp [Measure.real, hy]
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            obtain ⟨A, hA_card, hA_ae⟩ := hfiber y hy
            have hle1 : H[X | Y ← y ; μ] ≤ Real.log (Nat.card A : ℝ) :=
              entropy_le_log_card_of_mem_finite (Set.toFinite A) hX hA_ae
            have hA_nonempty : A.Nonempty := by
              have : IsProbabilityMeasure (μ[|Y ← y]) := cond_isProbabilityMeasure hy
              obtain ⟨ω, hω⟩ := hA_ae.exists
              exact ⟨X ω, hω⟩
            have : Nonempty A := hA_nonempty.to_subtype
            exact hle1.trans (Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hA_card))
    _ = (∑ y : S, μ.real (Y ⁻¹' {y})) * Real.log (M : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = Real.log (M : ℝ) := by rw [hsum1, one_mul]

/-- The subgroup KL / uniformity deficit `Δ(X, H) := log |H| - H[X | π_{V/H}(X) ; μ]`. -/
noncomputable def subgroupKLDeficit (X : Ω → V) (H : AddSubgroup V) (μ : Measure Ω) : ℝ :=
  Real.log (Nat.card H : ℝ) - H[X | QuotientAddGroup.mk' H ∘ X ; μ]

/-- `subgroupKLDeficit` depends only on the distribution of `X`. -/
lemma subgroupKLDeficit_eq_of_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : Ω → V} {X' : Ω' → V} (hX : Measurable X) (hX' : Measurable X')
    (h : IdentDistrib X X' μ μ') (H : AddSubgroup V) :
    subgroupKLDeficit X H μ = subgroupKLDeficit X' H μ' := by
  have hpair : IdentDistrib (⟨X, QuotientAddGroup.mk' H ∘ X⟩)
      (⟨X', QuotientAddGroup.mk' H ∘ X'⟩) μ μ' :=
    h.comp (measurable_id.prodMk .of_discrete)
  simp only [subgroupKLDeficit]
  rw [hpair.condEntropy_eq hX (Measurable.of_discrete.comp hX) hX' (Measurable.of_discrete.comp hX')]

/-- **Exact Uniform Subgroup Entropy Excess Identity**:
For any subgroup `H ≤ V`, measurable `X, U_H : Ω → V` with `X ⊥ U_H` and `U_H` uniform on `H`,
`H[X + U_H ; μ] - H[X ; μ] = log |H| - H[X | π_{V/H}(X) ; μ]`. -/
theorem entropy_add_uniform_subgroup_sub_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H : AddSubgroup V) {X U_H : Ω → V}
    (hX : Measurable X) (hU : Measurable U_H)
    (h_indep : IndepFun X U_H μ) (h_unif : IsUniform (H : Set V) U_H μ) :
    H[X + U_H ; μ] - H[X ; μ] = subgroupKLDeficit X H μ := by
  let q : V →+ V ⧸ H := QuotientAddGroup.mk' H
  have hq_meas : Measurable (q : V → V ⧸ H) := .of_discrete
  have hae_quot : (fun ω => q ((X + U_H) ω)) =ᵐ[μ] (fun ω => q (X ω)) := by
    filter_upwards [h_unif.ae_mem] with ω hω
    change QuotientAddGroup.mk' H (X ω + U_H ω) = QuotientAddGroup.mk' H (X ω)
    have h0 : QuotientAddGroup.mk' H (U_H ω) = 0 := (QuotientAddGroup.eq_zero_iff (U_H ω)).mpr hω
    rw [map_add, h0, add_zero]
  have hH_quot : H[q ∘ (X + U_H) ; μ] = H[q ∘ X ; μ] := entropy_congr hae_quot
  have hH_pair : H[⟨X + U_H, q ∘ (X + U_H)⟩ ; μ] = H[⟨X + U_H, q ∘ X⟩ ; μ] := by
    apply entropy_congr
    filter_upwards [hae_quot] with ω hω
    exact Prod.ext rfl hω
  have hcond_eq : H[X + U_H | q ∘ (X + U_H) ; μ] = H[X + U_H | q ∘ X ; μ] := by
    rw [chain_rule'' μ (hX.add hU) (hq_meas.comp (hX.add hU)),
      chain_rule'' μ (hX.add hU) (hq_meas.comp hX), hH_pair, hH_quot]
  have hcond_ge : Real.log (Nat.card H : ℝ) ≤ H[X + U_H | q ∘ X ; μ] := by
    have hH_unif : H[U_H ; μ] = Real.log (Nat.card H : ℝ) := by
      have hfin : (H : Set V).Finite := Set.toFinite _
      have hunif_fin : IsUniform hfin.toFinset U_H μ := by simpa using h_unif
      simpa [Nat.card_eq_card_finite_toFinset] using hunif_fin.entropy_eq hU
    calc
      Real.log (Nat.card H : ℝ) = H[U_H ; μ] := hH_unif.symm
      _ = H[U_H | X ; μ] := (h_indep.symm.condEntropy_eq_entropy hU hX).symm
      _ = H[X + U_H | X ; μ] := (condEntropy_add_left hU hX).symm
      _ ≤ H[X + U_H | q ∘ X ; μ] := condEntropy_comp_ge μ hX (hX.add hU) q
  have hcond_le : H[X + U_H | q ∘ X ; μ] ≤ Real.log (Nat.card H : ℝ) := by
    refine condEntropy_le_log_card_of_fiber_card (hX.add hU) (hq_meas.comp hX) ?_
    intro c _
    refine ⟨(q : V → V ⧸ H) ⁻¹' {c}, (nat_card_quotient_preimage H c).le, ?_⟩
    have hae_c : ∀ᵐ ω ∂(μ[|(q ∘ X) ← c]), q (X ω) = c := by
      rw [ae_iff, cond_apply ((hq_meas.comp hX) (.singleton c))]
      have hset : {ω | ¬q (X ω) = c} = ((q ∘ X) ⁻¹' {c})ᶜ := by ext ω; simp
      rw [hset, Set.inter_compl_self, measure_empty, mul_zero]
    have hae_U : ∀ᵐ ω ∂(μ[|(q ∘ X) ← c]), U_H ω ∈ H :=
      cond_absolutelyContinuous h_unif.ae_mem
    filter_upwards [hae_c, hae_U] with ω hωc hωU
    change QuotientAddGroup.mk' H (X ω + U_H ω) = c
    have h0 : QuotientAddGroup.mk' H (U_H ω) = 0 := (QuotientAddGroup.eq_zero_iff (U_H ω)).mpr hωU
    rw [map_add, h0, add_zero]
    exact hωc
  have hcond_val : H[X + U_H | q ∘ (X + U_H) ; μ] = Real.log (Nat.card H : ℝ) :=
    hcond_eq.trans (le_antisymm hcond_le hcond_ge)
  have h1 := condEntropy_comp_self (μ := μ) (hX.add hU) hq_meas
  have h2 := condEntropy_comp_self (μ := μ) hX hq_meas
  rw [subgroupKLDeficit]
  linarith [h1, h2, hH_quot, hcond_val]

/-- Conditioning monotonicity across the algebraic determination lemma:
`H[X_{≤ j} | ⟨X_{< j}, π_{V/H}(X)⟩] ≤ H[X_{≤ j} | ⟨π_{V/(K_j ⊔ V_{j+1})}(X), X_{< j}⟩]`. -/
lemma filtration_condEntropy_le_slice_quotient {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (V_filt : Fin (N + 1) → AddSubgroup V) (H : AddSubgroup V) (j : Fin N)
    {X : Ω → V} (hX : Measurable X) :
    H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
        ⟨QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X, QuotientAddGroup.mk' H ∘ X⟩ ; μ] ≤
      H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
        ⟨QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ X,
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ ; μ] := by
  classical
  let g : (V ⧸ V_filt j.castSucc) × (V ⧸ H) →
      (V ⧸ (filtInter V_filt H j.castSucc ⊔ V_filt j.succ)) × (V ⧸ V_filt j.castSucc) :=
    fun p =>
      if h : ∃ x : V, QuotientAddGroup.mk' (V_filt j.castSucc) x = p.1 ∧
          QuotientAddGroup.mk' H x = p.2 then
        (QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) (Classical.choose h),
          p.1)
      else (0, p.1)
  have hg_comp :
      g ∘ ⟨QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X, QuotientAddGroup.mk' H ∘ X⟩ =
        ⟨QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ X,
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ := by
    funext ω
    simp only [Function.comp_apply, g]
    have hex : ∃ x : V, QuotientAddGroup.mk' (V_filt j.castSucc) x =
        QuotientAddGroup.mk' (V_filt j.castSucc) (X ω) ∧
        QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H (X ω) := ⟨X ω, rfl, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    exact Prod.ext
      (filtration_quotient_determines_slice_quotient V_filt H j hspec.1 hspec.2) rfl
  rw [← hg_comp]
  exact condEntropy_comp_ge μ ((Measurable.of_discrete.comp hX).prodMk (Measurable.of_discrete.comp hX))
    (Measurable.of_discrete.comp hX) g

/-- Exact telescoping of conditional entropy across a descending filtration:
`∑ j : Fin N, H[X_{≤ j} | ⟨X_{< j}, W⟩ ; μ] = H[X | W ; μ]`. -/
lemma condEntropy_filtration_telescope {T : Type*} [Finite T]
    [MeasurableSpace T] [DiscreteMeasurableSpace T]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (V_filt : Fin (N + 1) → AddSubgroup V)
    (hV0 : V_filt 0 = ⊤) (hVN : V_filt (Fin.last N) = ⊥) (hV_anti : Antitone V_filt)
    {X : Ω → V} {W : Ω → T} (hX : Measurable X) (hW : Measurable W) :
    ∑ j : Fin N,
      H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
        ⟨QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X, W⟩ ; μ] =
      H[X | W ; μ] := by
  have hstep : ∀ j : Fin N,
      H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
        ⟨QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X, W⟩ ; μ] =
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X | W ; μ] -
          H[QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X | W ; μ] := by
    intro j
    let proj : (V ⧸ V_filt j.succ) →+ (V ⧸ V_filt j.castSucc) :=
      QuotientAddGroup.map (V_filt j.succ) (V_filt j.castSucc) (AddMonoidHom.id V)
        (by simpa using hV_anti (Fin.castSucc_le_succ j))
    have hproj_comp : proj ∘ (QuotientAddGroup.mk' (V_filt j.succ) ∘ X) =
        QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X := by
      funext ω
      rfl
    have hpair :
        H[⟨QuotientAddGroup.mk' (V_filt j.succ) ∘ X,
            QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ | W ; μ] =
          H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X | W ; μ] := by
      rw [← hproj_comp]
      exact condEntropy_comp_of_injective μ (Measurable.of_discrete.comp hX)
        (fun z => (z, proj z)) (fun _ _ h => (Prod.mk.inj h).1)
    have hcr := cond_chain_rule μ (Measurable.of_discrete.comp hX)
      (Measurable.of_discrete.comp hX) hW
      (X := QuotientAddGroup.mk' (V_filt j.succ) ∘ X)
      (Y := QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X) (Z := W)
    linarith [hpair, hcr]
  simp_rw [hstep]
  let f : Fin (N + 1) → ℝ := fun i => H[QuotientAddGroup.mk' (V_filt i) ∘ X | W ; μ]
  have htelesc : ∀ k : ℕ, (hk : k ≤ N) →
      ∑ j : Fin k, (f ⟨j.1 + 1, lt_of_lt_of_le (Nat.succ_lt_succ j.2) (Nat.succ_le_succ hk)⟩ -
        f ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_succ_of_le hk)⟩) =
        f ⟨k, Nat.lt_succ_of_le hk⟩ - f ⟨0, Nat.zero_lt_succ N⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      ring
  have hlast_eq : f (Fin.last N) = H[X | W ; μ] := by
    have hinj : Function.Injective (QuotientAddGroup.mk' (V_filt (Fin.last N))) := by
      intro a b hab
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, hVN,
        AddSubgroup.mem_bot, neg_add_eq_zero] at hab
      exact hab
    exact condEntropy_comp_of_injective μ hX _ hinj
  have h0_eq : f 0 = 0 := by
    have hconst : QuotientAddGroup.mk' (V_filt 0) ∘ X = fun _ => (0 : V ⧸ V_filt 0) := by
      funext ω
      simp only [Function.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        hV0, AddSubgroup.mem_top]
    change H[QuotientAddGroup.mk' (V_filt 0) ∘ X | W ; μ] = 0
    rw [hconst, condEntropy_def]
    simp [entropy_const]
  change ∑ j : Fin N, (f j.succ - f j.castSucc) = H[X | W ; μ]
  have hN := htelesc N le_rfl
  change ∑ j : Fin N, (f j.succ - f j.castSucc) = f (Fin.last N) - f 0 at hN
  rw [hN, hlast_eq, h0_eq, sub_zero]

/-- Each summand in Theorem 1.1(iv) is nonnegative:
`H[X_{≤ j} | ⟨π_{V/(K_j ⊔ V_{j+1})}(X), X_{< j}⟩ ; μ] ≤ log |H_j|`. -/
lemma gradedSlice_condEntropy_le_log_card {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (V_filt : Fin (N + 1) → AddSubgroup V) (H : AddSubgroup V) (j : Fin N)
    {X : Ω → V} (hX : Measurable X) :
    H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
        ⟨QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ X,
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ ; μ] ≤
      Real.log (Nat.card (gradedSlice V_filt H j) : ℝ) := by
  let Y := (⟨QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ X,
    QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ :
      Ω → (V ⧸ (filtInter V_filt H j.castSucc ⊔ V_filt j.succ)) × (V ⧸ V_filt j.castSucc))
  have hY : Measurable Y := (Measurable.of_discrete.comp hX).prodMk (Measurable.of_discrete.comp hX)
  cases nonempty_fintype ((V ⧸ (filtInter V_filt H j.castSucc ⊔ V_filt j.succ)) × (V ⧸ V_filt j.castSucc))
  rw [condEntropy_eq_sum_fintype _ _ _ hY]
  have hsum1 : ∑ y, μ.real (Y ⁻¹' {y}) = 1 := by
    rw [sum_measureReal_preimage_singleton _ fun y _ => hY (.singleton y)]
    simp
  calc
    ∑ y, μ.real (Y ⁻¹' {y}) * H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X | Y ← y ; μ]
        ≤ ∑ y, μ.real (Y ⁻¹' {y}) * Real.log (Nat.card (gradedSlice V_filt H j) : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hy : μ (Y ⁻¹' {y}) = 0
          · simp [Measure.real, hy]
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have : IsProbabilityMeasure (μ[|Y ← y]) := cond_isProbabilityMeasure hy
            have hne : (Y ⁻¹' {y}).Nonempty := MeasureTheory.nonempty_of_measure_ne_zero hy
            obtain ⟨ω₀, hω₀⟩ := hne
            let z₀ : V ⧸ V_filt j.succ := QuotientAddGroup.mk' (V_filt j.succ) (X ω₀)
            let A : Set (V ⧸ V_filt j.succ) := (fun h => z₀ + h) '' (gradedSlice V_filt H j : Set (V ⧸ V_filt j.succ))
            have hA_card : Nat.card A = Nat.card (gradedSlice V_filt H j) := by
              let e : gradedSlice V_filt H j ≃ A :=
                { toFun := fun h => ⟨z₀ + h.1, ⟨h.1, h.2, rfl⟩⟩
                  invFun := fun a => ⟨a.1 - z₀, by
                    rcases a.2 with ⟨h, hh, hEq⟩
                    simpa [← hEq] using hh⟩
                  left_inv := fun h => by ext; simp
                  right_inv := fun a => by ext; simp }
              exact (Nat.card_congr e).symm
            have hA_ae : ∀ᵐ ω ∂(μ[|Y ← y]), QuotientAddGroup.mk' (V_filt j.succ) (X ω) ∈ A := by
              have hae_y : ∀ᵐ ω ∂(μ[|Y ← y]), Y ω = y := by
                rw [ae_iff, cond_apply (hY (.singleton y))]
                have hset : {ω | ¬Y ω = y} = (Y ⁻¹' {y})ᶜ := by ext ω; simp
                rw [hset, Set.inter_compl_self, measure_empty, mul_zero]
              filter_upwards [hae_y] with ω hω
              have hq : QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) (X ω) =
                  QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) (X ω₀) := by
                have h1 := congrArg Prod.fst hω
                have h2 := congrArg Prod.fst hω₀
                exact h1.trans h2.symm
              rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hq
              obtain ⟨k, hk, v, hv, hkv⟩ := AddSubgroup.mem_sup.mp hq
              refine ⟨QuotientAddGroup.mk' (V_filt j.succ) (-k),
                ⟨-k, (filtInter V_filt H j.castSucc).neg_mem hk, rfl⟩, ?_⟩
              dsimp [z₀]
              rw [← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
              have hdiff : -(X ω₀ + -k) + X ω = -v := by
                have h2 : X ω₀ = X ω + k + v := by
                  calc
                    X ω₀ = X ω + (-X ω + X ω₀) := by abel
                    _ = X ω + (k + v) := by rw [← hkv]
                    _ = X ω + k + v := by abel
                rw [h2]
                abel
              rw [hdiff]
              exact (V_filt j.succ).neg_mem hv
            have hle := entropy_le_log_card_of_mem_finite (Set.toFinite A)
              (Measurable.of_discrete.comp hX) hA_ae
            simpa [hA_card] using hle
    _ = (∑ y, μ.real (Y ⁻¹' {y})) * Real.log (Nat.card (gradedSlice V_filt H j) : ℝ) :=
          (Finset.sum_mul _ _ _).symm
    _ = Real.log (Nat.card (gradedSlice V_filt H j) : ℝ) := by rw [hsum1, one_mul]

/-- **Theorem 1.1(iv) — Exact Zero-Loss Graded-Filtration Decomposition** (conditional-entropy form):
For any descending filtration `V = V_0 ≥ V_1 ≥ ... ≥ V_N = ⊥`, any subgroup `H ≤ V`, and any
measurable `V`-valued random variable `X`,
`∑ j : Fin N, (log |H_j| - H[X_{≤ j} | π_{V/(K_j ⊔ V_{j+1})}(X), X_{< j}]) ≤ log |H| - H[X | π_{V/H}(X)]`. -/
theorem theorem1_1_iv_graded_filtration_decomposition {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (V_filt : Fin (N + 1) → AddSubgroup V)
    (hV0 : V_filt 0 = ⊤) (hVN : V_filt (Fin.last N) = ⊥) (hV_anti : Antitone V_filt)
    (H : AddSubgroup V) {X : Ω → V} (hX : Measurable X) :
    ∑ j : Fin N,
      (Real.log (Nat.card (gradedSlice V_filt H j) : ℝ) -
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
          ⟨QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ X,
            QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ ; μ]) ≤
      Real.log (Nat.card H : ℝ) - H[X | QuotientAddGroup.mk' H ∘ X ; μ] := by
  rw [Finset.sum_sub_distrib,
    ← filtration_log_card_eq_sum V_filt hV0 hVN hV_anti H,
    ← condEntropy_filtration_telescope V_filt hV0 hVN hV_anti hX (Measurable.of_discrete.comp hX)]
  gcongr with j _
  exact filtration_condEntropy_le_slice_quotient V_filt H j hX

/-- **Theorem 1.1(iv) — Uniform-Noise Form**:
Connects the RHS of `theorem1_1_iv_graded_filtration_decomposition` directly to
`H[X + U_H ; μ] - H[X ; μ]`. -/
theorem theorem1_1_iv_graded_filtration_decomposition_uniform
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (V_filt : Fin (N + 1) → AddSubgroup V)
    (hV0 : V_filt 0 = ⊤) (hVN : V_filt (Fin.last N) = ⊥) (hV_anti : Antitone V_filt)
    (H : AddSubgroup V) {X U_H : Ω → V}
    (hX : Measurable X) (hU : Measurable U_H)
    (h_indep : IndepFun X U_H μ) (h_unif : IsUniform (H : Set V) U_H μ) :
    ∑ j : Fin N,
      (Real.log (Nat.card (gradedSlice V_filt H j) : ℝ) -
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
          ⟨QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ X,
            QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ ; μ]) ≤
      H[X + U_H ; μ] - H[X ; μ] := by
  rw [entropy_add_uniform_subgroup_sub_eq H hX hU h_indep h_unif]
  exact theorem1_1_iv_graded_filtration_decomposition V_filt hV0 hVN hV_anti H hX

end GradedFiltrationEntropy

/-! ### Part 2: KL Data Processing `λ`-Propagation & Subspace-Sum Subadditivity (Step C) -/

section KLPropagationAndKVM

variable {Ω V : Type*} [MeasurableSpace Ω] [AddCommGroup V] [Finite V]
  [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- Discrete measurable space on any quotient `V ⧸ K` of a discrete group `V`. -/
local instance instDiscreteMeasurableSpaceQuotientKL (K : AddSubgroup V) :
    DiscreteMeasurableSpace (V ⧸ K) :=
  ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩

omit [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- Translation invariance of a uniform random variable on a subgroup `H`:
for any `h ∈ H`, `U + h` is also uniform on `H`. -/
lemma isUniform_subgroup_add_const {μ : Measure Ω} (H : AddSubgroup V) {U : Ω → V}
    (hU : IsUniform (H : Set V) U μ) {h : V} (hh : h ∈ H) :
    IsUniform (H : Set V) (fun ω => U ω + h) μ where
  eq_of_mem x hx y hy := by
    have hpre : ∀ z : V, (fun ω => U ω + h) ⁻¹' {z} = U ⁻¹' {z - h} := by
      intro z
      ext ω
      simp [eq_sub_iff_add_eq]
    rw [hpre x, hpre y]
    exact hU.eq_of_mem (H.sub_mem hx hh) (H.sub_mem hy hh)
  measure_preimage_compl := by
    have hpre : (fun ω => U ω + h) ⁻¹' (H : Set V)ᶜ = U ⁻¹' (H : Set V)ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe]
      exact not_congr ⟨fun hu => by simpa using H.sub_mem hu hh, fun hu => H.add_mem hu hh⟩
    rw [hpre]
    exact hU.measure_preimage_compl

/-- Independent sums of identically distributed pairs are identically distributed. -/
lemma identDistrib_add_of_indepFun {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X₁ Y₁ : Ω₁ → V} {X₂ Y₂ : Ω₂ → V}
    (hX₁ : Measurable X₁) (hY₁ : Measurable Y₁) (hX₂ : Measurable X₂) (hY₂ : Measurable Y₂)
    (h_indep₁ : IndepFun X₁ Y₁ μ₁) (h_indep₂ : IndepFun X₂ Y₂ μ₂)
    (hX : IdentDistrib X₁ X₂ μ₁ μ₂) (hY : IdentDistrib Y₁ Y₂ μ₁ μ₂) :
    IdentDistrib (X₁ + Y₁) (X₂ + Y₂) μ₁ μ₂ := by
  have hpair : IdentDistrib (⟨X₁, Y₁⟩) (⟨X₂, Y₂⟩) μ₁ μ₂ := by
    refine ⟨(hX₁.prodMk hY₁).aemeasurable, (hX₂.prodMk hY₂).aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hY₁.aemeasurable).mp h_indep₁,
      (indepFun_iff_map_prod_eq_prod_map_map hX₂.aemeasurable hY₂.aemeasurable).mp h_indep₂,
      hX.map_eq, hY.map_eq]
  exact hpair.comp (.of_discrete (f := fun p : V × V => p.1 + p.2))

/-- The sum of independent uniform random variables on subgroups `H₁` and `H₂` is uniform on
the subgroup sum `H₁ ⊔ H₂`. -/
lemma isUniform_add_subgroup_sup {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H₁ H₂ : AddSubgroup V) {U₁ U₂ : Ω → V}
    (hU₁ : Measurable U₁) (hU₂ : Measurable U₂)
    (h_indep : IndepFun U₁ U₂ μ)
    (hunif₁ : IsUniform (H₁ : Set V) U₁ μ) (hunif₂ : IsUniform (H₂ : Set V) U₂ μ) :
    IsUniform ((H₁ ⊔ H₂ : AddSubgroup V) : Set V) (U₁ + U₂) μ := by
  have h_eq_zero : ∀ x ∈ (H₁ ⊔ H₂ : AddSubgroup V),
      μ ((U₁ + U₂) ⁻¹' {x}) = μ ((U₁ + U₂) ⁻¹' {0}) := by
    intro x hx
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := AddSubgroup.mem_sup.mp hx
    have hid₁ : IdentDistrib (fun ω => U₁ ω + h₁) U₁ μ μ :=
      IdentDistrib.of_isUniform (hU₁.add measurable_const) hU₁
        (isUniform_subgroup_add_const H₁ hunif₁ hh₁) hunif₁
    have hid₂ : IdentDistrib (fun ω => U₂ ω + h₂) U₂ μ μ :=
      IdentDistrib.of_isUniform (hU₂.add measurable_const) hU₂
        (isUniform_subgroup_add_const H₂ hunif₂ hh₂) hunif₂
    have hind' : IndepFun (fun ω => U₁ ω + h₁) (fun ω => U₂ ω + h₂) μ :=
      h_indep.comp (φ := fun v => v + h₁) (ψ := fun v => v + h₂) .of_discrete .of_discrete
    have hsum := identDistrib_add_of_indepFun
      (hU₁.add measurable_const) (hU₂.add measurable_const) hU₁ hU₂ hind' h_indep hid₁ hid₂
    have hmeas_eq := hsum.measure_mem_eq (MeasurableSet.singleton (h₁ + h₂))
    have hpre : ((U₁ + fun _ => h₁) + (U₂ + fun _ => h₂)) ⁻¹' {h₁ + h₂} =
        (U₁ + U₂) ⁻¹' {0} := by
      ext ω
      simp only [Set.mem_preimage, Pi.add_apply, Set.mem_singleton_iff]
      constructor
      · intro h
        have h1 : (U₁ ω + U₂ ω) + (h₁ + h₂) = 0 + (h₁ + h₂) := by
          calc
            (U₁ ω + U₂ ω) + (h₁ + h₂) = (U₁ ω + h₁) + (U₂ ω + h₂) := by abel
            _ = h₁ + h₂ := h
            _ = 0 + (h₁ + h₂) := by abel
        exact add_right_cancel h1
      · intro h
        calc
          (U₁ ω + h₁) + (U₂ ω + h₂) = (U₁ ω + U₂ ω) + (h₁ + h₂) := by abel
          _ = 0 + (h₁ + h₂) := by rw [h]
          _ = h₁ + h₂ := zero_add _
    rw [hpre] at hmeas_eq
    exact hmeas_eq.symm
  refine ⟨fun x hx y hy => (h_eq_zero x hx).trans (h_eq_zero y hy).symm, ?_⟩
  have hae : ∀ᵐ ω ∂μ, (U₁ + U₂) ω ∈ (H₁ ⊔ H₂ : AddSubgroup V) := by
    filter_upwards [hunif₁.ae_mem, hunif₂.ae_mem] with ω h₁ h₂
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left h₁) (AddSubgroup.mem_sup_right h₂)
  exact hae

omit [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- Cardinality factorization for a homomorphism restricted to a subgroup:
`Nat.card H = Nat.card (H.map f) * Nat.card (H ⊓ f.ker : AddSubgroup V)`. -/
lemma nat_card_subgroup_eq_map_mul_inf_ker (f : V →+ V) (H : AddSubgroup V) :
    Nat.card H = Nat.card (H.map f) * Nat.card (H ⊓ f.ker : AddSubgroup V) := by
  let φ : H →+ V := f.comp H.subtype
  have hker : φ.ker = (H ⊓ f.ker).addSubgroupOf H := by
    ext ⟨x, hx⟩
    change f x = 0 ↔ x ∈ H ⊓ f.ker
    exact ⟨fun hfx => ⟨hx, hfx⟩, fun h => h.2⟩
  have hrange : φ.range = H.map f := by
    ext y
    change (∃ a : H, f a.1 = y) ↔ ∃ x ∈ H, f x = y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  rw [hlag]
  congr 1
  · exact Nat.card_congr
      ((QuotientAddGroup.quotientKerEquivRange φ).trans (AddEquiv.addSubgroupCongr hrange)).toEquiv
  · rw [hker]
    exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (inf_le_left : H ⊓ f.ker ≤ H)).toEquiv

/-- **Homomorphism Pushforward Contraction** for `subgroupKLDeficit` (no injectivity assumed!):
`Δ(f ∘ Z, H.map f) ≤ Δ(Z, H)`. -/
lemma subgroupKLDeficit_hom_pushforward_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : V →+ V) (H : AddSubgroup V) {Z : Ω → V} (hZ : Measurable Z) :
    subgroupKLDeficit (f ∘ Z) (H.map f) μ ≤ subgroupKLDeficit Z H μ := by
  let qH : V →+ V ⧸ H := QuotientAddGroup.mk' H
  let qfH : V →+ V ⧸ H.map f := QuotientAddGroup.mk' (H.map f)
  have hfZ : Measurable (f ∘ Z) := Measurable.of_discrete.comp hZ
  have hqHZ : Measurable (qH ∘ Z) := Measurable.of_discrete.comp hZ
  have hchain : H[Z | qH ∘ Z ; μ] =
      H[f ∘ Z | qH ∘ Z ; μ] + H[Z | ⟨f ∘ Z, qH ∘ Z⟩ ; μ] := by
    have hpair : H[⟨Z, f ∘ Z⟩ | qH ∘ Z ; μ] = H[Z | qH ∘ Z ; μ] :=
      condEntropy_comp_of_injective μ hZ (fun v => (v, f v)) (fun _ _ h => (Prod.mk.inj h).1)
    rw [← hpair]
    exact cond_chain_rule μ hZ hfZ hqHZ
  have hcomp_ge : H[f ∘ Z | qH ∘ Z ; μ] ≤ H[f ∘ Z | qfH ∘ (f ∘ Z) ; μ] := by
    let qmap : (V ⧸ H) →+ (V ⧸ H.map f) :=
      QuotientAddGroup.map H (H.map f) f (AddSubgroup.le_comap_map f H)
    have hcomp : qmap ∘ (qH ∘ Z) = qfH ∘ (f ∘ Z) := by
      funext ω
      rfl
    rw [← hcomp]
    exact condEntropy_comp_ge μ hqHZ hfZ qmap
  have hfiber_le : H[Z | ⟨f ∘ Z, qH ∘ Z⟩ ; μ] ≤
      Real.log (Nat.card (H ⊓ f.ker : AddSubgroup V) : ℝ) := by
    refine condEntropy_le_log_card_of_fiber_card hZ (hfZ.prodMk hqHZ) ?_
    intro yc hyc
    have hne : ((⟨f ∘ Z, qH ∘ Z⟩ : Ω → V × (V ⧸ H)) ⁻¹' {yc}).Nonempty :=
      MeasureTheory.nonempty_of_measure_ne_zero hyc
    obtain ⟨ω₀, hω₀⟩ := hne
    let A : Set V := (fun k => Z ω₀ + k) '' (H ⊓ f.ker : Set V)
    have hA_card : Nat.card A = Nat.card (H ⊓ f.ker : AddSubgroup V) := by
      let e : (H ⊓ f.ker : AddSubgroup V) ≃ A :=
        { toFun := fun k => ⟨Z ω₀ + k.1, ⟨k.1, k.2, rfl⟩⟩
          invFun := fun a => ⟨a.1 - Z ω₀, by
            rcases a.2 with ⟨k, hk, hEq⟩
            simpa [← hEq] using hk⟩
          left_inv := fun k => by ext; simp
          right_inv := fun a => by ext; simp }
      exact (Nat.card_congr e).symm
    refine ⟨A, hA_card.le, ?_⟩
    have hae_yc : ∀ᵐ ω ∂(μ[|⟨f ∘ Z, qH ∘ Z⟩ ← yc]), (f (Z ω), qH (Z ω)) = yc := by
      rw [ae_iff, cond_apply ((hfZ.prodMk hqHZ) (.singleton yc))]
      have hset : {ω | ¬(f (Z ω), qH (Z ω)) = yc} = ((⟨f ∘ Z, qH ∘ Z⟩) ⁻¹' {yc})ᶜ := by
        ext ω; simp
      rw [hset, Set.inter_compl_self, measure_empty, mul_zero]
    filter_upwards [hae_yc] with ω hω
    have hω₀' : (f (Z ω₀), qH (Z ω₀)) = yc := hω₀
    have hf_eq : f (Z ω) = f (Z ω₀) := (congrArg Prod.fst hω).trans (congrArg Prod.fst hω₀').symm
    have hq_eq : qH (Z ω) = qH (Z ω₀) := (congrArg Prod.snd hω).trans (congrArg Prod.snd hω₀').symm
    have hmemH : Z ω - Z ω₀ ∈ H := by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hq_eq
      simpa [sub_eq_add_neg, add_comm] using H.neg_mem hq_eq
    have hmemker : Z ω - Z ω₀ ∈ f.ker := by
      simp [AddMonoidHom.mem_ker, map_sub, hf_eq]
    exact ⟨Z ω - Z ω₀, ⟨hmemH, hmemker⟩, add_sub_cancel _ _⟩
  have hlog_card : Real.log (Nat.card H : ℝ) =
      Real.log (Nat.card (H.map f) : ℝ) + Real.log (Nat.card (H ⊓ f.ker : AddSubgroup V) : ℝ) := by
    rw [nat_card_subgroup_eq_map_mul_inf_ker f H, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  simp only [subgroupKLDeficit]
  linarith [hchain, hcomp_ge, hfiber_le, hlog_card]

/-- Independent convolution contraction for `subgroupKLDeficit` via KVM (`kvm_ineq_I`):
for `A ⊥ X` and any subgroup `K ≤ V`, `Δ(A + X, K) ≤ Δ(X, K)`. -/
lemma subgroupKLDeficit_add_indep_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (K : AddSubgroup V) {A X : Ω → V}
    (hA : Measurable A) (hX : Measurable X) (h_indep : IndepFun A X μ) :
    subgroupKLDeficit (A + X) K μ ≤ subgroupKLDeficit X K μ := by
  have hK_fin : (K : Set V).Finite := Set.toFinite _
  have hK_ne : hK_fin.toFinset.Nonempty := ⟨0, hK_fin.mem_toFinset.mpr K.zero_mem⟩
  obtain ⟨ΩU, mΩU, U, μU, hμU, hU_meas, hU_unif_fin, _, _⟩ := exists_isUniform hK_fin.toFinset hK_ne
  have hU_unif : IsUniform (K : Set V) U μU := by simpa using hU_unif_fin
  obtain ⟨Ω', mΩ', μ', X', A', U', hμ', hind3, hX', hA', hU', hidX, hidA, hidU, _, _, _⟩ :=
    independent_copies3_nondep_finiteRange hX hA hU_meas μ μ μU
  have hU'_unif : IsUniform (K : Set V) U' μ' :=
    hU_unif.of_identDistrib hidU.symm .of_discrete
  have hAX'_indep : IndepFun A' X' μ' := hind3.indepFun (show (1 : Fin 3) ≠ 0 by decide)
  have hAX_id : IdentDistrib (A' + X') (A + X) μ' μ :=
    identDistrib_add_of_indepFun hA' hX' hA hX hAX'_indep h_indep hidA hidX
  have hXU'_indep : IndepFun X' U' μ' := hind3.indepFun (show (0 : Fin 3) ≠ 2 by decide)
  have hAXU'_indep : IndepFun (A' + X') U' μ' := by
    have h01_2 : IndepFun (X' + A') U' μ' := by
      have htmp := hind3.indepFun_add_left (fun i => by fin_cases i <;> assumption)
        (0 : Fin 3) 1 2 (by decide) (by decide)
      simpa using htmp
    simpa [add_comm] using h01_2
  rw [← subgroupKLDeficit_eq_of_identDistrib (hA'.add hX') (hA.add hX) hAX_id K,
    ← subgroupKLDeficit_eq_of_identDistrib hX' hX hidX K,
    ← entropy_add_uniform_subgroup_sub_eq K (hA'.add hX') hU' hAXU'_indep hU'_unif,
    ← entropy_add_uniform_subgroup_sub_eq K hX' hU' hXU'_indep hU'_unif]
  have hkvm := kvm_ineq_I (i₀ := (0 : Fin 3)) (s := ({1, 2} : Finset (Fin 3)))
    (by decide) (Y := ![X', A', U']) (fun i => by fin_cases i <;> assumption) hind3
  have hsum_s : (∑ i ∈ ({1, 2} : Finset (Fin 3)), (![X', A', U'] i)) = A' + U' := by
    rw [Finset.sum_pair (by decide)]
    rfl
  have hsum_rhs :
      ∑ i ∈ ({1, 2} : Finset (Fin 3)),
        (H[![X', A', U'] 0 + ![X', A', U'] i ; μ'] - H[![X', A', U'] 0 ; μ']) =
        (H[X' + A' ; μ'] - H[X' ; μ']) + (H[X' + U' ; μ'] - H[X' ; μ']) := by
    rw [Finset.sum_pair (by decide)]
    rfl
  rw [hsum_s, hsum_rhs] at hkvm
  have hcomm1 : X' + (A' + U') = A' + X' + U' := by
    funext ω
    simp [Pi.add_apply, add_left_comm, add_assoc]
  have hcomm2 : X' + A' = A' + X' := by funext ω; simp [add_comm]
  change H[X' + (A' + U') ; μ'] - H[X' ; μ'] ≤
    (H[X' + A' ; μ'] - H[X' ; μ']) + (H[X' + U' ; μ'] - H[X' ; μ']) at hkvm
  rw [hcomm1, hcomm2] at hkvm
  linarith

/-- **Theorem 1.3 Step C / Lemma 4.1 (KL Data Processing Pushforward & Convolution)**:
For ANY additive group homomorphism `f : V →+ V` (not assumed injective), ANY subgroup `H ≤ V`,
and random variables `Z, A, U_H, U_{f(H)}` with `A ⊥ Z`, `Z ⊥ U_H`, `(A + f ∘ Z) ⊥ U_{f(H)}`,
`U_H` uniform on `H`, and `U_{f(H)}` uniform on `H.map f`,
`H[A + f(Z) + U_{f(H)}] - H[A + f(Z)] ≤ H[Z + U_H] - H[Z]`. -/
theorem kl_hom_pushforward_uniform_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : V →+ V) (H : AddSubgroup V) {Z A U_H U_fH : Ω → V}
    (hZ : Measurable Z) (hA : Measurable A) (hUH : Measurable U_H) (hUfH : Measurable U_fH)
    (h_indep_AZ : IndepFun A Z μ)
    (h_indep_ZU : IndepFun Z U_H μ)
    (h_indep_AfZ_UfH : IndepFun (A + f ∘ Z) U_fH μ)
    (h_unif_H : IsUniform (H : Set V) U_H μ)
    (h_unif_fH : IsUniform ((H.map f : AddSubgroup V) : Set V) U_fH μ) :
    H[A + f ∘ Z + U_fH ; μ] - H[A + f ∘ Z ; μ] ≤ H[Z + U_H ; μ] - H[Z ; μ] := by
  rw [entropy_add_uniform_subgroup_sub_eq (H.map f) (hA.add (Measurable.of_discrete.comp hZ)) hUfH
      h_indep_AfZ_UfH h_unif_fH,
    entropy_add_uniform_subgroup_sub_eq H hZ hUH h_indep_ZU h_unif_H]
  exact (subgroupKLDeficit_add_indep_le (H.map f) hA (Measurable.of_discrete.comp hZ)
      (h_indep_AZ.comp measurable_id .of_discrete)).trans
    (subgroupKLDeficit_hom_pushforward_le f H hZ)

/-- Subspace-sum subadditivity for `subgroupKLDeficit` via KVM (`kvm_ineq_I`) and
`U_{H₁} + U_{H₂} \stackrel{d}{=} U_{H₁ ⊔ H₂}`:
`Δ(Z, H₁ ⊔ H₂) ≤ Δ(Z, H₁) + Δ(Z, H₂)`. -/
lemma subgroupKLDeficit_sup_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H₁ H₂ : AddSubgroup V) {Z : Ω → V} (hZ : Measurable Z) :
    subgroupKLDeficit Z (H₁ ⊔ H₂) μ ≤
      subgroupKLDeficit Z H₁ μ + subgroupKLDeficit Z H₂ μ := by
  have h1_fin : (H₁ : Set V).Finite := Set.toFinite _
  have h2_fin : (H₂ : Set V).Finite := Set.toFinite _
  obtain ⟨Ω₁, mΩ₁, U₁, μ₁, hμ₁, hU₁, hunif₁_fin, _, _⟩ :=
    exists_isUniform h1_fin.toFinset ⟨0, h1_fin.mem_toFinset.mpr H₁.zero_mem⟩
  obtain ⟨Ω₂, mΩ₂, U₂, μ₂, hμ₂, hU₂, hunif₂_fin, _, _⟩ :=
    exists_isUniform h2_fin.toFinset ⟨0, h2_fin.mem_toFinset.mpr H₂.zero_mem⟩
  have hunif₁ : IsUniform (H₁ : Set V) U₁ μ₁ := by simpa using hunif₁_fin
  have hunif₂ : IsUniform (H₂ : Set V) U₂ μ₂ := by simpa using hunif₂_fin
  obtain ⟨Ω', mΩ', μ', Z', U₁', U₂', hμ', hind3, hZ', hU₁', hU₂', hidZ, hidU₁, hidU₂, _, _, _⟩ :=
    independent_copies3_nondep_finiteRange hZ hU₁ hU₂ μ μ₁ μ₂
  have hunif₁' : IsUniform (H₁ : Set V) U₁' μ' :=
    hunif₁.of_identDistrib hidU₁.symm .of_discrete
  have hunif₂' : IsUniform (H₂ : Set V) U₂' μ' :=
    hunif₂.of_identDistrib hidU₂.symm .of_discrete
  have hU₁U₂_indep : IndepFun U₁' U₂' μ' := hind3.indepFun (show (1 : Fin 3) ≠ 2 by decide)
  have hunif₁₂' : IsUniform ((H₁ ⊔ H₂ : AddSubgroup V) : Set V) (U₁' + U₂') μ' :=
    isUniform_add_subgroup_sup H₁ H₂ hU₁' hU₂' hU₁U₂_indep hunif₁' hunif₂'
  have hZU₁_indep : IndepFun Z' U₁' μ' := hind3.indepFun (show (0 : Fin 3) ≠ 1 by decide)
  have hZU₂_indep : IndepFun Z' U₂' μ' := hind3.indepFun (show (0 : Fin 3) ≠ 2 by decide)
  have hZU₁₂_indep : IndepFun Z' (U₁' + U₂') μ' := by
    have htmp := hind3.indepFun_add_right (fun i => by fin_cases i <;> assumption)
      (0 : Fin 3) 1 2 (by decide) (by decide)
    simpa using htmp
  rw [← subgroupKLDeficit_eq_of_identDistrib hZ' hZ hidZ (H₁ ⊔ H₂),
    ← subgroupKLDeficit_eq_of_identDistrib hZ' hZ hidZ H₁,
    ← subgroupKLDeficit_eq_of_identDistrib hZ' hZ hidZ H₂,
    ← entropy_add_uniform_subgroup_sub_eq (H₁ ⊔ H₂) hZ' (hU₁'.add hU₂') hZU₁₂_indep hunif₁₂',
    ← entropy_add_uniform_subgroup_sub_eq H₁ hZ' hU₁' hZU₁_indep hunif₁',
    ← entropy_add_uniform_subgroup_sub_eq H₂ hZ' hU₂' hZU₂_indep hunif₂']
  have hkvm := kvm_ineq_I (i₀ := (0 : Fin 3)) (s := ({1, 2} : Finset (Fin 3)))
    (by decide) (Y := ![Z', U₁', U₂']) (fun i => by fin_cases i <;> assumption) hind3
  have hsum_s : (∑ i ∈ ({1, 2} : Finset (Fin 3)), (![Z', U₁', U₂'] i)) = U₁' + U₂' := by
    rw [Finset.sum_pair (by decide)]
    rfl
  have hsum_rhs :
      ∑ i ∈ ({1, 2} : Finset (Fin 3)),
        (H[![Z', U₁', U₂'] 0 + ![Z', U₁', U₂'] i ; μ'] - H[![Z', U₁', U₂'] 0 ; μ']) =
        (H[Z' + U₁' ; μ'] - H[Z' ; μ']) + (H[Z' + U₂' ; μ'] - H[Z' ; μ']) := by
    rw [Finset.sum_pair (by decide)]
    rfl
  rw [hsum_s, hsum_rhs] at hkvm
  exact hkvm

/-- **Theorem 1.3 Step C / Lemma 4.1 (Subspace-Sum Subadditivity)**:
For ANY two subgroups `H₁, H₂ ≤ V` and `Z` independent of uniform `U_{H₁}, U_{H₂}, U_{H₁ ⊔ H₂}`,
`H[Z + U_{H₁ ⊔ H₂}] - H[Z] ≤ (H[Z + U_{H₁}] - H[Z]) + (H[Z + U_{H₂}] - H[Z])`. -/
theorem kl_subspace_sum_subadditive {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H₁ H₂ : AddSubgroup V) {Z U₁ U₂ U₁₂ : Ω → V}
    (hZ : Measurable Z) (hU₁ : Measurable U₁) (hU₂ : Measurable U₂) (hU₁₂ : Measurable U₁₂)
    (h_indep₁ : IndepFun Z U₁ μ) (h_indep₂ : IndepFun Z U₂ μ) (h_indep₁₂ : IndepFun Z U₁₂ μ)
    (h_unif₁ : IsUniform (H₁ : Set V) U₁ μ)
    (h_unif₂ : IsUniform (H₂ : Set V) U₂ μ)
    (h_unif₁₂ : IsUniform ((H₁ ⊔ H₂ : AddSubgroup V) : Set V) U₁₂ μ) :
    H[Z + U₁₂ ; μ] - H[Z ; μ] ≤
      (H[Z + U₁ ; μ] - H[Z ; μ]) + (H[Z + U₂ ; μ] - H[Z ; μ]) := by
  rw [entropy_add_uniform_subgroup_sub_eq (H₁ ⊔ H₂) hZ hU₁₂ h_indep₁₂ h_unif₁₂,
    entropy_add_uniform_subgroup_sub_eq H₁ hZ hU₁ h_indep₁ h_unif₁,
    entropy_add_uniform_subgroup_sub_eq H₂ hZ hU₂ h_indep₂ h_unif₂]
  exact subgroupKLDeficit_sup_le H₁ H₂ hZ

/-- The `ℓ`-fold iterate `f^ℓ : V →+ V` of an additive endomorphism `f`. -/
def homPow (f : V →+ V) : ℕ → (V →+ V)
  | 0 => AddMonoidHom.id V
  | n + 1 => f.comp (homPow f n)

/-- The `L`-step iterated subgroup span `H̃_L := ⨆ ℓ ≤ L, H.map (f^ℓ)`. -/
def iteratedSubgroupSpan (f : V →+ V) (H : AddSubgroup V) (L : ℕ) : AddSubgroup V :=
  ⨆ ℓ : Fin (L + 1), H.map (homPow f ℓ.1)

omit [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
lemma iteratedSubgroupSpan_zero (f : V →+ V) (H : AddSubgroup V) :
    iteratedSubgroupSpan f H 0 = H := by
  unfold iteratedSubgroupSpan
  apply le_antisymm
  · refine iSup_le fun ℓ => ?_
    fin_cases ℓ
    simp [homPow]
  · refine le_trans (by simp [homPow])
      (le_iSup (fun ℓ : Fin 1 => H.map (homPow f ℓ.1)) 0)

omit [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V] in
lemma iteratedSubgroupSpan_succ (f : V →+ V) (H : AddSubgroup V) (L : ℕ) :
    iteratedSubgroupSpan f H (L + 1) =
      iteratedSubgroupSpan f H L ⊔ H.map (homPow f (L + 1)) := by
  unfold iteratedSubgroupSpan
  apply le_antisymm
  · refine iSup_le fun ℓ => ?_
    rcases Fin.eq_castSucc_or_eq_last ℓ with ⟨j, rfl⟩ | rfl
    · exact le_sup_of_le_left (le_iSup (fun i : Fin (L + 1) => H.map (homPow f i.1)) j)
    · exact le_sup_right
  · refine sup_le ?_ ?_
    · refine iSup_le fun j => ?_
      exact le_iSup (fun ℓ : Fin (L + 2) => H.map (homPow f ℓ.1)) j.castSucc
    · exact le_iSup (fun ℓ : Fin (L + 2) => H.map (homPow f ℓ.1)) (Fin.last (L + 1))

/-- Inductive `λ`-propagation for `subgroupKLDeficit` under self-similarity
`Z \stackrel{d}{=} A_ℓ + f^ℓ(Z)` (`A_ℓ ⊥ Z`) for all `ℓ ≤ L`:
`Δ(Z, H̃_L) ≤ (L + 1) * Δ(Z, H)`. -/
lemma subgroupKLDeficit_iterated_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : V →+ V) (H : AddSubgroup V) (L : ℕ)
    {Z : Ω → V} (hZ : Measurable Z)
    {A : Fin (L + 1) → Ω → V}
    (hA : ∀ ℓ : Fin (L + 1), Measurable (A ℓ))
    (h_indep_AZ : ∀ ℓ : Fin (L + 1), IndepFun (A ℓ) Z μ)
    (h_self_sim : ∀ ℓ : Fin (L + 1),
      IdentDistrib Z (A ℓ + (homPow f ℓ.1) ∘ Z) μ μ) :
    subgroupKLDeficit Z (iteratedSubgroupSpan f H L) μ ≤
      ((L + 1 : ℕ) : ℝ) * subgroupKLDeficit Z H μ := by
  have hind : ∀ k : ℕ, (hk : k ≤ L) →
      subgroupKLDeficit Z (iteratedSubgroupSpan f H k) μ ≤
        ((k + 1 : ℕ) : ℝ) * subgroupKLDeficit Z H μ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [iteratedSubgroupSpan_zero]
      simp
    | succ k ih =>
      intro hk
      rw [iteratedSubgroupSpan_succ]
      have hsub := subgroupKLDeficit_sup_le (μ := μ) (iteratedSubgroupSpan f H k)
        (H.map (homPow f (k + 1))) hZ
      have hih := ih (Nat.le_of_succ_le hk)
      let ℓ : Fin (L + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
      have hstep : subgroupKLDeficit Z (H.map (homPow f (k + 1))) μ ≤
          subgroupKLDeficit Z H μ := by
        have h_eq := subgroupKLDeficit_eq_of_identDistrib (μ := μ) (μ' := μ) hZ
          ((hA ℓ).add (Measurable.of_discrete.comp hZ)) (h_self_sim ℓ) (H.map (homPow f (k + 1)))
        rw [h_eq]
        exact (subgroupKLDeficit_add_indep_le (H.map (homPow f (k + 1)))
            (hA ℓ) (Measurable.of_discrete.comp hZ)
            ((h_indep_AZ ℓ).comp measurable_id .of_discrete)).trans
          (subgroupKLDeficit_hom_pushforward_le (homPow f (k + 1)) H hZ)
      have hcast : (((k + 1) + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, add_mul, one_mul]
      linarith [hsub, hih, hstep]
  exact hind L le_rfl

/-- **Theorem 1.3 Step C / Lemma 4.1 (`λ`-Propagation to Iterated Span `H̃_L`)**:
If `Z` satisfies self-similarity `Z \stackrel{d}{=} A_ℓ + f^ℓ(Z)` (`A_ℓ ⊥ Z`) for all `ℓ ≤ L`,
then for `H̃_L := ⨆ ℓ : Fin (L + 1), H.map (f^ℓ)` and `U_H`, `U_{H̃_L}` uniform and independent of `Z`:
`H[Z + U_{H̃_L}] - H[Z] ≤ (L + 1) * (H[Z + U_H] - H[Z])`. -/
theorem lambda_propagation_iterated_kl {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : V →+ V) (H : AddSubgroup V) (L : ℕ)
    {Z U_H U_HL : Ω → V}
    (hZ : Measurable Z) (hUH : Measurable U_H) (hUHL : Measurable U_HL)
    (h_indep_ZU : IndepFun Z U_H μ)
    (h_indep_ZUL : IndepFun Z U_HL μ)
    (h_unif_H : IsUniform (H : Set V) U_H μ)
    (h_unif_HL : IsUniform ((iteratedSubgroupSpan f H L : AddSubgroup V) : Set V) U_HL μ)
    {A : Fin (L + 1) → Ω → V}
    (hA : ∀ ℓ : Fin (L + 1), Measurable (A ℓ))
    (h_indep_AZ : ∀ ℓ : Fin (L + 1), IndepFun (A ℓ) Z μ)
    (h_self_sim : ∀ ℓ : Fin (L + 1),
      IdentDistrib Z (A ℓ + (homPow f ℓ.1) ∘ Z) μ μ) :
    H[Z + U_HL ; μ] - H[Z ; μ] ≤
      ((L + 1 : ℕ) : ℝ) * (H[Z + U_H ; μ] - H[Z ; μ]) := by
  rw [entropy_add_uniform_subgroup_sub_eq (iteratedSubgroupSpan f H L) hZ hUHL h_indep_ZUL h_unif_HL,
    entropy_add_uniform_subgroup_sub_eq H hZ hUH h_indep_ZU h_unif_H]
  exact subgroupKLDeficit_iterated_le f H L hZ hA h_indep_AZ h_self_sim

end KLPropagationAndKVM

end CharpEntropyInverse
