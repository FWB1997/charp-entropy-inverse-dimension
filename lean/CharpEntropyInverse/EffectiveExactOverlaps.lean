module

public import CharpEntropyInverse.AsymmetricPFRInverse
public import CharpEntropyInverse.GradedFiltrationAndKL
public import CharpEntropyInverse.UltrametricSuperadditivity
public import CharpEntropyInverse.HochmanSaturationAssembly

/-!
# Effective Exact Overlaps, Scale-Free $m = 1$ Entropy Growth, and $N(K_0)$-Free Averaging

This module proves unconditionally (ZERO `sorry`, ZERO custom axioms, ZERO warnings):

1. **Section 1 — Carry-Free Coordinate Conditional Entropy Monotonicity (`Theorem A(1)`)**:
   - `coordCondH`: coordinate conditional entropy `H[X_{≤ j} | X_{< j} ; μ]` on `TruncModule p 1 M`
     using the `K = 1` filtration `blockFilt p 1 M 1 M`.
   - `coordCondH_eq_sub`: exact identity `coordCondH μ X j = H[X_{≤ j} ; μ] - H[X_{< j} ; μ]`.
   - `coord_condEntropy_monotone`: under carry-free finite-scale self-similarity
     `X ∼ B + λ X'` with `B ⟂ X'` and `X'` matching `X` on coordinates `< M - 1`,
     `coordCondH μ X j ≤ coordCondH μ X ⟨j.val + 1, hj⟩` for every `j + 1 < M`.
   - `coord_condEntropy_le_two_beta_sub_beta`: for any monotone non-decreasing `h : ℕ → ℝ`,
     `h j ≤ 2 * betaAvg h (2 * M) - betaAvg h M` for all `M ≥ 1` and `j < M`.

2. **Section 2 — Scale-Free Single-Exponential Effective Entropy Growth for `m = 1` (`Theorem A(2)`)**:
   - `theoremA_scale_free_m1_effective_entropy_growth` (all primes `p`, `C_p = 64 * p ^ 3`).
   - `theoremA_scale_free_m1_effective_entropy_growth_char2` (`p = 2`, `C_2 = 6`).

3. **Section 3 — `N(K_0)`-Free Direct Block Averaging (`Lemma E`)**:
   - `lemmaE_direct_averaging_no_covering`
   - `lemmaE_direct_averaging_three_eps`

4. **Section 4 — `N(K_0)`-Free General-`m` Direct-Averaging Finite-Scale Saturation (`Theorem 1.5a`)**:
   - `theorem1_5a_general_m_direct_averaging_finite_scale`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace CharpEntropyInverse

/-! ### Section 1: Carry-Free Coordinate Conditional Entropy Monotonicity (`Theorem A(1)`) -/

section CoordinateMonotonicity

/-- Discrete measurable space on any quotient `TruncModule p m M ⧸ K`. -/
local instance instDiscreteMeasurableSpaceTruncQuot (p m M : ℕ)
    [MeasurableSpace (TruncModule p m M)] [DiscreteMeasurableSpace (TruncModule p m M)]
    (K : AddSubgroup (TruncModule p m M)) :
    DiscreteMeasurableSpace (TruncModule p m M ⧸ K) :=
  ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩

/-- Coordinate conditional entropy `H[X_{≤ j} | X_{< j} ; μ]` on `TruncModule p 1 M`, defined via
the `K = 1` descending coordinate filtration `blockFilt p 1 M 1 M`. -/
noncomputable def coordCondH {Ω : Type*} [MeasurableSpace Ω] {p M : ℕ}
    [MeasurableSpace (TruncModule p 1 M)] [DiscreteMeasurableSpace (TruncModule p 1 M)]
    (μ : Measure Ω) (X : Ω → TruncModule p 1 M) (j : Fin M) : ℝ :=
  H[QuotientAddGroup.mk' (blockFilt p 1 M 1 M j.succ) ∘ X |
    QuotientAddGroup.mk' (blockFilt p 1 M 1 M j.castSucc) ∘ X ; μ]

/-- Exact difference formula `coordCondH μ X j = H[X_{≤ j} ; μ] - H[X_{< j} ; μ]`. -/
lemma coordCondH_eq_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p M : ℕ} [NeZero p]
    [MeasurableSpace (TruncModule p 1 M)] [DiscreteMeasurableSpace (TruncModule p 1 M)]
    {X : Ω → TruncModule p 1 M} (hX : Measurable X) (j : Fin M) :
    coordCondH μ X j =
      H[QuotientAddGroup.mk' (blockFilt p 1 M 1 M j.succ) ∘ X ; μ] -
        H[QuotientAddGroup.mk' (blockFilt p 1 M 1 M j.castSucc) ∘ X ; μ] := by
  let V_filt := blockFilt p 1 M 1 M
  let proj : (TruncModule p 1 M ⧸ V_filt j.succ) →+ (TruncModule p 1 M ⧸ V_filt j.castSucc) :=
    QuotientAddGroup.map (V_filt j.succ) (V_filt j.castSucc) (AddMonoidHom.id _)
      (by simpa using blockFilt_antitone p 1 M 1 M (Fin.castSucc_le_succ j))
  have hproj_comp : proj ∘ (QuotientAddGroup.mk' (V_filt j.succ) ∘ X) =
      QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X := by
    funext ω; rfl
  have hpair :
      H[⟨QuotientAddGroup.mk' (V_filt j.succ) ∘ X,
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ ; μ] =
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X ; μ] := by
    rw [← hproj_comp]
    exact entropy_comp_of_injective μ (Measurable.of_discrete.comp hX)
      (fun z => (z, proj z)) (fun _ _ h => (Prod.mk.inj h).1)
  unfold coordCondH
  rw [chain_rule'' μ (Measurable.of_discrete.comp hX) (Measurable.of_discrete.comp hX), hpair]

/-- Exact kernel characterization of `λ`-shift on the `K = 1` filtration:
for `k + 1 ≤ M`, `lambdaShift p 1 M x ∈ V_{k+1} ↔ x ∈ V_k`. -/
lemma lambdaShift_mem_blockFilt_succ_iff {p M : ℕ} {k : ℕ} (hk : k + 1 ≤ M)
    (x : TruncModule p 1 M) :
    lambdaShift p 1 M x ∈ blockFilt p 1 M 1 M ⟨k + 1, Nat.lt_succ_of_le hk⟩ ↔
      x ∈ blockFilt p 1 M 1 M ⟨k, by omega⟩ := by
  constructor
  · intro hx i t ht
    have ht_lt : t.val < k := by simpa using ht
    have hsucc_lt : t.val + 1 < M := by omega
    have h0 := hx i ⟨t.val + 1, hsucc_lt⟩ (by dsimp; omega)
    simpa [lambdaShift] using h0
  · intro hx i t ht
    have ht_lt : t.val < k + 1 := by simpa using ht
    change (if h : t.val = 0 then (0 : ZMod p) else x i ⟨t.val - 1, by omega⟩) = 0
    split_ifs with h0
    · rfl
    · exact hx i ⟨t.val - 1, by omega⟩ (by dsimp; omega)

/-- Induced injective homomorphism `φ_k : (R_M / V_k) →+ (R_M / V_{k+1})` from `lambdaShift`. -/
def lambdaShiftQuotMap {p M : ℕ} (k : ℕ) (hk : k + 1 ≤ M) :
    (TruncModule p 1 M ⧸ blockFilt p 1 M 1 M ⟨k, by omega⟩) →+
      (TruncModule p 1 M ⧸ blockFilt p 1 M 1 M ⟨k + 1, Nat.lt_succ_of_le hk⟩) :=
  QuotientAddGroup.map (blockFilt p 1 M 1 M ⟨k, by omega⟩)
    (blockFilt p 1 M 1 M ⟨k + 1, Nat.lt_succ_of_le hk⟩) (lambdaShift p 1 M)
    (by
      intro x hx
      exact (lambdaShift_mem_blockFilt_succ_iff hk x).mpr hx)

lemma lambdaShiftQuotMap_injective {p M : ℕ} (k : ℕ) (hk : k + 1 ≤ M) :
    Function.Injective (lambdaShiftQuotMap (p := p) (M := M) k hk) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  change QuotientAddGroup.mk' _ (lambdaShift p 1 M x) =
    QuotientAddGroup.mk' _ (lambdaShift p 1 M y) at hab
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
    ← map_neg, ← map_add, lambdaShift_mem_blockFilt_succ_iff hk] at hab
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
  exact hab

/-- Prefix entropy bijection under carry-free shift-addition:
`H[⟨π_{k+1}(B + λ X'), B⟩ ; μ] = H[π_k(X') ; μ] + H[B ; μ]`. -/
lemma entropy_pair_add_lambdaShift_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p M : ℕ} [NeZero p]
    [MeasurableSpace (TruncModule p 1 M)] [DiscreteMeasurableSpace (TruncModule p 1 M)]
    {B X' : Ω → TruncModule p 1 M} (hB : Measurable B) (hX' : Measurable X')
    (hind : IndepFun B X' μ) {k : ℕ} (hk : k + 1 ≤ M) :
    H[⟨QuotientAddGroup.mk' (blockFilt p 1 M 1 M ⟨k + 1, Nat.lt_succ_of_le hk⟩) ∘
          (B + (lambdaShift p 1 M) ∘ X'), B⟩ ; μ] =
      H[QuotientAddGroup.mk' (blockFilt p 1 M 1 M ⟨k, by omega⟩) ∘ X' ; μ] + H[B ; μ] := by
  let V_k := blockFilt p 1 M 1 M ⟨k, by omega⟩
  let V_k1 := blockFilt p 1 M 1 M ⟨k + 1, Nat.lt_succ_of_le hk⟩
  let φ := lambdaShiftQuotMap (p := p) (M := M) k hk
  let F : (TruncModule p 1 M ⧸ V_k) × TruncModule p 1 M →
      (TruncModule p 1 M ⧸ V_k1) × TruncModule p 1 M :=
    fun z => (QuotientAddGroup.mk' V_k1 z.2 + φ z.1, z.2)
  have hF_inj : Function.Injective F := by
    intro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ hEq
    have hb : b₁ = b₂ := (Prod.mk.inj hEq).2
    subst hb
    have hu : φ u₁ = φ u₂ := add_left_cancel (Prod.mk.inj hEq).1
    exact Prod.ext (lambdaShiftQuotMap_injective k hk hu) rfl
  have hF_comp :
      F ∘ ⟨QuotientAddGroup.mk' V_k ∘ X', B⟩ =
        ⟨QuotientAddGroup.mk' V_k1 ∘ (B + (lambdaShift p 1 M) ∘ X'), B⟩ := by
    funext ω
    apply Prod.ext
    · change QuotientAddGroup.mk' V_k1 (B ω) +
          QuotientAddGroup.mk' V_k1 (lambdaShift p 1 M (X' ω)) =
        QuotientAddGroup.mk' V_k1 (B ω + lambdaShift p 1 M (X' ω))
      exact (map_add (QuotientAddGroup.mk' V_k1) _ _).symm
    · rfl
  have hX'q : Measurable (QuotientAddGroup.mk' V_k ∘ X') := Measurable.of_discrete.comp hX'
  have hind_q : IndepFun (QuotientAddGroup.mk' V_k ∘ X') B μ :=
    hind.symm.comp (φ := QuotientAddGroup.mk' V_k) (ψ := id) .of_discrete measurable_id
  rw [← hF_comp, entropy_comp_of_injective μ (hX'q.prodMk hB) F hF_inj]
  have hcr := chain_rule'' μ hX'q hB
  have hind_ce := hind_q.condEntropy_eq_entropy hX'q hB
  linarith

/-- **Theorem A(1) — Carry-Free Coordinate Conditional Entropy Monotonicity**:
If `X` satisfies finite-scale carry-free self-similarity `X ∼ B + λ X'` with `B ⟂ X'` and `X'`
having the same marginal distribution as `X` on coordinates `< M - 1` (more specifically, on
`≤ j` for a given `j` with `j + 1 < M`), then
`coordCondH μ X j ≤ coordCondH μ X ⟨j.val + 1, hj⟩`. -/
theorem coord_condEntropy_monotone {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p M : ℕ} [NeZero p]
    [MeasurableSpace (TruncModule p 1 M)] [DiscreteMeasurableSpace (TruncModule p 1 M)]
    {X B X' : Ω → TruncModule p 1 M}
    (hX : Measurable X) (hB : Measurable B) (hX' : Measurable X')
    (hind : IndepFun B X' μ)
    (h_self_sim : IdentDistrib X (B + (lambdaShift p 1 M) ∘ X') μ μ)
    (j : Fin M) (hj : j.val + 1 < M)
    (h_agree : IdentDistrib
      (QuotientAddGroup.mk' (blockFilt p 1 M 1 M ⟨M - 1, by omega⟩) ∘ X')
      (QuotientAddGroup.mk' (blockFilt p 1 M 1 M ⟨M - 1, by omega⟩) ∘ X) μ μ) :
    coordCondH μ X j ≤ coordCondH μ X ⟨j.val + 1, hj⟩ := by
  let V_filt := blockFilt p 1 M 1 M
  let Z : Ω → TruncModule p 1 M := B + (lambdaShift p 1 M) ∘ X'
  have hZ : Measurable Z := hB.add (Measurable.of_discrete.comp hX')
  let j1 : Fin M := ⟨j.val + 1, hj⟩
  -- Step 1: Transfer RHS from `X` to `Z = B + λ X'` via `h_self_sim`.
  have hRHS_eq : coordCondH μ X j1 = coordCondH μ Z j1 := by
    unfold coordCondH
    let Φ : TruncModule p 1 M →
        (TruncModule p 1 M ⧸ V_filt j1.succ) × (TruncModule p 1 M ⧸ V_filt j1.castSucc) :=
      fun v => (QuotientAddGroup.mk' (V_filt j1.succ) v,
        QuotientAddGroup.mk' (V_filt j1.castSucc) v)
    have hpair_id : IdentDistrib (Φ ∘ X) (Φ ∘ Z) μ μ :=
      h_self_sim.comp (u := Φ) .of_discrete
    exact hpair_id.condEntropy_eq (Measurable.of_discrete.comp hX) (Measurable.of_discrete.comp hX)
      (Measurable.of_discrete.comp hZ) (Measurable.of_discrete.comp hZ)
  -- Step 2: Condition on `B` (data-processing / conditioning reduces entropy).
  have hcond_B :
      H[QuotientAddGroup.mk' (V_filt j1.succ) ∘ Z |
          ⟨QuotientAddGroup.mk' (V_filt j1.castSucc) ∘ Z, B⟩ ; μ] ≤
        coordCondH μ Z j1 := by
    unfold coordCondH
    exact condEntropy_comp_ge μ
      ((Measurable.of_discrete.comp hZ).prodMk hB)
      (Measurable.of_discrete.comp hZ) Prod.fst
  -- Step 3: Simplify `H[π_{j+2}(Z) | ⟨π_{j+1}(Z), B⟩] = H[⟨π_{j+2}(Z), B⟩] - H[⟨π_{j+1}(Z), B⟩]`.
  let proj : (TruncModule p 1 M ⧸ V_filt j1.succ) →+ (TruncModule p 1 M ⧸ V_filt j1.castSucc) :=
    QuotientAddGroup.map (V_filt j1.succ) (V_filt j1.castSucc) (AddMonoidHom.id _)
      (by simpa using blockFilt_antitone p 1 M 1 M (Fin.castSucc_le_succ j1))
  have hdrop :
      H[⟨QuotientAddGroup.mk' (V_filt j1.succ) ∘ Z,
          ⟨QuotientAddGroup.mk' (V_filt j1.castSucc) ∘ Z, B⟩⟩ ; μ] =
        H[⟨QuotientAddGroup.mk' (V_filt j1.succ) ∘ Z, B⟩ ; μ] := by
    let g : (TruncModule p 1 M ⧸ V_filt j1.succ) × TruncModule p 1 M →
        (TruncModule p 1 M ⧸ V_filt j1.succ) ×
          ((TruncModule p 1 M ⧸ V_filt j1.castSucc) × TruncModule p 1 M) :=
      fun p => (p.1, (proj p.1, p.2))
    have hg_inj : Function.Injective g := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h =>
      Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2
    have hg_comp :
        g ∘ ⟨QuotientAddGroup.mk' (V_filt j1.succ) ∘ Z, B⟩ =
          ⟨QuotientAddGroup.mk' (V_filt j1.succ) ∘ Z,
            ⟨QuotientAddGroup.mk' (V_filt j1.castSucc) ∘ Z, B⟩⟩ := by
      funext ω; rfl
    rw [← hg_comp]
    exact entropy_comp_of_injective μ ((Measurable.of_discrete.comp hZ).prodMk hB) g hg_inj
  have hchain_Z :
      H[QuotientAddGroup.mk' (V_filt j1.succ) ∘ Z |
          ⟨QuotientAddGroup.mk' (V_filt j1.castSucc) ∘ Z, B⟩ ; μ] =
        H[⟨QuotientAddGroup.mk' (V_filt j1.succ) ∘ Z, B⟩ ; μ] -
          H[⟨QuotientAddGroup.mk' (V_filt j1.castSucc) ∘ Z, B⟩ ; μ] := by
    rw [chain_rule'' μ (Measurable.of_discrete.comp hZ)
      ((Measurable.of_discrete.comp hZ).prodMk hB), hdrop]
  -- Step 4: Apply the carry-free shift bijection at levels `j + 1` and `j`.
  have hbij_hi :
      H[⟨QuotientAddGroup.mk' (V_filt j1.succ) ∘ Z, B⟩ ; μ] =
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X' ; μ] + H[B ; μ] :=
    entropy_pair_add_lambdaShift_eq hB hX' hind (k := j.val + 1) (by omega)
  have hbij_lo :
      H[⟨QuotientAddGroup.mk' (V_filt j1.castSucc) ∘ Z, B⟩ ; μ] =
        H[QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X' ; μ] + H[B ; μ] :=
    entropy_pair_add_lambdaShift_eq hB hX' hind (k := j.val) (by omega)
  -- Step 5: Transfer from `X'` to `X` on coordinates `≤ j` (since `j + 1 ≤ M - 1`).
  let q_hi : (TruncModule p 1 M ⧸ V_filt ⟨M - 1, by omega⟩) →+
      (TruncModule p 1 M ⧸ V_filt j.succ) :=
    QuotientAddGroup.map (V_filt ⟨M - 1, by omega⟩) (V_filt j.succ) (AddMonoidHom.id _)
      (by
        simpa using blockFilt_antitone p 1 M 1 M
          (show j.succ ≤ (⟨M - 1, by omega⟩ : Fin (M + 1)) from by
            change j.val + 1 ≤ M - 1; omega))
  let q_lo : (TruncModule p 1 M ⧸ V_filt ⟨M - 1, by omega⟩) →+
      (TruncModule p 1 M ⧸ V_filt j.castSucc) :=
    QuotientAddGroup.map (V_filt ⟨M - 1, by omega⟩) (V_filt j.castSucc) (AddMonoidHom.id _)
      (by
        simpa using blockFilt_antitone p 1 M 1 M
          (show j.castSucc ≤ (⟨M - 1, by omega⟩ : Fin (M + 1)) from by
            change j.val ≤ M - 1; omega))
  have hid_hi : IdentDistrib (QuotientAddGroup.mk' (V_filt j.succ) ∘ X')
      (QuotientAddGroup.mk' (V_filt j.succ) ∘ X) μ μ := by
    have h := h_agree.comp (u := q_hi) .of_discrete
    simpa [Function.comp_def, q_hi] using h
  have hid_lo : IdentDistrib (QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X')
      (QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X) μ μ := by
    have h := h_agree.comp (u := q_lo) .of_discrete
    simpa [Function.comp_def, q_lo] using h
  have hLHS_eq : coordCondH μ X j =
      H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X' ; μ] -
        H[QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X' ; μ] := by
    rw [coordCondH_eq_sub hX j, hid_hi.entropy_congr, hid_lo.entropy_congr]
  linarith [hRHS_eq, hcond_B, hchain_Z, hbij_hi, hbij_lo, hLHS_eq]

/-- Corollary of `coord_condEntropy_monotone` when `X' = X` (exact finite-scale self-similarity
`X ∼ B + λ X` with `B ⟂ X`). -/
theorem coord_condEntropy_monotone_self {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p M : ℕ} [NeZero p]
    [MeasurableSpace (TruncModule p 1 M)] [DiscreteMeasurableSpace (TruncModule p 1 M)]
    {X B : Ω → TruncModule p 1 M}
    (hX : Measurable X) (hB : Measurable B) (hind : IndepFun B X μ)
    (h_self_sim : IdentDistrib X (B + (lambdaShift p 1 M) ∘ X) μ μ)
    (j : Fin M) (hj : j.val + 1 < M) :
    coordCondH μ X j ≤ coordCondH μ X ⟨j.val + 1, hj⟩ :=
  coord_condEntropy_monotone hX hB hX hind h_self_sim j hj
    (IdentDistrib.refl (Measurable.of_discrete.comp hX).aemeasurable)

/-- Prefix average `β(n) := (∑ k ∈ Finset.range n, h k) / n`. -/
noncomputable def betaAvg (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, h k) / (n : ℝ)

/-- **Monotone Cesàro Tail Bound (`Theorem A(1)` algebraic companion)**:
For any monotone non-decreasing sequence `h : ℕ → ℝ` (`∀ j, h j ≤ h (j + 1)`), every `M ≥ 1`,
and every `j < M`,
`h j ≤ 2 * betaAvg h (2 * M) - betaAvg h M`. -/
theorem coord_condEntropy_le_two_beta_sub_beta {h : ℕ → ℝ}
    (hmono : ∀ j : ℕ, h j ≤ h (j + 1)) {M : ℕ} (hM : 1 ≤ M) {j : ℕ} (hj : j < M) :
    h j ≤ 2 * betaAvg h (2 * M) - betaAvg h M := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hmono' : Monotone h := monotone_nat_of_le_succ hmono
  have hsplit : ∑ k ∈ Finset.range (2 * M), h k =
      (∑ k ∈ Finset.range M, h k) + ∑ k ∈ Finset.range M, h (M + k) := by
    rw [two_mul, Finset.sum_range_add]
  have htail_eq :
      2 * betaAvg h (2 * M) - betaAvg h M = (∑ k ∈ Finset.range M, h (M + k)) / (M : ℝ) := by
    unfold betaAvg
    rw [hsplit, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hM_ne]
    ring
  have hsum_ge : (M : ℝ) * h j ≤ ∑ k ∈ Finset.range M, h (M + k) := by
    calc
      (M : ℝ) * h j = ∑ _k ∈ Finset.range M, h j := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range M, h (M + k) := by
        refine Finset.sum_le_sum fun k _ => hmono' (by omega)
  rw [htail_eq, le_div_iff₀ hM_pos]
  linarith

end CoordinateMonotonicity

/-! ### Section 2: Scale-Free Single-Exponential Effective Entropy Growth for `m = 1` (`Theorem A(2)`) -/

section ScaleFreeM1Growth

/-- Discrete measurable space on any quotient `TruncModule p m M ⧸ K` (local instance for Section 2). -/
local instance instDiscreteMeasurableSpaceTruncQuotS2 (p m M : ℕ)
    [MeasurableSpace (TruncModule p m M)] [DiscreteMeasurableSpace (TruncModule p m M)]
    (K : AddSubgroup (TruncModule p m M)) :
    DiscreteMeasurableSpace (TruncModule p m M ⧸ K) :=
  ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩

/-- At `m = 1`, `K = 1`, every graded layer `V_j / V_{j+1}` has prime cardinality `p`, so any
nonzero graded slice `H_j ≠ ⊥` has exact cardinality `p`, equals the full `j`-th layer, and
satisfies `(H ∩ V_j) ⊔ V_{j+1} = V_j` with ZERO `λ`-propagation! -/
lemma gradedSlice_k1_m1_prime_full {p M : ℕ} [Fact p.Prime]
    (H : AddSubgroup (TruncModule p 1 M)) (j : Fin M)
    (hne : gradedSlice (blockFilt p 1 M 1 M) H j ≠ ⊥) :
    Nat.card (gradedSlice (blockFilt p 1 M 1 M) H j) = p ∧
      filtInter (blockFilt p 1 M 1 M) H j.castSucc ⊔ blockFilt p 1 M 1 M j.succ =
        blockFilt p 1 M 1 M j.castSucc := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set V_filt := blockFilt p 1 M 1 M
  have hM_eq : M = M * 1 := (mul_one M).symm
  have htop_card : Nat.card (gradedSlice V_filt ⊤ j) = p := by
    simpa using gradedSlice_top_card p 1 M 1 M hM_eq j
  have hle : gradedSlice V_filt H j ≤ gradedSlice V_filt ⊤ j :=
    gradedSlice_le_top V_filt H j
  let S_sub : AddSubgroup (gradedSlice V_filt ⊤ j) :=
    (gradedSlice V_filt H j).addSubgroupOf (gradedSlice V_filt ⊤ j)
  have hcard_S : Nat.card S_sub = Nat.card (gradedSlice V_filt H j) :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv
  have hlag : p = Nat.card ((gradedSlice V_filt ⊤ j) ⧸ S_sub) *
      Nat.card (gradedSlice V_filt H j) := by
    have hlag0 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S_sub
    rw [htop_card, hcard_S] at hlag0
    exact hlag0
  have hdvd : Nat.card (gradedSlice V_filt H j) ∣ p := ⟨_, by linarith⟩
  have hne1 : Nat.card (gradedSlice V_filt H j) ≠ 1 := by
    intro h1
    apply hne
    rw [eq_bot_iff]
    intro y hy
    rw [AddSubgroup.mem_bot]
    by_contra hy0
    let f : Bool → gradedSlice V_filt H j := fun b =>
      if b then ⟨y, hy⟩ else 0
    have hf_inj : Function.Injective f := by
      intro a b hab
      cases a <;> cases b <;> simp [f, Subtype.ext_iff] at hab ⊢
      · exact (hy0 hab.symm).elim
      · exact (hy0 hab).elim
    have h2 : 2 ≤ Nat.card (gradedSlice V_filt H j) := by
      have hle_card := Nat.card_le_card_of_injective f hf_inj
      simpa using hle_card
    omega
  have hcard_p : Nat.card (gradedSlice V_filt H j) = p :=
    ((Nat.dvd_prime hp).mp hdvd).resolve_left hne1
  have hquot_card1 : Nat.card ((gradedSlice V_filt ⊤ j) ⧸ S_sub) = 1 := by
    have hlag' := hlag
    rw [hcard_p] at hlag'
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)
  have hslice_eq : gradedSlice V_filt H j = gradedSlice V_filt ⊤ j := by
    refine le_antisymm hle ?_
    intro y hy
    by_contra hnot
    let qy : (gradedSlice V_filt ⊤ j) ⧸ S_sub := QuotientAddGroup.mk' S_sub ⟨y, hy⟩
    have hqy0 : qy ≠ 0 := by
      intro h0
      dsimp only [qy] at h0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h0
      exact hnot h0
    let f : Bool → (gradedSlice V_filt ⊤ j) ⧸ S_sub := fun b => if b then qy else 0
    have hf_inj : Function.Injective f := by
      intro a b hab
      cases a <;> cases b <;> simp [f] at hab ⊢
      · exact (hqy0 hab.symm).elim
      · exact (hqy0 hab).elim
    have h2 : 2 ≤ Nat.card ((gradedSlice V_filt ⊤ j) ⧸ S_sub) := by
      have hle_card := Nat.card_le_card_of_injective f hf_inj
      simpa using hle_card
    omega
  refine ⟨hcard_p, le_antisymm ?_ ?_⟩
  · exact sup_le inf_le_right (blockFilt_antitone p 1 M 1 M (Fin.castSucc_le_succ j))
  · intro v hv
    have hmem_top : QuotientAddGroup.mk' (V_filt j.succ) v ∈ gradedSlice V_filt ⊤ j :=
      ⟨v, ⟨trivial, hv⟩, rfl⟩
    rw [← hslice_eq] at hmem_top
    obtain ⟨h, hh, hq⟩ := hmem_top
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hq
    have hsub : v - h ∈ V_filt j.succ := by
      have : v - h = -h + v := by abel
      rw [this]
      exact hq
    have hv_eq : v = h + (v - h) := by abel
    rw [hv_eq]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hh) (AddSubgroup.mem_sup_right hsub)

open Classical in
/-- Core contradiction engine for `Theorem A(2)`: given an asymmetric PFR subgroup `H ≤ R_M`
with constant `C ≥ 0` at `η = γ (1 - α_M) / (2 (1 + 4 C))`, the `K = 1` graded-filtration
decomposition directly contradicts the coordinate conditional entropy upper bound `α_M < 1`
with ZERO compactness, ZERO `epsConv`, and ZERO `λ`-propagation. -/
private lemma theoremA_scale_free_m1_contradiction
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p M : ℕ} [Fact p.Prime]
    [MeasurableSpace (TruncModule p 1 M)] [DiscreteMeasurableSpace (TruncModule p 1 M)]
    (hM : 1 ≤ M)
    {X Y : Ω → TruncModule p 1 M} (hX : Measurable X)
    {α_M γ C : ℝ} (hα : α_M < 1) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hcoord : ∀ j : Fin M, coordCondH μ X j ≤ α_M * Real.log (p : ℝ))
    (hY_ent : γ * ((M : ℝ) * Real.log (p : ℝ)) ≤ H[Y ; μ])
    {η : ℝ} (hη_eq : η = γ * (1 - α_M) / (2 * (1 + 4 * C)))
    (H : AddSubgroup (TruncModule p 1 M))
    {ΩU : Type*} [MeasurableSpace ΩU] {μU : Measure ΩU} [IsProbabilityMeasure μU]
    {U : ΩU → TruncModule p 1 M} (hU : Measurable U)
    (hUnif : IsUniform (H : Set (TruncModule p 1 M)) U μU)
    (hpart_ii_le : H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] ≤
      (1 + 2 * C) * η * Real.log (Nat.card (TruncModule p 1 M) : ℝ))
    (hpart_iii_lo : H[Y ; μ] - 2 * C * η * Real.log (Nat.card (TruncModule p 1 M) : ℝ) ≤
      Real.log (Nat.card H : ℝ)) : False := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have : NeZero p := ⟨hp.ne_zero⟩
  set V_filt := blockFilt p 1 M 1 M
  have hM_eq : M = M * 1 := (mul_one M).symm
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hp2)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hMlogp_pos : 0 < (M : ℝ) * Real.log (p : ℝ) := mul_pos hM_pos hlogp_pos
  have hlogV : Real.log (Nat.card (TruncModule p 1 M) : ℝ) = (M : ℝ) * Real.log (p : ℝ) := by
    rw [truncModule_card p 1 M, one_mul, Nat.cast_pow, Real.log_pow]
  -- Nonnegativity of `α_M` follows automatically from `0 ≤ coordCondH μ X ⟨0, _⟩ ≤ α_M * log p`.
  have hα_nonneg : 0 ≤ α_M := by
    have j0 : Fin M := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hM⟩
    have h0 : 0 ≤ coordCondH μ X j0 := condEntropy_nonneg _ _ _
    have hle : 0 ≤ α_M * Real.log (p : ℝ) := h0.trans (hcoord j0)
    exact nonneg_of_mul_nonneg_left hle hlogp_pos
  -- Step 1: Lower bound on the count of nonzero `K = 1` graded slices `J`.
  let J : Finset (Fin M) := Finset.univ.filter fun j : Fin M => gradedSlice V_filt H j ≠ ⊥
  have hJ_card : (γ - 2 * C * η) * (M : ℝ) ≤ (J.card : ℝ) := by
    have hH_card : (γ - 2 * C * η) * (M : ℝ) * Real.log (p : ℝ) ≤ Real.log (Nat.card H : ℝ) := by
      rw [hlogV] at hpart_iii_lo
      linarith [hpart_iii_lo, hY_ent]
    exact filtration_nonzero_slice_density V_filt (blockFilt_zero p 1 M 1 M)
      (blockFilt_last p 1 M 1 M hM_eq) (blockFilt_antitone p 1 M 1 M) H (p : ℝ)
      (γ - 2 * C * η) hp_gt1
      (fun j => by
        have hc := blockFilt_layer_card p 1 M 1 M hM_eq j
        simp only [one_mul, pow_one] at hc
        rw [hc])
      hH_card
  -- Step 2: Apply `theorem1_1_iv_graded_filtration_decomposition_uniform` on `μ.prod μU` at `K = 1`.
  have hX_fst : Measurable (X ∘ (Prod.fst : Ω × ΩU → Ω)) := hX.comp measurable_fst
  have hU_snd : Measurable (U ∘ (Prod.snd : Ω × ΩU → ΩU)) := hU.comp measurable_snd
  have hind_XU : IndepFun (X ∘ (Prod.fst : Ω × ΩU → Ω)) (U ∘ (Prod.snd : Ω × ΩU → ΩU))
      (μ.prod μU) :=
    (ProbabilityTheory.indepFun_fst_snd (μ := μ) (μ' := μU)).comp hX hU
  have hId_X : IdentDistrib (X ∘ (Prod.fst : Ω × ΩU → Ω)) X (μ.prod μU) μ :=
    (MeasureTheory.measurePreserving_fst.identDistrib hX.aemeasurable).symm
  have hId_U : IdentDistrib (U ∘ (Prod.snd : Ω × ΩU → ΩU)) U (μ.prod μU) μU :=
    (MeasureTheory.measurePreserving_snd.identDistrib hU.aemeasurable).symm
  have hUnif_snd : IsUniform (H : Set (TruncModule p 1 M))
      (U ∘ (Prod.snd : Ω × ΩU → ΩU)) (μ.prod μU) :=
    hUnif.of_identDistrib hId_U.symm .of_discrete
  have hdecomp := theorem1_1_iv_graded_filtration_decomposition_uniform (μ := μ.prod μU)
    V_filt (blockFilt_zero p 1 M 1 M) (blockFilt_last p 1 M 1 M hM_eq)
    (blockFilt_antitone p 1 M 1 M) H hX_fst hU_snd hind_XU hUnif_snd
  rw [hId_X.entropy_congr] at hdecomp
  -- Step 3: Lower-bound the sum over `J ⊆ Finset.univ` using prime-layer full fill.
  have hsum_J_le :
      ∑ j ∈ J,
        (Real.log (Nat.card (gradedSlice V_filt H j) : ℝ) -
          H[QuotientAddGroup.mk' (V_filt j.succ) ∘ (X ∘ Prod.fst) |
            ⟨QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ (X ∘ Prod.fst),
              QuotientAddGroup.mk' (V_filt j.castSucc) ∘ (X ∘ Prod.fst)⟩ ; μ.prod μU]) ≤
      (1 + 2 * C) * η * ((M : ℝ) * Real.log (p : ℝ)) := by
    have hsub :
        ∑ j ∈ J,
          (Real.log (Nat.card (gradedSlice V_filt H j) : ℝ) -
            H[QuotientAddGroup.mk' (V_filt j.succ) ∘ (X ∘ Prod.fst) |
              ⟨QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ (X ∘ Prod.fst),
                QuotientAddGroup.mk' (V_filt j.castSucc) ∘ (X ∘ Prod.fst)⟩ ; μ.prod μU]) ≤
        ∑ j : Fin M,
          (Real.log (Nat.card (gradedSlice V_filt H j) : ℝ) -
            H[QuotientAddGroup.mk' (V_filt j.succ) ∘ (X ∘ Prod.fst) |
              ⟨QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ (X ∘ Prod.fst),
                QuotientAddGroup.mk' (V_filt j.castSucc) ∘ (X ∘ Prod.fst)⟩ ; μ.prod μU]) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ => ?_
      exact sub_nonneg.mpr (gradedSlice_condEntropy_le_log_card V_filt H j hX_fst)
    rw [hlogV] at hpart_ii_le
    exact (hsub.trans hdecomp).trans hpart_ii_le
  have hterm_J : ∀ j ∈ J,
      (1 - α_M) * Real.log (p : ℝ) ≤
        Real.log (Nat.card (gradedSlice V_filt H j) : ℝ) -
          H[QuotientAddGroup.mk' (V_filt j.succ) ∘ (X ∘ Prod.fst) |
            ⟨QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ (X ∘ Prod.fst),
              QuotientAddGroup.mk' (V_filt j.castSucc) ∘ (X ∘ Prod.fst)⟩ ; μ.prod μU] := by
    intro j hj
    have hne : gradedSlice V_filt H j ≠ ⊥ := (Finset.mem_filter.mp hj).2
    obtain ⟨hcard_p, hsup⟩ := gradedSlice_k1_m1_prime_full H j hne
    rw [hcard_p, condEntropy_pair_quotient_eq_right hsup hX_fst]
    let Φ_j : TruncModule p 1 M →
        (TruncModule p 1 M ⧸ V_filt j.succ) × (TruncModule p 1 M ⧸ V_filt j.castSucc) :=
      fun v => (QuotientAddGroup.mk' (V_filt j.succ) v,
        QuotientAddGroup.mk' (V_filt j.castSucc) v)
    have hpair_id : IdentDistrib (Φ_j ∘ (X ∘ Prod.fst)) (Φ_j ∘ X) (μ.prod μU) μ :=
      hId_X.comp (u := Φ_j) .of_discrete
    have hce_eq :
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ (X ∘ Prod.fst) |
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ (X ∘ Prod.fst) ; μ.prod μU] =
          coordCondH μ X j :=
      hpair_id.condEntropy_eq (Measurable.of_discrete.comp hX_fst)
        (Measurable.of_discrete.comp hX_fst) (Measurable.of_discrete.comp hX)
        (Measurable.of_discrete.comp hX)
    rw [hce_eq]
    have hcj := hcoord j
    linarith
  have hsum_J_ge :
      (J.card : ℝ) * ((1 - α_M) * Real.log (p : ℝ)) ≤
        (1 + 2 * C) * η * ((M : ℝ) * Real.log (p : ℝ)) := by
    have h1 := Finset.sum_le_sum hterm_J
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.trans hsum_J_le
  -- Step 4: Divide by `M * log p > 0` and contradict `η = γ * (1 - α_M) / (2 * (1 + 4 * C))`.
  have h1α_pos : 0 < 1 - α_M := sub_pos.mpr hα
  have h1α_le1 : 1 - α_M ≤ 1 := by linarith
  have hmul_J :
      (γ - 2 * C * η) * (1 - α_M) * ((M : ℝ) * Real.log (p : ℝ)) ≤
        (J.card : ℝ) * ((1 - α_M) * Real.log (p : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hJ_card (mul_nonneg h1α_pos.le hlogp_pos.le)
    linarith
  have hcore : (γ - 2 * C * η) * (1 - α_M) ≤ (1 + 2 * C) * η :=
    le_of_mul_le_mul_right (hmul_J.trans hsum_J_ge) hMlogp_pos
  have hη_pos : 0 < η := by
    rw [hη_eq]
    exact div_pos (mul_pos hγ h1α_pos) (by linarith)
  have h2C_le : 2 * C * η * (1 - α_M) ≤ 2 * C * η := by
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hη_pos.le]
  have h4C : γ * (1 - α_M) ≤ (1 + 4 * C) * η := by linarith
  have h4C_val : (1 + 4 * C) * η = γ * (1 - α_M) / 2 := by
    rw [hη_eq]
    have hden : 1 + 4 * C ≠ 0 := by linarith
    field_simp [hden]
  have hγ1α_pos : 0 < γ * (1 - α_M) := mul_pos hγ h1α_pos
  linarith

/-- **Theorem A(2) — Scale-Free Single-Exponential Effective Entropy Growth for `m = 1`
(All Primes `p`, `C_p = 64 * p ^ 3`)**:
If every coordinate conditional entropy satisfies `coordCondH μ X j ≤ α_M * log p` (`α_M < 1`)
and `H[Y ; μ] ≥ γ * M * log p` (`γ > 0`) with `X ⟂ Y`, then with
`η = γ (1 - α_M) / (2 (1 + 4 C_p))` and `δ = η · 2^(-⌈2/η⌉)`,
`H[X + Y ; μ] - H[X ; μ] > δ * (M * log p)`.
Zero compactness, zero `epsConv`, zero `λ`-propagation! -/
theorem theoremA_scale_free_m1_effective_entropy_growth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p M : ℕ} [Fact p.Prime]
    [MeasurableSpace (TruncModule p 1 M)] [DiscreteMeasurableSpace (TruncModule p 1 M)]
    (hM : 1 ≤ M)
    {X Y : Ω → TruncModule p 1 M}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {α_M γ : ℝ} (hα : α_M < 1) (hγ : 0 < γ)
    (hcoord : ∀ j : Fin M, coordCondH μ X j ≤ α_M * Real.log (p : ℝ))
    (hY_ent : γ * ((M : ℝ) * Real.log (p : ℝ)) ≤ H[Y ; μ]) :
    let C_p : ℝ := 64 * (p : ℝ) ^ 3
    let η : ℝ := γ * (1 - α_M) / (2 * (1 + 4 * C_p))
    let δ : ℝ := η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ))
    H[X + Y ; μ] - H[X ; μ] > δ * ((M : ℝ) * Real.log (p : ℝ)) := by
  dsimp only
  set C_p : ℝ := 64 * (p : ℝ) ^ 3
  set η : ℝ := γ * (1 - α_M) / (2 * (1 + 4 * C_p))
  set δ : ℝ := η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ))
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have : NeZero p := ⟨hp.ne_zero⟩
  have hC_nonneg : 0 ≤ C_p := by positivity
  have hη_pos : 0 < η := div_pos (mul_pos hγ (sub_pos.mpr hα)) (by linarith)
  by_contra hle
  push Not at hle
  have hlogV : Real.log (Nat.card (TruncModule p 1 M) : ℝ) = (M : ℝ) * Real.log (p : ℝ) := by
    rw [truncModule_card p 1 M, one_mul, Nat.cast_pow, Real.log_pow]
  have hadd : H[X + Y ; μ] - H[X ; μ] ≤
      η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) *
        Real.log (Nat.card (TruncModule p 1 M) : ℝ) := by
    rw [hlogV]
    exact hle
  obtain ⟨H, ΩU, mΩU, μU, U, hμU, hU_meas, hUnif, _, hpart_ii_le, _, _, hpart_iii_lo, _⟩ :=
    theorem1_1_asymmetric_entropic_pfr_all_primes hp2 (truncModule_torsion p 1 M)
      hX hY hind hη_pos hadd
  exact theoremA_scale_free_m1_contradiction hM hX hα hγ hC_nonneg hcoord hY_ent
    rfl H hU_meas hUnif hpart_ii_le hpart_iii_lo

/-- **Theorem A(2) — Scale-Free Single-Exponential Effective Entropy Growth for `m = 1`
in Characteristic `2` (`p = 2`, `C_2 = 6`)**:
Sharp characteristic-2 version using `theorem1_1_asymmetric_entropic_pfr_char2` (`C_2 = 6`). -/
theorem theoremA_scale_free_m1_effective_entropy_growth_char2 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ}
    [MeasurableSpace (TruncModule 2 1 M)] [DiscreteMeasurableSpace (TruncModule 2 1 M)]
    (hM : 1 ≤ M)
    {X Y : Ω → TruncModule 2 1 M}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {α_M γ : ℝ} (hα : α_M < 1) (hγ : 0 < γ)
    (hcoord : ∀ j : Fin M, coordCondH μ X j ≤ α_M * Real.log (2 : ℝ))
    (hY_ent : γ * ((M : ℝ) * Real.log (2 : ℝ)) ≤ H[Y ; μ]) :
    let C_2 : ℝ := 6
    let η : ℝ := γ * (1 - α_M) / (2 * (1 + 4 * C_2))
    let δ : ℝ := η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ))
    H[X + Y ; μ] - H[X ; μ] > δ * ((M : ℝ) * Real.log (2 : ℝ)) := by
  dsimp only
  set C_2 : ℝ := 6
  set η : ℝ := γ * (1 - α_M) / (2 * (1 + 4 * C_2))
  set δ : ℝ := η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hC_nonneg : 0 ≤ C_2 := by norm_num
  have hη_pos : 0 < η := div_pos (mul_pos hγ (sub_pos.mpr hα)) (by linarith)
  by_contra hle
  push Not at hle
  have hlogV : Real.log (Nat.card (TruncModule 2 1 M) : ℝ) = (M : ℝ) * Real.log (2 : ℝ) := by
    rw [truncModule_card 2 1 M, one_mul, Nat.cast_pow, Real.log_pow]
    norm_num
  have hadd : H[X + Y ; μ] - H[X ; μ] ≤
      η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) *
        Real.log (Nat.card (TruncModule 2 1 M) : ℝ) := by
    rw [hlogV]
    exact hle
  obtain ⟨H, ΩU, mΩU, μU, U, hμU, hU_meas, hUnif, _, hpart_ii_le, _, _, hpart_iii_lo, _⟩ :=
    theorem1_1_asymmetric_entropic_pfr_char2 hX hY hind hη_pos hadd
  exact theoremA_scale_free_m1_contradiction (p := 2) hM hX hα hγ hC_nonneg
    (by simpa using hcoord) (by simpa using hY_ent)
    rfl H hU_meas hUnif hpart_ii_le hpart_iii_lo

end ScaleFreeM1Growth

/-! ### Section 3: `N(K_0)`-Free Direct Block Averaging (`Lemma E`) -/

section DirectBlockAveraging

/-- Core exact-density averaging lemma on `J ⊆ Finset.range N_blk`: extracts a witness `j_star ∈ J`
with ZERO projective covering factor `N(K_0)` and ZERO sign assumptions on the error budgets. -/
private lemma lemmaE_direct_averaging_exact_q {N_blk : ℕ} (hN : 1 ≤ N_blk)
    {J : Finset ℕ} (hJ_sub : J ⊆ Finset.range N_blk)
    {b projRate kl : ℕ → ℝ}
    {mα c epsM epsConv klTotal : ℝ}
    (hc : 0 < c)
    (hJ_dens : c ≤ (J.card : ℝ) / (N_blk : ℝ))
    (havg : (∑ k ∈ Finset.range N_blk, b k) / (N_blk : ℝ) ≤ mα + epsM)
    (hcompl : ∀ k ∈ Finset.range N_blk \ J, mα - epsConv ≤ b k)
    (hgood : ∀ j ∈ J, projRate j + 1 - kl j ≤ b j)
    (hkl : (∑ j ∈ J, kl j) / (N_blk : ℝ) ≤ klTotal) :
    let q : ℝ := (J.card : ℝ) / (N_blk : ℝ)
    ∃ j_star ∈ J,
      mα ≥ projRate j_star + 1 - (epsM + (1 - q) * epsConv + klTotal) / q := by
  dsimp only
  set q : ℝ := (J.card : ℝ) / (N_blk : ℝ)
  have hN_pos : (0 : ℝ) < (N_blk : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hq_pos : 0 < q := lt_of_lt_of_le hc hJ_dens
  have hJ_card_pos : (0 : ℝ) < (J.card : ℝ) := by
    by_contra hle
    push Not at hle
    have hq_le : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hN_pos.le
    linarith
  have hJ_ne : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    simp [hemp] at hJ_card_pos
  -- Split `∑ k ∈ range N_blk, b k = (∑ j ∈ J, b j) + (∑ k ∈ range N_blk \ J, b k)`.
  have hsplit : ∑ k ∈ Finset.range N_blk, b k =
      (∑ j ∈ J, b j) + ∑ k ∈ Finset.range N_blk \ J, b k :=
    (Finset.sum_sdiff hJ_sub).symm.trans (add_comm _ _)
  have hcompl_card : ((Finset.range N_blk \ J).card : ℝ) = (N_blk : ℝ) - (J.card : ℝ) := by
    have hnat : (Finset.range N_blk \ J).card + J.card = N_blk := by
      rw [Finset.card_sdiff_add_card_eq_card hJ_sub, Finset.card_range]
    have hreal : ((Finset.range N_blk \ J).card : ℝ) + (J.card : ℝ) = (N_blk : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hcompl_sum : ((N_blk : ℝ) - (J.card : ℝ)) * (mα - epsConv) ≤
      ∑ k ∈ Finset.range N_blk \ J, b k := by
    calc
      ((N_blk : ℝ) - (J.card : ℝ)) * (mα - epsConv)
          = ∑ _k ∈ Finset.range N_blk \ J, (mα - epsConv) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcompl_card]
      _ ≤ ∑ k ∈ Finset.range N_blk \ J, b k := Finset.sum_le_sum hcompl
  have hgood_sum : (∑ j ∈ J, (projRate j + 1)) - ∑ j ∈ J, kl j ≤ ∑ j ∈ J, b j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hgood
  have havg_mul : ∑ k ∈ Finset.range N_blk, b k ≤ (N_blk : ℝ) * (mα + epsM) := by
    have h := (div_le_iff₀ hN_pos).mp havg
    linarith
  have hkl_mul : ∑ j ∈ J, kl j ≤ (N_blk : ℝ) * klTotal := by
    have h := (div_le_iff₀ hN_pos).mp hkl
    linarith
  -- Combine into an upper bound on `∑ j ∈ J, (projRate j + 1)`.
  have hsum_proj :
      ∑ j ∈ J, (projRate j + 1) ≤
        (J.card : ℝ) * (mα + (epsM + (1 - q) * epsConv + klTotal) / q) := by
    have hrhs_eq :
        (J.card : ℝ) * (mα + (epsM + (1 - q) * epsConv + klTotal) / q) =
          (J.card : ℝ) * mα + (N_blk : ℝ) * epsM +
            ((N_blk : ℝ) - (J.card : ℝ)) * epsConv + (N_blk : ℝ) * klTotal := by
      have hN_ne : (N_blk : ℝ) ≠ 0 := hN_pos.ne'
      have hJ_ne' : (J.card : ℝ) ≠ 0 := hJ_card_pos.ne'
      dsimp [q]
      field_simp [hN_ne, hJ_ne']
      ring
    rw [hrhs_eq]
    linarith [hsplit, hcompl_sum, hgood_sum, havg_mul, hkl_mul]
  -- Pigeonhole on the nonempty finite set `J`: some `j_star ∈ J` achieves at most the average!
  by_contra hall
  push Not at hall
  have hlt :
      ∑ _j ∈ J, (mα + (epsM + (1 - q) * epsConv + klTotal) / q) <
        ∑ j ∈ J, (projRate j + 1) := by
    refine Finset.sum_lt_sum_of_nonempty hJ_ne fun j hj => ?_
    have hj_lt := hall j hj
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

/-- **Lemma E — `N(K_0)`-Free Direct Block Averaging**:
Given `N_blk ≥ 1`, a subset `J ⊆ Finset.range N_blk` of density `|J| / N_blk ≥ c > 0`, and
block entropies `b k` satisfying global average `≤ mα + epsM`, off-`J` lower bound `≥ mα - epsConv`,
on-`J` lower bound `≥ projRate j + 1 - kl j`, and total KL budget `(∑ j ∈ J, kl j) / N_blk ≤ klTotal`
(with `0 ≤ epsM + epsConv + klTotal`), there exists **`j_star ∈ J` directly** (NO projective
covering factor `N(K_0)`!) such that
`mα ≥ projRate j_star + 1 - (epsM + (1 - c) * epsConv + klTotal) / c`. -/
theorem lemmaE_direct_averaging_no_covering {N_blk : ℕ} (hN : 1 ≤ N_blk)
    {J : Finset ℕ} (hJ_sub : J ⊆ Finset.range N_blk)
    {b projRate kl : ℕ → ℝ}
    {mα c epsM epsConv klTotal : ℝ}
    (hc : 0 < c)
    (hJ_dens : c ≤ (J.card : ℝ) / (N_blk : ℝ))
    (havg : (∑ k ∈ Finset.range N_blk, b k) / (N_blk : ℝ) ≤ mα + epsM)
    (hcompl : ∀ k ∈ Finset.range N_blk \ J, mα - epsConv ≤ b k)
    (hgood : ∀ j ∈ J, projRate j + 1 - kl j ≤ b j)
    (hkl : (∑ j ∈ J, kl j) / (N_blk : ℝ) ≤ klTotal)
    (herr_nonneg : 0 ≤ epsM + epsConv + klTotal) :
    ∃ j_star ∈ J,
      mα ≥ projRate j_star + 1 - (epsM + (1 - c) * epsConv + klTotal) / c := by
  obtain ⟨j_star, hj_star, hmα⟩ :=
    lemmaE_direct_averaging_exact_q hN hJ_sub hc hJ_dens havg hcompl hgood hkl
  refine ⟨j_star, hj_star, ?_⟩
  set q : ℝ := (J.card : ℝ) / (N_blk : ℝ)
  have hq_pos : 0 < q := lt_of_lt_of_le hc hJ_dens
  have hmono :
      (epsM + (1 - q) * epsConv + klTotal) / q ≤
        (epsM + (1 - c) * epsConv + klTotal) / c := by
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hc_ne : c ≠ 0 := hc.ne'
    have hrew_q : (epsM + (1 - q) * epsConv + klTotal) / q =
        (epsM + epsConv + klTotal) / q - epsConv := by
      field_simp [hq_ne]; ring
    have hrew_c : (epsM + (1 - c) * epsConv + klTotal) / c =
        (epsM + epsConv + klTotal) / c - epsConv := by
      field_simp [hc_ne]; ring
    rw [hrew_q, hrew_c]
    have hdiv : (epsM + epsConv + klTotal) / q ≤ (epsM + epsConv + klTotal) / c :=
      div_le_div_of_nonneg_left herr_nonneg hc hJ_dens
    linarith
  linarith

/-- **Lemma E Corollary (`3 * ε` Form)**:
When `epsM ≤ c * ε`, `epsConv ≤ c * ε`, and `klTotal ≤ c * ε` (for `0 ≤ ε`), direct averaging
yields `∃ j_star ∈ J, mα ≥ projRate j_star + 1 - 3 * ε` with ZERO `N(K_0)` covering loss. -/
theorem lemmaE_direct_averaging_three_eps {N_blk : ℕ} (hN : 1 ≤ N_blk)
    {J : Finset ℕ} (hJ_sub : J ⊆ Finset.range N_blk)
    {b projRate kl : ℕ → ℝ}
    {mα c epsM epsConv klTotal ε : ℝ}
    (hc : 0 < c) (hε : 0 ≤ ε)
    (hJ_dens : c ≤ (J.card : ℝ) / (N_blk : ℝ))
    (havg : (∑ k ∈ Finset.range N_blk, b k) / (N_blk : ℝ) ≤ mα + epsM)
    (hcompl : ∀ k ∈ Finset.range N_blk \ J, mα - epsConv ≤ b k)
    (hgood : ∀ j ∈ J, projRate j + 1 - kl j ≤ b j)
    (hkl : (∑ j ∈ J, kl j) / (N_blk : ℝ) ≤ klTotal)
    (hepsM : epsM ≤ c * ε) (hepsConv : epsConv ≤ c * ε) (hklTotal : klTotal ≤ c * ε) :
    ∃ j_star ∈ J, mα ≥ projRate j_star + 1 - 3 * ε := by
  obtain ⟨j_star, hj_star, hmα⟩ :=
    lemmaE_direct_averaging_exact_q hN hJ_sub hc hJ_dens havg hcompl hgood hkl
  refine ⟨j_star, hj_star, ?_⟩
  set q : ℝ := (J.card : ℝ) / (N_blk : ℝ)
  have hN_pos : (0 : ℝ) < (N_blk : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hq_pos : 0 < q := lt_of_lt_of_le hc hJ_dens
  have hq_le1 : q ≤ 1 := by
    have hcard_le : (J.card : ℝ) ≤ (N_blk : ℝ) := by
      have hnat : J.card ≤ N_blk := (Finset.card_le_card hJ_sub).trans_eq (Finset.card_range N_blk)
      exact_mod_cast hnat
    exact (div_le_one hN_pos).mpr hcard_le
  have hnum : epsM + (1 - q) * epsConv + klTotal ≤ 3 * ε * q := by
    have h1q_nonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq_le1
    have hconv_mul : (1 - q) * epsConv ≤ (1 - q) * (c * ε) :=
      mul_le_mul_of_nonneg_left hepsConv h1q_nonneg
    have hsum_le : epsM + (1 - q) * epsConv + klTotal ≤ (3 - q) * (c * ε) := by
      linarith
    have hc_le_q : (3 - q) * (c * ε) ≤ (3 - q) * (q * ε) := by
      have h3q_nonneg : 0 ≤ 3 - q := by linarith
      have hce : c * ε ≤ q * ε := mul_le_mul_of_nonneg_right hJ_dens hε
      exact mul_le_mul_of_nonneg_left hce h3q_nonneg
    have hdrop_q : (3 - q) * (q * ε) ≤ 3 * ε * q := by
      nlinarith [mul_nonneg hq_pos.le hε]
    linarith
  have hbound : (epsM + (1 - q) * epsConv + klTotal) / q ≤ 3 * ε :=
    (div_le_iff₀ hq_pos).mpr hnum
  linarith

end DirectBlockAveraging

/-! ### Section 4: `N(K_0)`-Free General-`m` Direct-Averaging Finite-Scale Saturation (`Theorem 1.5a`) -/

section GeneralMDirectAveraging

open Classical in
/-- **Theorem 1.5a — `N(K_0)`-Free General-`m` Finite-Scale Saturation via Direct Block Averaging**:
Replaces the projective covering `N`-bucket pigeonhole in
`theorem1_3a_general_m_saturation_finite_scale` with `lemmaE_direct_averaging_three_eps`, directly
producing a genuine block-`j_star` `𝒪_L`-line subslice `W_star` with
`m * α ≥ projRate j_star W_star + 1 - 3 * ε` and ZERO `N(K_0)` covering loss. -/
theorem theorem1_5a_general_m_direct_averaging_finite_scale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p m M K N_blk : ℕ} [Fact p.Prime]
    [MeasurableSpace (TruncModule p m M)] [DiscreteMeasurableSpace (TruncModule p m M)]
    (hm : 1 ≤ m) (hK : 1 ≤ K) (hN_blk : 1 ≤ N_blk) (hM : M = N_blk * K)
    {X Y : Ω → TruncModule p m M}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {A : Fin (2 * K + 1) → Ω → TruncModule p m M}
    (hA : ∀ ℓ, Measurable (A ℓ))
    (h_indep_AX : ∀ ℓ, IndepFun (A ℓ) X μ)
    (h_self_sim : ∀ ℓ, IdentDistrib X (A ℓ + (homPow (lambdaShift p m M) ℓ.1) ∘ X) μ μ)
    (projRate : Fin N_blk → AddSubgroup (TruncModule p m M) → ℝ)
    (hproj : ∀ (j' : Fin N_blk) (W : AddSubgroup (TruncModule p m M)),
      IsBlockOLLine p m M K N_blk j' W →
      blockFilt p m M K N_blk j'.succ ≤ W →
      W ≤ blockFilt p m M K N_blk j'.castSucc →
      Nat.card (W ⧸ (blockFilt p m M K N_blk j'.succ).addSubgroupOf W) = p ^ K →
      projRate j' W * ((K : ℝ) * Real.log (p : ℝ)) ≤
        H[QuotientAddGroup.mk' W ∘ X |
          QuotientAddGroup.mk' (blockFilt p m M K N_blk j'.castSucc) ∘ X ; μ])
    {η γ c α ε epsConv epsM : ℝ} (hη0 : 0 < η) (hε : 0 ≤ ε)
    (hc_eff_pos : 0 < c - 1 / (N_blk : ℝ))
    (hadd : H[X + Y ; μ] - H[X ; μ] ≤
      η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) * ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)))
    (hY_ent : γ * ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)) ≤ H[Y ; μ])
    (hc_le : c + 128 * (p : ℝ) ^ 3 * η ≤ γ)
    (hX_upper : H[X ; μ] ≤ ((m : ℝ) * α + epsM) * ((M : ℝ) * Real.log (p : ℝ)))
    (hsuperadd : ∀ j : Fin N_blk,
      ((m : ℝ) * α - epsConv) * ((K : ℝ) * Real.log (p : ℝ)) ≤
        H[QuotientAddGroup.mk' (blockFilt p m M K N_blk j.succ) ∘ X |
          QuotientAddGroup.mk' (blockFilt p m M K N_blk j.castSucc) ∘ X ; μ])
    (hepsConv_le : epsConv ≤ (c - 1 / (N_blk : ℝ)) * ε)
    (hkl_le : ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η * (m : ℝ) ≤
      (c - 1 / (N_blk : ℝ)) * ε)
    (hepsM_le : epsM ≤ (c - 1 / (N_blk : ℝ)) * ε) :
    ∃ (j_star : Fin N_blk) (W_star : AddSubgroup (TruncModule p m M)),
      IsBlockOLLine p m M K N_blk j_star W_star ∧
      blockFilt p m M K N_blk j_star.succ ≤ W_star ∧
      W_star ≤ blockFilt p m M K N_blk j_star.castSucc ∧
      Nat.card (W_star ⧸ (blockFilt p m M K N_blk j_star.succ).addSubgroupOf W_star) = p ^ K ∧
      (m : ℝ) * α ≥ projRate j_star W_star + 1 - 3 * ε := by
  set V_filt := blockFilt p m M K N_blk
  obtain ⟨H, hdens, hkl⟩ := pfr_iterated_kl_bound_on_truncModule hm hK hN_blk hM
    hX hY hind hA h_indep_AX h_self_sim hη0 hadd hY_ent hc_le
  set H_tilde := iteratedSubgroupSpan (lambdaShift p m M) H (2 * K)
  let S : Finset (Fin N_blk) := Finset.univ.filter fun j : Fin N_blk => gradedSlice V_filt H j ≠ ⊥
  let good : Finset (Fin N_blk) := Finset.univ.filter fun j' : Fin N_blk =>
    ∃ (j : Fin N_blk) (hj : j.val + 1 < N_blk), j' = ⟨j.val + 1, hj⟩ ∧ j ∈ S
  have hgood_card : c * (N_blk : ℝ) - 1 ≤ (good.card : ℝ) := by
    have hshift : (S.card : ℝ) - 1 ≤ (good.card : ℝ) := shifted_good_blocks_card_ge hN_blk S
    have hS : c * (N_blk : ℝ) ≤ (S.card : ℝ) := hdens
    linarith only [hshift, hS]
  have hex_W : ∀ j' ∈ good,
      ∃ W : AddSubgroup (TruncModule p m M),
        IsBlockOLLine p m M K N_blk j' W ∧
        V_filt j'.succ ≤ W ∧
        W ≤ filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ ∧
        Nat.card (W ⧸ (V_filt j'.succ).addSubgroupOf W) = p ^ K := by
    intro j' hj'
    rcases (Finset.mem_filter.mp hj').2 with ⟨j, hj, rfl, hjS⟩
    have hne : gradedSlice V_filt H j ≠ ⊥ := (Finset.mem_filter.mp hjS).2
    exact next_block_exact_OL_line_subgroup hM H j hj hne
  let W_of : Fin N_blk → AddSubgroup (TruncModule p m M) := fun j' =>
    if h : j' ∈ good then Classical.choose (hex_W j' h) else ⊥
  have hW_spec : ∀ j' (hj' : j' ∈ good),
      IsBlockOLLine p m M K N_blk j' (W_of j') ∧
      V_filt j'.succ ≤ W_of j' ∧
      W_of j' ≤ filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ ∧
      Nat.card (W_of j' ⧸ (V_filt j'.succ).addSubgroupOf (W_of j')) = p ^ K := by
    intro j' hj'
    have hWeq : W_of j' = Classical.choose (hex_W j' hj') := by simp [W_of, hj']
    rw [hWeq]
    exact Classical.choose_spec (hex_W j' hj')
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hp2))
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hN_blk_pos : (0 : ℝ) < (N_blk : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN_blk)
  have hKlogp_pos : 0 < (K : ℝ) * Real.log (p : ℝ) := mul_pos hK_pos hlogp_pos
  have hM_real : (M : ℝ) = (N_blk : ℝ) * (K : ℝ) := by exact_mod_cast hM
  have hMlogp_pos : 0 < (M : ℝ) * Real.log (p : ℝ) := by
    rw [hM_real]
    exact mul_pos (mul_pos hN_blk_pos hK_pos) hlogp_pos
  let H_blk : Fin N_blk → ℝ := fun j =>
    H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
      QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ]
  let KL_blk : Fin N_blk → ℝ := fun j =>
    Real.log (Nat.card (gradedSlice V_filt H_tilde j) : ℝ) -
      H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
        ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j.castSucc ⊔ V_filt j.succ) ∘ X,
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ ; μ]
  let J : Finset ℕ := good.image Fin.val
  have hJ_sub : J ⊆ Finset.range N_blk := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j', _, rfl⟩
    exact Finset.mem_range.mpr j'.isLt
  have hJ_card : J.card = good.card := Finset.card_image_of_injective good Fin.val_injective
  have hJ_dens : c - 1 / (N_blk : ℝ) ≤ (J.card : ℝ) / (N_blk : ℝ) := by
    rw [hJ_card]
    have hrew : c - 1 / (N_blk : ℝ) = (c * (N_blk : ℝ) - 1) / (N_blk : ℝ) := by
      field_simp [hN_blk_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hgood_card hN_blk_pos.le
  let b_fn : ℕ → ℝ := fun k =>
    if hk : k < N_blk then H_blk ⟨k, hk⟩ / ((K : ℝ) * Real.log (p : ℝ)) else 0
  let p_fn : ℕ → ℝ := fun k =>
    if hk : k < N_blk then projRate ⟨k, hk⟩ (W_of ⟨k, hk⟩) else 0
  let kl_fn : ℕ → ℝ := fun k =>
    if hk : k < N_blk then KL_blk ⟨k, hk⟩ / ((K : ℝ) * Real.log (p : ℝ)) else 0
  have htel : ∑ j : Fin N_blk, H_blk j = H[X ; μ] :=
    condEntropy_filtration_sum_eq V_filt (blockFilt_zero p m M K N_blk)
      (blockFilt_last p m M K N_blk hM) (blockFilt_antitone p m M K N_blk) hX
  have havg : (∑ k ∈ Finset.range N_blk, b_fn k) / (N_blk : ℝ) ≤ (m : ℝ) * α + epsM := by
    have hsum_b : ∑ k ∈ Finset.range N_blk, b_fn k =
        (∑ j : Fin N_blk, H_blk j) / ((K : ℝ) * Real.log (p : ℝ)) := by
      rw [Finset.sum_div]
      exact (Finset.sum_fin_eq_sum_range
        (fun j : Fin N_blk => H_blk j / ((K : ℝ) * Real.log (p : ℝ)))).symm
    rw [hsum_b, htel, div_div, show (K : ℝ) * Real.log (p : ℝ) * (N_blk : ℝ) =
      (M : ℝ) * Real.log (p : ℝ) by rw [hM_real]; ring]
    exact (div_le_iff₀ hMlogp_pos).mpr hX_upper
  have hcompl : ∀ k ∈ Finset.range N_blk \ J, (m : ℝ) * α - epsConv ≤ b_fn k := by
    intro k hk
    have hk_lt : k < N_blk := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
    dsimp only [b_fn]
    rw [dite_eq_left hk_lt]
    exact (le_div_iff₀ hKlogp_pos).mpr (hsuperadd ⟨k, hk_lt⟩)
  have hgood_pt : ∀ k ∈ J, p_fn k + 1 - kl_fn k ≤ b_fn k := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j', hj'_good, rfl⟩
    obtain ⟨hW_line, hW_lo, hW_hi, hW_card⟩ := hW_spec j' hj'_good
    have hG_le : filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ ≤ V_filt j'.castSucc :=
      sup_le inf_le_right (blockFilt_antitone p m M K N_blk (Fin.castSucc_le_succ j'))
    have hW_le_curr : W_of j' ≤ V_filt j'.castSucc := hW_hi.trans hG_le
    have hproj_j' :
        projRate j' (W_of j') * ((K : ℝ) * Real.log (p : ℝ)) ≤
          H[QuotientAddGroup.mk' (W_of j') ∘ X |
            QuotientAddGroup.mk' (V_filt j'.castSucc) ∘ X ; μ] :=
      hproj j' (W_of j') hW_line hW_lo hW_le_curr hW_card
    have hchain_j' := condEntropy_subgroup_chain_rule (μ := μ) (V_curr := V_filt j'.castSucc) hW_lo hX
    have hmono_j' := block_kl_deficit_mono_subslice (μ := μ) hW_lo hW_hi hG_le hX
    rw [hW_card, Nat.cast_pow, Real.log_pow,
      sup_quotient_card_eq_gradedSlice_card V_filt H_tilde j'] at hmono_j'
    have hraw :
        (projRate j' (W_of j') + 1) * ((K : ℝ) * Real.log (p : ℝ)) - KL_blk j' ≤ H_blk j' := by
      dsimp only [H_blk, KL_blk]
      linarith only [hproj_j', hchain_j', hmono_j']
    dsimp only [b_fn, p_fn, kl_fn]
    rw [dite_eq_left j'.isLt, dite_eq_left j'.isLt, dite_eq_left j'.isLt]
    have hdiv := div_le_div_of_nonneg_right hraw hKlogp_pos.le
    rw [sub_div, mul_div_cancel_right₀ _ hKlogp_pos.ne'] at hdiv
    exact hdiv
  have hkl_avg : (∑ k ∈ J, kl_fn k) / (N_blk : ℝ) ≤
      ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η * (m : ℝ) := by
    have hsum_kl_J : ∑ k ∈ J, kl_fn k =
        (∑ j' ∈ good, KL_blk j') / ((K : ℝ) * Real.log (p : ℝ)) := by
      rw [Finset.sum_image (fun _ _ _ _ h => Fin.val_injective h), Finset.sum_div]
      refine Finset.sum_congr rfl fun j' _ => ?_
      dsimp only [kl_fn]
      rw [dite_eq_left j'.isLt]
    have hsub_kl : ∑ j' ∈ good, KL_blk j' ≤
        ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η *
          ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good) ?_) hkl
      intro j _ _
      exact sub_nonneg.mpr (gradedSlice_condEntropy_le_log_card V_filt H_tilde j hX)
    rw [hsum_kl_J, div_div, show (K : ℝ) * Real.log (p : ℝ) * (N_blk : ℝ) =
      (M : ℝ) * Real.log (p : ℝ) by rw [hM_real]; ring]
    refine (div_le_iff₀ hMlogp_pos).mpr ?_
    have hrhs_eq :
        (((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η * (m : ℝ)) *
          ((M : ℝ) * Real.log (p : ℝ)) =
        ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η *
          ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)) := by ring
    rw [hrhs_eq]
    exact hsub_kl
  obtain ⟨k_star, hk_star_mem, hbound⟩ :=
    lemmaE_direct_averaging_three_eps hN_blk hJ_sub hc_eff_pos hε hJ_dens havg hcompl hgood_pt
      hkl_avg hepsM_le hepsConv_le hkl_le
  rcases Finset.mem_image.mp hk_star_mem with ⟨j_star, hj_star_good, rfl⟩
  obtain ⟨hW_line, hW_lo, hW_hi, hW_card⟩ := hW_spec j_star hj_star_good
  have hG_le : filtInter V_filt H_tilde j_star.castSucc ⊔ V_filt j_star.succ ≤
      V_filt j_star.castSucc :=
    sup_le inf_le_right (blockFilt_antitone p m M K N_blk (Fin.castSucc_le_succ j_star))
  have hW_le_curr : W_of j_star ≤ V_filt j_star.castSucc := hW_hi.trans hG_le
  have hp_eq : p_fn j_star.val = projRate j_star (W_of j_star) := by
    dsimp only [p_fn]
    rw [dite_eq_left j_star.isLt]
  rw [hp_eq] at hbound
  exact ⟨j_star, W_of j_star, hW_line, hW_lo, hW_le_curr, hW_card, hbound⟩

end GeneralMDirectAveraging

end CharpEntropyInverse
