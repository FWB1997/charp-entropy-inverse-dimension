module

public import CharpEntropyInverse.AsymmetricPFRInverse
public import CharpEntropyInverse.GradedFiltrationAndKL
public import Mathlib.Data.ZMod.Basic

/-!
# Positive-Characteristic Hochman Dimension & L-Subspace Saturation Assembly (Theorem 1.3)

This module assembles the finite-scale positive-characteristic Hochman saturation theorem
directly on the concrete `p`-torsion truncated polynomial module
`TruncModule p m M := Fin m → (Fin M → ZMod p) ≅ (𝔽_p[λ]/(λ^M))^m`, wiring together:

1. **Concrete Module, `λ`-Shift, and Exact Block Filtration**:
   - `TruncModule`, `truncModule_torsion`, `truncModule_card`
   - `lambdaShift`, `homPow_lambdaShift_apply`
   - `blockFilt`, `blockFilt_zero`, `blockFilt_last`, `blockFilt_antitone`,
     `gradedSlice_top_card`, `gradedSlice_card_le`
2. **Exact Zero-Loss `𝒪_L`-Line Fill and `m = 1` Full Block Fill**:
   - `next_block_exact_OL_line_subgroup`: Any nonzero `j`-th graded slice of `H` produces an
     explicit subgroup `W` with `V_{j+2} ≤ W ≤ (H̃ ⊓ V_{j+1}) ⊔ V_{j+2}` and exact index
     `[W : V_{j+2}] = p^K` (zero `O(1/K)` loss).
   - `next_block_exact_OL_line_fill`: Immediate corollary giving
     `p^K ≤ |gradedSlice V_filt H̃ (j + 1)|`.
   - `next_block_full_fill_m1`: For `m = 1`, the `(j + 1)`-th graded slice of `H̃` has
     cardinality `= p^K` and equals the full `(j + 1)`-th graded layer.
3. **Repaired Quantifier Cancellation (Section 4 Step D2)**:
   - `repaired_quantifier_averaging_step`
   - `repaired_quantifier_m1_contradiction`
4. **End-to-End Finite-Scale Assembly (Theorem 1.3b for `m = 1` and Theorem 1.3a for all `m ≥ 1`)**:
   - `block_kl_deficit_mono_subslice`: Subgroup-monotonicity of the block KL deficit across
     `V_{j'+1} ≤ W ≤ (H̃ ⊓ V_{j'}) ⊔ V_{j'+1} ≤ V_{j'}`.
   - `theorem1_3b_uniformizer_block_entropy_lower_bound`
   - `theorem1_3b_uniformizer_finite_scale_bootstrap`
   - `theorem1_3a_general_m_saturation_finite_scale` (non-vacuous `hproj` quantified strictly
     over exact rank-`K` block subslices `[W : V_{j'+1}] = p^K`)
   Wired directly to `theorem1_1_asymmetric_entropic_pfr_all_primes` (L1),
   `filtration_nonzero_slice_density`, `theorem1_1_iv_graded_filtration_decomposition_uniform`,
   and `lambda_propagation_iterated_kl` (L2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace CharpEntropyInverse

/-! ### Part 1: Concrete Truncated Module `R_M^m = (𝔽_p[λ]/(λ^M))^m`, `λ`-Shift, and Block Filtration -/

section TruncModuleBasics

/-- Concrete model for `R_M^m = (𝔽_p[λ]/(λ^M))^m`: `m`-tuples of `M`-truncated power series
over `ZMod p`. -/
abbrev TruncModule (p m M : ℕ) : Type := Fin m → (Fin M → ZMod p)

/-- Every element of `TruncModule p m M` is `p`-torsion. -/
theorem truncModule_torsion (p m M : ℕ) :
    ∀ v : TruncModule p m M, p • v = 0 := by
  intro v
  funext i t
  simp [Pi.smul_apply, nsmul_eq_mul]

/-- Exact cardinality `|TruncModule p m M| = p ^ (m * M)`. -/
theorem truncModule_card (p m M : ℕ) [NeZero p] :
    Nat.card (TruncModule p m M) = p ^ (m * M) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]

/-- Multiplication by the uniformizer `λ` on `TruncModule p m M`: shifts each series right
by one coordinate and inserts `0` at index `0`. -/
def lambdaShift (p m M : ℕ) : TruncModule p m M →+ TruncModule p m M where
  toFun v i t := if h : t.val = 0 then 0 else v i ⟨t.val - 1, by omega⟩
  map_zero' := by
    funext i t
    split_ifs <;> rfl
  map_add' u v := by
    funext i t
    change (if h : t.val = 0 then (0 : ZMod p) else u i ⟨t.val - 1, by omega⟩ + v i ⟨t.val - 1, by omega⟩) =
      (if h : t.val = 0 then 0 else u i ⟨t.val - 1, by omega⟩) +
      (if h : t.val = 0 then 0 else v i ⟨t.val - 1, by omega⟩)
    split_ifs <;> simp

/-- Explicit formula for the `ℓ`-fold iterate `λ^ℓ` on `TruncModule p m M`. -/
lemma homPow_lambdaShift_apply (p m M ℓ : ℕ) (v : TruncModule p m M) (i : Fin m) (t : Fin M) :
    homPow (lambdaShift p m M) ℓ v i t =
      if h : t.val < ℓ then 0 else v i ⟨t.val - ℓ, by omega⟩ := by
  induction ℓ generalizing t with
  | zero =>
    simp [homPow]
  | succ ℓ ih =>
    change (if h : t.val = 0 then 0 else homPow (lambdaShift p m M) ℓ v i ⟨t.val - 1, by omega⟩) =
      if h : t.val < ℓ + 1 then 0 else v i ⟨t.val - (ℓ + 1), by omega⟩
    by_cases ht0 : t.val = 0
    · simp [ht0]
    · simp only [ht0, ↓reduceDIte]
      rw [ih ⟨t.val - 1, by omega⟩]
      by_cases hlt : t.val < ℓ + 1
      · have hlt' : t.val - 1 < ℓ := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ t.val - 1 < ℓ := by omega
        simp only [hlt, hlt', ↓reduceDIte]
        congr 1
        exact Fin.ext (by dsimp; omega)

/-- The `j`-th descending block filtration subgroup: vectors vanishing on all coordinates
`t < j * K`. -/
def blockFiltSub (p m M K : ℕ) (j : ℕ) : AddSubgroup (TruncModule p m M) where
  carrier := {v | ∀ (i : Fin m) (t : Fin M), t.val < j * K → v i t = 0}
  add_mem' ha hb i t ht := by simp [ha i t ht, hb i t ht]
  zero_mem' _ _ _ := rfl
  neg_mem' ha i t ht := by simp [ha i t ht]

/-- `Fin (N_blk + 1)`-indexed descending block filtration on `TruncModule p m M`. -/
def blockFilt (p m M K N_blk : ℕ) : Fin (N_blk + 1) → AddSubgroup (TruncModule p m M) :=
  fun j => blockFiltSub p m M K j.val

lemma blockFilt_antitone (p m M K N_blk : ℕ) : Antitone (blockFilt p m M K N_blk) := by
  intro j₁ j₂ hle v hv i t ht
  exact hv i t (lt_of_lt_of_le ht (Nat.mul_le_mul_right K hle))

lemma blockFilt_zero (p m M K N_blk : ℕ) : blockFilt p m M K N_blk 0 = ⊤ := by
  ext v
  simp [blockFilt, blockFiltSub]

lemma blockFilt_last (p m M K N_blk : ℕ) (hM : M = N_blk * K) :
    blockFilt p m M K N_blk (Fin.last N_blk) = ⊥ := by
  ext v
  simp only [blockFilt, blockFiltSub, Fin.val_last, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, AddSubgroup.mem_bot]
  constructor
  · intro hv
    funext i t
    exact hv i t (by omega)
  · intro hv i t _
    simp [hv]

/-- Extracting the `j`-th block of `K` coordinates from `TruncModule p m M`. -/
def blockExtract (p m M K N_blk : ℕ) (hM : M = N_blk * K) (j : Fin N_blk) :
    TruncModule p m M →+ (Fin m → Fin K → ZMod p) where
  toFun v i s := v i ⟨j.val * K + s.val, by
    have hj : j.val + 1 ≤ N_blk := j.isLt
    calc j.val * K + s.val < j.val * K + K := Nat.add_lt_add_left s.isLt _
      _ = (j.val + 1) * K := by ring
      _ ≤ N_blk * K := Nat.mul_le_mul_right K hj
      _ = M := hM.symm⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Canonical isomorphism between the `j`-th filtration layer quotient `V_j / V_{j+1}` and
`Fin m → Fin K → ZMod p`. -/
noncomputable def blockLayerEquiv (p m M K N_blk : ℕ) (hM : M = N_blk * K) (j : Fin N_blk) :
    ((blockFilt p m M K N_blk j.castSucc) ⧸
      (blockFilt p m M K N_blk j.succ).addSubgroupOf (blockFilt p m M K N_blk j.castSucc)) ≃+
      (Fin m → Fin K → ZMod p) := by
  let V_filt := blockFilt p m M K N_blk
  let φ : V_filt j.castSucc →+ (Fin m → Fin K → ZMod p) :=
    (blockExtract p m M K N_blk hM j).comp (V_filt j.castSucc).subtype
  have hker : φ.ker = (V_filt j.succ).addSubgroupOf (V_filt j.castSucc) := by
    ext ⟨v, hv⟩
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, φ, AddMonoidHom.comp_apply,
      AddSubgroup.coe_subtype, blockExtract, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor
    · intro hblk i t ht
      have ht' : t.val < (j.val + 1) * K := ht
      by_cases hlt : t.val < j.val * K
      · exact hv i t hlt
      · have hs : t.val - j.val * K < K := by
          have : (j.val + 1) * K = j.val * K + K := by ring
          omega
        have hfun := congrFun (congrFun hblk i) ⟨t.val - j.val * K, hs⟩
        have heq : (⟨j.val * K + (t.val - j.val * K), by omega⟩ : Fin M) = t :=
          Fin.ext (by dsimp; omega)
        simpa [heq] using hfun
    · intro hsucc
      funext i s
      apply hsucc i ⟨j.val * K + s.val, _⟩
      have : (j.val + 1) * K = j.val * K + K := by ring
      dsimp
      omega
  have hsurj : Function.Surjective φ := by
    intro c
    let v : TruncModule p m M := fun i t =>
      if h : j.val * K ≤ t.val ∧ t.val < (j.val + 1) * K then
        c i ⟨t.val - j.val * K, by
          have : (j.val + 1) * K = j.val * K + K := by ring
          omega⟩
      else 0
    have hv : v ∈ V_filt j.castSucc := by
      intro i t ht
      have ht' : t.val < j.val * K := ht
      have hnot : ¬ (j.val * K ≤ t.val ∧ t.val < (j.val + 1) * K) := by omega
      simp [v, hnot]
    refine ⟨⟨v, hv⟩, ?_⟩
    funext i s
    change v i ⟨j.val * K + s.val, _⟩ = c i s
    have hcond : j.val * K ≤ j.val * K + s.val ∧ j.val * K + s.val < (j.val + 1) * K := by
      have : (j.val + 1) * K = j.val * K + K := by ring
      omega
    simp only [v, hcond, and_self, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp; omega)
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Layer quotient `V_j / V_{j+1}` (as used in `filtration_nonzero_slice_density`) has
cardinality `p ^ (m * K)`. -/
lemma blockFilt_layer_card (p m M K N_blk : ℕ) [NeZero p]
    (hM : M = N_blk * K) (j : Fin N_blk) :
    Nat.card ((blockFilt p m M K N_blk j.castSucc) ⧸
      (blockFilt p m M K N_blk j.succ).addSubgroupOf (blockFilt p m M K N_blk j.castSucc)) =
      p ^ (m * K) := by
  rw [Nat.card_congr (blockLayerEquiv p m M K N_blk hM j).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]

/-- Each full graded block layer `V_j / V_{j+1}` has cardinality `p ^ (m * K)`. -/
theorem gradedSlice_top_card (p m M K N_blk : ℕ) [NeZero p]
    (hM : M = N_blk * K) (j : Fin N_blk) :
    Nat.card (gradedSlice (blockFilt p m M K N_blk) ⊤ j) = p ^ (m * K) := by
  let V_filt := blockFilt p m M K N_blk
  let ψ : V_filt j.castSucc →+ TruncModule p m M ⧸ V_filt j.succ :=
    (QuotientAddGroup.mk' (V_filt j.succ)).comp (V_filt j.castSucc).subtype
  have hker : ψ.ker = (V_filt j.succ).addSubgroupOf (V_filt j.castSucc) := by
    ext ⟨x, hx⟩
    simp [ψ, AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, QuotientAddGroup.eq_zero_iff]
  have hrange : ψ.range = gradedSlice V_filt ⊤ j := by
    ext y
    change (∃ a : V_filt j.castSucc, QuotientAddGroup.mk' (V_filt j.succ) a.1 = y) ↔
      ∃ x ∈ filtInter V_filt ⊤ j.castSucc, QuotientAddGroup.mk' (V_filt j.succ) x = y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, ⟨trivial, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.2⟩, rfl⟩
  have e := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    ((QuotientAddGroup.quotientKerEquivRange ψ).trans (AddEquiv.addSubgroupCongr hrange))
  rw [← Nat.card_congr e.toEquiv]
  exact blockFilt_layer_card p m M K N_blk hM j

/-- Any subgroup's `j`-th graded slice is contained in the full `j`-th graded layer. -/
lemma gradedSlice_le_top {V : Type*} [AddCommGroup V] {N : ℕ}
    (V_filt : Fin (N + 1) → AddSubgroup V) (H : AddSubgroup V) (j : Fin N) :
    gradedSlice V_filt H j ≤ gradedSlice V_filt ⊤ j := by
  refine AddSubgroup.map_mono ?_
  exact inf_le_inf_right _ le_top

/-- Every graded slice `H_j` of any subgroup `H ≤ TruncModule p m M` has cardinality
`≤ p ^ (m * K)`. -/
theorem gradedSlice_card_le (p m M K N_blk : ℕ) [NeZero p]
    (hM : M = N_blk * K) (H : AddSubgroup (TruncModule p m M)) (j : Fin N_blk) :
    Nat.card (gradedSlice (blockFilt p m M K N_blk) H j) ≤ p ^ (m * K) := by
  rw [← gradedSlice_top_card p m M K N_blk hM j]
  exact Nat.card_mono (Set.toFinite _) (gradedSlice_le_top (blockFilt p m M K N_blk) H j)

end TruncModuleBasics

/-! ### Part 2: Exact Zero-Loss `𝒪_L`-Line Fill and `m = 1` Full Block Fill -/

section ExactOLLineFill

/-- Elementary right-cancellation in `ZMod p` for prime `p`. -/
lemma zmod_mul_right_cancel {p : ℕ} [Fact p.Prime] {a b x : ZMod p}
    (hx : x ≠ 0) (hab : a * x = b * x) : a = b := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsub : (a - b) * x = 0 := by rw [sub_mul, hab, sub_self]
  have hdvd : p ∣ ((a - b).val * x.val) := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hsub
  have hx_not_dvd : ¬ p ∣ x.val := by
    intro h
    apply hx
    have h0 : ((x.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    simpa [ZMod.natCast_zmod_val] using h0
  have hab_dvd : p ∣ (a - b).val := (hp.dvd_mul.mp hdvd).resolve_right hx_not_dvd
  have hab0 : a - b = 0 := by
    have h0 : (((a - b).val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hab_dvd
    simpa [ZMod.natCast_zmod_val] using h0
  exact sub_eq_zero.mp hab0

/-- Helper: if `H_j ≠ ⊥`, there exists `h ∈ H ∩ V_j` with an earliest nonzero coordinate
at slot `j * K + s₀` (`s₀ < K`) in some component `i₀ : Fin m`. -/
lemma exists_earliest_nonzero_in_slice {p m M K N_blk : ℕ}
    (hM : M = N_blk * K) (H : AddSubgroup (TruncModule p m M))
    (j : Fin N_blk) (hne : gradedSlice (blockFilt p m M K N_blk) H j ≠ ⊥) :
    ∃ (h : TruncModule p m M) (s₀ : ℕ) (_ : s₀ < K) (i₀ : Fin m)
      (ht₀ : j.val * K + s₀ < M),
      h ∈ H ∧
      h i₀ ⟨j.val * K + s₀, ht₀⟩ ≠ 0 ∧
      ∀ (i : Fin m) (t : Fin M), t.val < j.val * K + s₀ → h i t = 0 := by
  have hex_h : ∃ h ∈ filtInter (blockFilt p m M K N_blk) H j.castSucc,
      h ∉ blockFilt p m M K N_blk j.succ := by
    by_contra hall
    push Not at hall
    apply hne
    rw [eq_bot_iff]
    rintro y ⟨h, hh, rfl⟩
    rw [AddSubgroup.mem_bot, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact hall h hh
  obtain ⟨h, hh, hnot⟩ := hex_h
  have hex_coord : ∃ (i : Fin m) (t : Fin M), t.val < (j.val + 1) * K ∧ h i t ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨i₁, t₁, ht₁_lt, ht₁_ne⟩ := hex_coord
  have ht₁_ge : j.val * K ≤ t₁.val := by
    by_contra hlt
    push Not at hlt
    exact ht₁_ne (hh.2 i₁ t₁ hlt)
  let P : ℕ → Prop := fun s =>
    ∃ (hs : j.val * K + s < M) (i : Fin m), h i ⟨j.val * K + s, hs⟩ ≠ 0
  have hP_ex : ∃ s, P s := by
    refine ⟨t₁.val - j.val * K, ?_, i₁, ?_⟩
    · omega
    · convert ht₁_ne using 2
      exact Fin.ext (by dsimp; omega)
  classical
  let s₀ := Nat.find hP_ex
  obtain ⟨ht₀, i₀, hi₀⟩ := Nat.find_spec hP_ex
  have hs₀_le : s₀ ≤ t₁.val - j.val * K := by
    apply Nat.find_min' hP_ex
    refine ⟨by omega, i₁, ?_⟩
    convert ht₁_ne using 2
    exact Fin.ext (by dsimp; omega)
  have hs₀ : s₀ < K := by
    have : (j.val + 1) * K = j.val * K + K := by ring
    omega
  refine ⟨h, s₀, hs₀, i₀, ht₀, hh.1, hi₀, ?_⟩
  intro i t ht
  by_cases hlt : t.val < j.val * K
  · exact hh.2 i t hlt
  · by_contra hne0
    have hlt_s₀ : t.val - j.val * K < s₀ := by omega
    have hnotP := Nat.find_min hP_ex hlt_s₀
    apply hnotP
    refine ⟨by omega, i, ?_⟩
    convert hne0 using 2
    exact Fin.ext (by dsimp; omega)

/-- Helper: `n % p` and `n` act identically by `nsmul` on any `p`-torsion `TruncModule p m M`. -/
private lemma mod_nsmul_truncModule {p m M : ℕ} (n : ℕ) (v : TruncModule p m M) :
    (n % p) • v = n • v := by
  have hdiv := Nat.div_add_mod n p
  conv_rhs =>
    rw [← hdiv, add_nsmul, mul_comm p (n / p), mul_nsmul, truncModule_torsion, zero_add]

/-- Composition law for iterated additive homomorphisms: `f^{a + b} v = f^b (f^a v)`. -/
private lemma homPow_add {V : Type*} [AddCommGroup V] (f : V →+ V) (a b : ℕ) (v : V) :
    homPow f (a + b) v = homPow f b (homPow f a v) := by
  induction b with
  | zero => simp [homPow]
  | succ b ih =>
    change f (homPow f (a + b) v) = f (homPow f b (homPow f a v))
    rw [ih]

/-- A subgroup `W ≤ TruncModule p m M` is a block-`j'` `𝒪_L`-line subslice if it is
generated modulo `V_{j'+1}` by the `K` consecutive `λ`-shifts `λ^b v₀` (`0 ≤ b < K`)
of a single primitive vector `v₀ ∈ V_{j'}` (whose leading coordinate at index `j' * K`
is nonzero in some coordinate `i₀ : Fin m`). Every such `W` corresponds to an exact
`1`-dimensional `𝒪_L`-line `π_K(𝒪_L · v₀)` in block `j'`. -/
def IsBlockOLLine (p m M K N_blk : ℕ) (j' : Fin N_blk)
    (W : AddSubgroup (TruncModule p m M)) : Prop :=
  ∃ (v₀ : TruncModule p m M),
    v₀ ∈ blockFilt p m M K N_blk j'.castSucc ∧
    (∃ (i₀ : Fin m) (ht₀ : j'.val * K < M), v₀ i₀ ⟨j'.val * K, ht₀⟩ ≠ 0) ∧
    W = (AddSubgroup.closure (Set.range fun b : Fin K => homPow (lambdaShift p m M) b.val v₀)) ⊔
      blockFilt p m M K N_blk j'.succ

/-- **Explicit Exact Rank-`K` `𝒪_L`-Line Subslice**:
In `TruncModule p m M` (`p` prime, `M = N_blk * K`), if the `j`-th graded slice of `H` is
nonzero (`j + 1 < N_blk`), then there exists an explicit block-`(j + 1)` `𝒪_L`-line subgroup
`W ≤ TruncModule p m M` satisfying `IsBlockOLLine p m M K N_blk j' W`,
`V_{j'+1} ≤ W ≤ (H̃ ⊓ V_{j'}) ⊔ V_{j'+1}`, and exact index
`Nat.card (W ⧸ V_{j'+1}.addSubgroupOf W) = p ^ K` (zero `O(1/K)` loss). -/
theorem next_block_exact_OL_line_subgroup {p m M K N_blk : ℕ} [Fact p.Prime]
    (hM : M = N_blk * K) (H : AddSubgroup (TruncModule p m M))
    (j : Fin N_blk) (hj : j.val + 1 < N_blk)
    (hne : gradedSlice (blockFilt p m M K N_blk) H j ≠ ⊥) :
    let V_filt := blockFilt p m M K N_blk
    let H_tilde := iteratedSubgroupSpan (lambdaShift p m M) H (2 * K)
    let j' : Fin N_blk := ⟨j.val + 1, hj⟩
    ∃ W : AddSubgroup (TruncModule p m M),
      IsBlockOLLine p m M K N_blk j' W ∧
      V_filt j'.succ ≤ W ∧
      W ≤ filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ ∧
      Nat.card (W ⧸ (V_filt j'.succ).addSubgroupOf W) = p ^ K := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  dsimp only
  let V_filt := blockFilt p m M K N_blk
  let f := lambdaShift p m M
  let H_tilde := iteratedSubgroupSpan f H (2 * K)
  let j' : Fin N_blk := ⟨j.val + 1, hj⟩
  obtain ⟨h, s₀, hs₀, i₀, ht₀, hhH, hh_ne, hh_zero⟩ :=
    exists_earliest_nonzero_in_slice hM H j hne
  let a₀ : ℕ := K - s₀
  have ha₀_le : a₀ ≤ K := Nat.sub_le K s₀
  have hshift_eq : (j.val * K + s₀) + a₀ = (j.val + 1) * K := by
    have : (j.val + 1) * K = j.val * K + K := by ring
    omega
  have hterm_mem_Htilde : ∀ b : Fin K, homPow f (a₀ + b.val) h ∈ H_tilde := by
    intro b
    have hle : a₀ + b.val < 2 * K + 1 := by omega
    refine le_iSup (fun ℓ : Fin (2 * K + 1) => H.map (homPow f ℓ.1)) ⟨a₀ + b.val, hle⟩ ?_
    exact ⟨h, hhH, rfl⟩
  have hterm_mem_Vj' : ∀ b : Fin K,
      homPow f (a₀ + b.val) h ∈ V_filt j'.castSucc := by
    intro b i t ht
    rw [homPow_lambdaShift_apply]
    split_ifs with hlt
    · rfl
    · apply hh_zero i ⟨t.val - (a₀ + b.val), by omega⟩
      change t.val - (a₀ + b.val) < j.val * K + s₀
      have ht' : t.val < (j.val + 1) * K := ht
      omega
  let ψ : (Fin K → ZMod p) →+ TruncModule p m M :=
    { toFun := fun c => ∑ b : Fin K, (c b).val • homPow f (a₀ + b.val) h
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Pi.add_apply, ZMod.val_add, mod_nsmul_truncModule, add_nsmul] }
  have hψ_mem : ∀ c, ψ c ∈ filtInter V_filt H_tilde j'.castSucc := by
    intro c
    refine ⟨?_, ?_⟩
    · change ∑ b : Fin K, (c b).val • homPow f (a₀ + b.val) h ∈ H_tilde
      refine AddSubgroup.sum_mem H_tilde fun b _ => ?_
      exact H_tilde.nsmul_mem (hterm_mem_Htilde b) (c b).val
    · change ∑ b : Fin K, (c b).val • homPow f (a₀ + b.val) h ∈ V_filt j'.castSucc
      refine AddSubgroup.sum_mem (V_filt j'.castSucc) fun b _ => ?_
      exact (V_filt j'.castSucc).nsmul_mem (hterm_mem_Vj' b) (c b).val
  have hψ_inj_mod : ∀ c₁ c₂ : Fin K → ZMod p,
      QuotientAddGroup.mk' (V_filt j'.succ) (ψ c₁) =
        QuotientAddGroup.mk' (V_filt j'.succ) (ψ c₂) → c₁ = c₂ := by
    intro c₁ c₂ hq
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hq
    have hdiff_zero : ∀ (t : Fin M), t.val < (j.val + 2) * K →
        ψ c₁ i₀ t = ψ c₂ i₀ t := by
      intro t ht
      have h0 : (-ψ c₁ + ψ c₂) i₀ t = 0 := hq i₀ t ht
      simp only [Pi.add_apply, Pi.neg_apply] at h0
      exact (neg_add_eq_zero.mp h0)
    have hcoord : ∀ r : ℕ, (hr : r < K) → c₁ ⟨r, hr⟩ = c₂ ⟨r, hr⟩ := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr
        have ht_r_lt : (j.val + 1) * K + r < M := by
          have hj2 : j.val + 2 ≤ N_blk := hj
          have h1 : (j.val + 1) * K + K = (j.val + 2) * K := by ring
          calc (j.val + 1) * K + r < (j.val + 1) * K + K := Nat.add_lt_add_left hr _
            _ = (j.val + 2) * K := h1
            _ ≤ N_blk * K := Nat.mul_le_mul_right K hj2
            _ = M := hM.symm
        let t_r : Fin M := ⟨(j.val + 1) * K + r, ht_r_lt⟩
        have ht_r_blk : t_r.val < (j.val + 2) * K := by
          have : (j.val + 1) * K + K = (j.val + 2) * K := by ring
          dsimp [t_r]; omega
        have heval := hdiff_zero t_r ht_r_blk
        have hψ_eval : ∀ c : Fin K → ZMod p,
            ψ c i₀ t_r = ∑ b : Fin K,
              (if b.val ≤ r then
                ((c b).val : ZMod p) * homPow f (a₀ + b.val) h i₀ t_r
              else 0) := by
          intro c
          simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul]
          split_ifs with hbr
          · rfl
          · rw [homPow_lambdaShift_apply]
            split_ifs with hlt
            · simp
            · have ht_r_val : t_r.val = (j.val + 1) * K + r := rfl
              have h0 : h i₀ ⟨t_r.val - (a₀ + b.val), by omega⟩ = 0 := by
                apply hh_zero i₀ ⟨t_r.val - (a₀ + b.val), by omega⟩
                change t_r.val - (a₀ + b.val) < j.val * K + s₀
                omega
              simp [h0]
        rw [hψ_eval c₁, hψ_eval c₂] at heval
        let rFin : Fin K := ⟨r, hr⟩
        have hsplit : ∀ c : Fin K → ZMod p,
            (∑ b : Fin K, if b.val ≤ r then
                ((c b).val : ZMod p) * homPow f (a₀ + b.val) h i₀ t_r else 0) =
              c rFin * h i₀ ⟨j.val * K + s₀, ht₀⟩ +
              ∑ b ∈ Finset.univ.erase rFin, if b.val ≤ r then
                ((c b).val : ZMod p) * homPow f (a₀ + b.val) h i₀ t_r else 0 := by
          intro c
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
          congr 1
          have hle_r : rFin.val ≤ r := le_rfl
          simp only [hle_r, ↓reduceIte, ZMod.natCast_zmod_val]
          congr 1
          rw [homPow_lambdaShift_apply]
          have hnotlt : ¬ t_r.val < a₀ + rFin.val := by dsimp [t_r, rFin]; omega
          simp only [hnotlt, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp [t_r, rFin]; omega)
        rw [hsplit c₁, hsplit c₂] at heval
        have hrest_eq :
            (∑ b ∈ Finset.univ.erase rFin, if b.val ≤ r then
                ((c₁ b).val : ZMod p) * homPow f (a₀ + b.val) h i₀ t_r else 0) =
            (∑ b ∈ Finset.univ.erase rFin, if b.val ≤ r then
                ((c₂ b).val : ZMod p) * homPow f (a₀ + b.val) h i₀ t_r else 0) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          split_ifs with hbr
          · have hne_r : b ≠ rFin := (Finset.mem_erase.mp hb).1
            have hlt_r : b.val < r := by
              have : b.val ≠ r := fun h => hne_r (Fin.ext h)
              omega
            have hceq : c₁ b = c₂ b := by
              simpa using ih b.val hlt_r b.isLt
            rw [hceq]
          · rfl
        rw [hrest_eq] at heval
        have hmul_eq : c₁ rFin * h i₀ ⟨j.val * K + s₀, ht₀⟩ =
            c₂ rFin * h i₀ ⟨j.val * K + s₀, ht₀⟩ := add_right_cancel heval
        exact zmod_mul_right_cancel hh_ne hmul_eq
    funext ⟨r, hr⟩
    exact hcoord r hr
  let W : AddSubgroup (TruncModule p m M) := ψ.range ⊔ V_filt j'.succ
  have hW_lo : V_filt j'.succ ≤ W := le_sup_right
  have hW_hi : W ≤ filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ := by
    refine sup_le ?_ le_sup_right
    rintro _ ⟨c, rfl⟩
    exact AddSubgroup.mem_sup_left (hψ_mem c)
  let θ : (Fin K → ZMod p) → W ⧸ (V_filt j'.succ).addSubgroupOf W := fun c =>
    QuotientAddGroup.mk' ((V_filt j'.succ).addSubgroupOf W)
      ⟨ψ c, AddSubgroup.mem_sup_left ⟨c, rfl⟩⟩
  have hθ_bij : Function.Bijective θ := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ hEq
      dsimp only [θ] at hEq
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hEq
      have hmem : -ψ c₁ + ψ c₂ ∈ V_filt j'.succ := hEq
      apply hψ_inj_mod c₁ c₂
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      exact hmem
    · intro q
      obtain ⟨⟨w, hw⟩, rfl⟩ := QuotientAddGroup.mk'_surjective ((V_filt j'.succ).addSubgroupOf W) q
      obtain ⟨u, ⟨c, rfl⟩, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hw
      refine ⟨c, ?_⟩
      dsimp only [θ]
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      change -ψ c + (ψ c + v) ∈ V_filt j'.succ
      simpa using hv
  have hcard : Nat.card (W ⧸ (V_filt j'.succ).addSubgroupOf W) = p ^ K := by
    rw [← Nat.card_congr (Equiv.ofBijective θ hθ_bij),
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hK_pos : 0 < K := Nat.zero_lt_of_lt hs₀
  let v₀ : TruncModule p m M := homPow f a₀ h
  have hv₀_mem : v₀ ∈ V_filt j'.castSucc := by
    simpa [v₀] using hterm_mem_Vj' ⟨0, hK_pos⟩
  have hht₀' : j'.val * K < M := by
    have h1 : j'.val + 1 ≤ N_blk := j'.isLt
    calc j'.val * K < j'.val * K + K := Nat.lt_add_of_pos_right hK_pos
      _ = (j'.val + 1) * K := by ring
      _ ≤ N_blk * K := Nat.mul_le_mul_right K h1
      _ = M := hM.symm
  have hv₀_ne : v₀ i₀ ⟨j'.val * K, hht₀'⟩ ≠ 0 := by
    have hnotlt : ¬ j'.val * K < a₀ := by dsimp [j']; omega
    have hidx : (⟨j'.val * K - a₀, by omega⟩ : Fin M) = ⟨j.val * K + s₀, ht₀⟩ :=
      Fin.ext (by dsimp [j']; omega)
    simpa [v₀, f, homPow_lambdaShift_apply, hnotlt, hidx] using hh_ne
  have hrange_eq : ψ.range =
      AddSubgroup.closure (Set.range fun b : Fin K => homPow f b.val v₀) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      change ∑ b : Fin K, (c b).val • homPow f (a₀ + b.val) h ∈ _
      refine AddSubgroup.sum_mem _ fun b _ => ?_
      refine AddSubgroup.nsmul_mem _ ?_ (c b).val
      rw [homPow_add]
      exact AddSubgroup.subset_closure ⟨b, rfl⟩
    · refine (AddSubgroup.closure_le ψ.range).mpr ?_
      rintro _ ⟨b₀, rfl⟩
      refine ⟨fun b => if b = b₀ then (1 : ZMod p) else 0, ?_⟩
      change ∑ b : Fin K, ((if b = b₀ then (1 : ZMod p) else 0).val) • homPow f (a₀ + b.val) h =
        homPow f b₀.val v₀
      have h1_lt : 1 < p := (Fact.out : p.Prime).one_lt
      have hval1 : (1 : ZMod p).val = 1 := @ZMod.val_one p ⟨h1_lt⟩
      rw [Finset.sum_eq_single b₀]
      · simp [hval1, v₀, homPow_add]
      · intro b _ hne_b
        simp [hne_b]
      · intro hb0
        exact absurd (Finset.mem_univ b₀) hb0
  have hW_line : IsBlockOLLine p m M K N_blk j' W :=
    ⟨v₀, hv₀_mem, ⟨i₀, hht₀', hv₀_ne⟩, by simp [W, hrange_eq, f, V_filt]⟩
  exact ⟨W, hW_line, hW_lo, hW_hi, hcard⟩

/-- **Exact Zero-Loss `𝒪_L`-Line Fill**:
In `TruncModule p m M` (`p` prime, `M = N_blk * K`), if the `j`-th graded slice of `H` is
nonzero (`j + 1 < N_blk`), then the `(j + 1)`-th graded slice of the `2K`-iterated shift span
`H̃ := iteratedSubgroupSpan (lambdaShift p m M) H (2 * K)` contains an `𝔽_p`-subspace of
cardinality **at least `p ^ K`** (zero `O(1/K)` loss). Immediate corollary of
`next_block_exact_OL_line_subgroup`. -/
theorem next_block_exact_OL_line_fill {p m M K N_blk : ℕ} [Fact p.Prime]
    (hM : M = N_blk * K) (H : AddSubgroup (TruncModule p m M))
    (j : Fin N_blk) (hj : j.val + 1 < N_blk)
    (hne : gradedSlice (blockFilt p m M K N_blk) H j ≠ ⊥) :
    p ^ K ≤ Nat.card (gradedSlice (blockFilt p m M K N_blk)
      (iteratedSubgroupSpan (lambdaShift p m M) H (2 * K)) ⟨j.val + 1, hj⟩) := by
  let V_filt := blockFilt p m M K N_blk
  let H_tilde := iteratedSubgroupSpan (lambdaShift p m M) H (2 * K)
  let j' : Fin N_blk := ⟨j.val + 1, hj⟩
  obtain ⟨W, _, _, hW_hi, hW_card⟩ := next_block_exact_OL_line_subgroup hM H j hj hne
  let φ : W →+ TruncModule p m M ⧸ V_filt j'.succ :=
    (QuotientAddGroup.mk' (V_filt j'.succ)).comp W.subtype
  have hker : φ.ker = (V_filt j'.succ).addSubgroupOf W := by
    ext ⟨x, hx⟩
    simp [φ, AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, QuotientAddGroup.eq_zero_iff]
  have hrange_le : φ.range ≤ gradedSlice V_filt H_tilde j' := by
    rintro y ⟨⟨w, hw⟩, rfl⟩
    obtain ⟨k, hk, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp (hW_hi hw)
    refine ⟨k, hk, ?_⟩
    change QuotientAddGroup.mk' (V_filt j'.succ) k = QuotientAddGroup.mk' (V_filt j'.succ) (k + v)
    have hv0 : QuotientAddGroup.mk' (V_filt j'.succ) v = 0 :=
      (QuotientAddGroup.eq_zero_iff v).mpr hv
    rw [map_add, hv0, add_zero]
  have hcard_range : Nat.card φ.range = p ^ K := by
    have e := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivRange φ)
    rw [← Nat.card_congr e.toEquiv, hW_card]
  rw [← hcard_range]
  exact Nat.card_mono (Set.toFinite _) hrange_le

/-- **Full Block Fill for `m = 1`**:
When `m = 1` and the `j`-th graded slice of `H` is nonzero (`j + 1 < N_blk`), the
`(j + 1)`-th graded slice of `H̃ := iteratedSubgroupSpan (lambdaShift p 1 M) H (2 * K)`
has cardinality **exactly `p ^ K`** and fills the entire `(j + 1)`-th graded layer
(`gradedSlice ... H̃ j' = gradedSlice ... ⊤ j'`, equivalently `K'_{j'} ⊔ V_{j'+1} = V_{j'}`). -/
theorem next_block_full_fill_m1 {p M K N_blk : ℕ} [Fact p.Prime]
    (hM : M = N_blk * K) (H : AddSubgroup (TruncModule p 1 M))
    (j : Fin N_blk) (hj : j.val + 1 < N_blk)
    (hne : gradedSlice (blockFilt p 1 M K N_blk) H j ≠ ⊥) :
    let V_filt := blockFilt p 1 M K N_blk
    let H_tilde := iteratedSubgroupSpan (lambdaShift p 1 M) H (2 * K)
    let j' : Fin N_blk := ⟨j.val + 1, hj⟩
    Nat.card (gradedSlice V_filt H_tilde j') = p ^ K ∧
      gradedSlice V_filt H_tilde j' = gradedSlice V_filt ⊤ j' ∧
      filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ = V_filt j'.castSucc := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  dsimp only
  set V_filt := blockFilt p 1 M K N_blk
  set H_tilde := iteratedSubgroupSpan (lambdaShift p 1 M) H (2 * K)
  set j' : Fin N_blk := ⟨j.val + 1, hj⟩
  have hlo : p ^ K ≤ Nat.card (gradedSlice V_filt H_tilde j') :=
    next_block_exact_OL_line_fill hM H j hj hne
  have hhi : Nat.card (gradedSlice V_filt H_tilde j') ≤ p ^ K := by
    simpa [one_mul] using gradedSlice_card_le p 1 M K N_blk hM H_tilde j'
  have hcard : Nat.card (gradedSlice V_filt H_tilde j') = p ^ K := le_antisymm hhi hlo
  have htop_card : Nat.card (gradedSlice V_filt ⊤ j') = p ^ K := by
    simpa [one_mul] using gradedSlice_top_card p 1 M K N_blk hM j'
  have hle : gradedSlice V_filt H_tilde j' ≤ gradedSlice V_filt ⊤ j' :=
    gradedSlice_le_top V_filt H_tilde j'
  have heq_slice : gradedSlice V_filt H_tilde j' = gradedSlice V_filt ⊤ j' := by
    apply SetLike.ext'
    exact Set.eq_of_subset_of_ncard_le hle (by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      change Nat.card (gradedSlice V_filt ⊤ j') ≤ Nat.card (gradedSlice V_filt H_tilde j')
      omega) (Set.toFinite _)
  have heq_sup : filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ = V_filt j'.castSucc := by
    apply le_antisymm
    · exact sup_le inf_le_right (blockFilt_antitone p 1 M K N_blk (Fin.castSucc_le_succ j'))
    · intro v hv
      have hmem_top : QuotientAddGroup.mk' (V_filt j'.succ) v ∈ gradedSlice V_filt ⊤ j' :=
        ⟨v, ⟨trivial, hv⟩, rfl⟩
      rw [← heq_slice] at hmem_top
      obtain ⟨u, hu, huv⟩ := hmem_top
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at huv
      have hdecomp : v = u + (-u + v) := by abel
      rw [hdecomp]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hu) (AddSubgroup.mem_sup_right huv)
  exact ⟨hcard, heq_slice, heq_sup⟩

end ExactOLLineFill

/-! ### Part 3: Repaired Quantifier Cancellation (Section 4 Step D2) -/

section RepairedQuantifierCancellation

/-- **Repaired Quantifier Cancellation Lemma (Step D2)**:
Eliminates the circularity in the quantifier chain: once `epsConv`, `klAvg`, and `epsM` are
each bounded by `(c / N) * ε` (chosen AFTER `c` and `N`), dividing by `c / N > 0` yields the
exact bound `m * α ≥ projRate + 1 - 3 * ε`. -/
theorem repaired_quantifier_averaging_step
    {N m : ℕ} {c ε α projRate klAvg epsConv epsM : ℝ}
    (hN : 1 ≤ N) (hc : 0 < c) (hε : 0 < ε)
    (hcN_le : c / (N : ℝ) ≤ 1)
    (hepsConv_nonneg : 0 ≤ epsConv) (hepsConv_le : epsConv ≤ (c / (N : ℝ)) * ε)
    (hkl_nonneg : 0 ≤ klAvg) (hkl_le : klAvg ≤ (c / (N : ℝ)) * ε)
    (hepsM_le : epsM ≤ (c / (N : ℝ)) * ε)
    (havg : (m : ℝ) * α + epsM ≥
      (c / (N : ℝ)) * (projRate + 1) + (1 - c / (N : ℝ)) * ((m : ℝ) * α - epsConv) - klAvg) :
    (m : ℝ) * α ≥ projRate + 1 - 3 * ε := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hq_pos : 0 < c / (N : ℝ) := div_pos hc hN_pos
  have _ : 0 < ε ∧ c / (N : ℝ) ≤ 1 ∧ 0 ≤ klAvg := ⟨hε, hcN_le, hkl_nonneg⟩
  have hconv_term : (1 - c / (N : ℝ)) * epsConv ≤ epsConv :=
    mul_le_of_le_one_left hepsConv_nonneg (by linarith)
  have hkey : (c / (N : ℝ)) * ((m : ℝ) * α - (projRate + 1)) ≥
      -(epsM + (1 - c / (N : ℝ)) * epsConv + klAvg) := by
    linarith
  have hbound : epsM + (1 - c / (N : ℝ)) * epsConv + klAvg ≤ (c / (N : ℝ)) * (3 * ε) := by
    linarith [hconv_term, hepsConv_le, hkl_le, hepsM_le]
  have hprod : (c / (N : ℝ)) * (projRate + 1 - 3 * ε) ≤ (c / (N : ℝ)) * ((m : ℝ) * α) := by
    nlinarith
  exact le_of_mul_le_mul_left hprod hq_pos

/-- **Immediate `m = 1` Contradiction**:
When `m = 1`, `projRate = 0`, and `α < 1`, applying `repaired_quantifier_averaging_step`
with `ε := (1 - α) / 4 > 0` yields `False`. -/
theorem repaired_quantifier_m1_contradiction
    {N : ℕ} {c α klAvg epsConv epsM : ℝ}
    (hN : 1 ≤ N) (hc : 0 < c) (hα : α < 1)
    (hcN_le : c / (N : ℝ) ≤ 1)
    (hepsConv_nonneg : 0 ≤ epsConv) (hepsConv_le : epsConv ≤ (c / (N : ℝ)) * ((1 - α) / 4))
    (hkl_nonneg : 0 ≤ klAvg) (hkl_le : klAvg ≤ (c / (N : ℝ)) * ((1 - α) / 4))
    (hepsM_le : epsM ≤ (c / (N : ℝ)) * ((1 - α) / 4))
    (havg : α + epsM ≥ (c / (N : ℝ)) * 1 + (1 - c / (N : ℝ)) * (α - epsConv) - klAvg) :
    False := by
  have hε : 0 < (1 - α) / 4 := by linarith
  have hres := repaired_quantifier_averaging_step (m := 1) (projRate := 0)
    hN hc hε hcN_le hepsConv_nonneg hepsConv_le hkl_nonneg hkl_le hepsM_le (by simpa using havg)
  norm_num at hres
  linarith

end RepairedQuantifierCancellation

/-! ### Part 4: End-to-End Finite-Scale Assembly of Theorem 1.3 (m = 1 & General m ≥ 1) -/

section EndToEndAssembly

/-- Discrete measurable space on any quotient `V ⧸ K` of a discrete group `V`. -/
local instance instDiscreteMeasurableSpaceQuotientAssembly {V : Type*} [AddCommGroup V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (K : AddSubgroup V) :
    DiscreteMeasurableSpace (V ⧸ K) :=
  ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩

/-- Conditioning on `(mk' K₁ ∘ X, mk' K₂ ∘ X)` equals conditioning on `mk' K₁ ∘ X` whenever
`K₁ ≤ K₂` (since `mk' K₁` determines `mk' K₂`). -/
lemma condEntropy_pair_quotient_eq_left_of_le {Ω V : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {K₀ K₁ K₂ : AddSubgroup V} (hK : K₁ ≤ K₂)
    {X : Ω → V} (hX : Measurable X) :
    H[QuotientAddGroup.mk' K₀ ∘ X | ⟨QuotientAddGroup.mk' K₁ ∘ X, QuotientAddGroup.mk' K₂ ∘ X⟩ ; μ] =
      H[QuotientAddGroup.mk' K₀ ∘ X | QuotientAddGroup.mk' K₁ ∘ X ; μ] := by
  apply le_antisymm
  · have h1 : (Prod.fst : (V ⧸ K₁) × (V ⧸ K₂) → V ⧸ K₁) ∘
        ⟨QuotientAddGroup.mk' K₁ ∘ X, QuotientAddGroup.mk' K₂ ∘ X⟩ =
        QuotientAddGroup.mk' K₁ ∘ X := rfl
    rw [← h1]
    exact condEntropy_comp_ge μ
      ((Measurable.of_discrete.comp hX).prodMk (Measurable.of_discrete.comp hX))
      (Measurable.of_discrete.comp hX) Prod.fst
  · let proj : (V ⧸ K₁) →+ (V ⧸ K₂) :=
      QuotientAddGroup.map K₁ K₂ (AddMonoidHom.id V) (by simpa using hK)
    have h2 : (fun y : V ⧸ K₁ => (y, proj y)) ∘ (QuotientAddGroup.mk' K₁ ∘ X) =
        ⟨QuotientAddGroup.mk' K₁ ∘ X, QuotientAddGroup.mk' K₂ ∘ X⟩ := by
      funext ω
      rfl
    rw [← h2]
    exact condEntropy_comp_ge μ (Measurable.of_discrete.comp hX)
      (Measurable.of_discrete.comp hX) (fun y => (y, proj y))

/-- Exact Shannon chain rule for any nested subgroups `V_next ≤ W`:
`H[mk' V_next ∘ X | mk' V_curr ∘ X] = H[mk' W ∘ X | mk' V_curr ∘ X] + H[mk' V_next ∘ X | ⟨mk' W ∘ X, mk' V_curr ∘ X⟩]`. -/
lemma condEntropy_subgroup_chain_rule {Ω V : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {V_next W V_curr : AddSubgroup V} (hVW : V_next ≤ W)
    {X : Ω → V} (hX : Measurable X) :
    H[QuotientAddGroup.mk' V_next ∘ X | QuotientAddGroup.mk' V_curr ∘ X ; μ] =
      H[QuotientAddGroup.mk' W ∘ X | QuotientAddGroup.mk' V_curr ∘ X ; μ] +
        H[QuotientAddGroup.mk' V_next ∘ X |
          ⟨QuotientAddGroup.mk' W ∘ X, QuotientAddGroup.mk' V_curr ∘ X⟩ ; μ] := by
  let proj : (V ⧸ V_next) →+ (V ⧸ W) :=
    QuotientAddGroup.map V_next W (AddMonoidHom.id V) (by simpa using hVW)
  have hproj_comp : proj ∘ (QuotientAddGroup.mk' V_next ∘ X) = QuotientAddGroup.mk' W ∘ X := rfl
  have hpair :
      H[⟨QuotientAddGroup.mk' V_next ∘ X, QuotientAddGroup.mk' W ∘ X⟩ |
        QuotientAddGroup.mk' V_curr ∘ X ; μ] =
      H[QuotientAddGroup.mk' V_next ∘ X | QuotientAddGroup.mk' V_curr ∘ X ; μ] := by
    rw [← hproj_comp]
    exact condEntropy_comp_of_injective μ (Measurable.of_discrete.comp hX)
      (fun z => (z, proj z)) (fun _ _ h => (Prod.mk.inj h).1)
  have hcr := cond_chain_rule μ (Measurable.of_discrete.comp hX)
    (Measurable.of_discrete.comp hX) (Measurable.of_discrete.comp hX)
    (X := QuotientAddGroup.mk' V_next ∘ X)
    (Y := QuotientAddGroup.mk' W ∘ X)
    (Z := QuotientAddGroup.mk' V_curr ∘ X)
  linarith [hpair, hcr]

/-- **Subgroup Monotonicity of Block KL Deficit**:
For any chain of subgroups `V_next ≤ W ≤ G_slice ≤ V_curr` of a finite discrete additive group `V`
and any measurable `X : Ω → V`, the block uniformity / KL deficit is monotone under enlarging
`W` to `G_slice`:
`log [W : V_next] - H[mk' V_next ∘ X | ⟨mk' W ∘ X, mk' V_curr ∘ X⟩] ≤ log [G_slice : V_next] - H[mk' V_next ∘ X | ⟨mk' G_slice ∘ X, mk' V_curr ∘ X⟩]`. -/
theorem block_kl_deficit_mono_subslice {Ω V : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {V_next W G_slice V_curr : AddSubgroup V}
    (hVW : V_next ≤ W) (hWG : W ≤ G_slice) (hGV : G_slice ≤ V_curr)
    {X : Ω → V} (hX : Measurable X) :
    Real.log (Nat.card (W ⧸ V_next.addSubgroupOf W) : ℝ) -
        H[QuotientAddGroup.mk' V_next ∘ X |
          ⟨QuotientAddGroup.mk' W ∘ X, QuotientAddGroup.mk' V_curr ∘ X⟩ ; μ] ≤
      Real.log (Nat.card (G_slice ⧸ V_next.addSubgroupOf G_slice) : ℝ) -
        H[QuotientAddGroup.mk' V_next ∘ X |
          ⟨QuotientAddGroup.mk' G_slice ∘ X, QuotientAddGroup.mk' V_curr ∘ X⟩ ; μ] := by
  have hWV : W ≤ V_curr := hWG.trans hGV
  rw [condEntropy_pair_quotient_eq_left_of_le hWV hX,
    condEntropy_pair_quotient_eq_left_of_le hGV hX]
  -- Chain rule on `V_next ≤ W ≤ G_slice`
  have hchain :
      H[QuotientAddGroup.mk' V_next ∘ X | QuotientAddGroup.mk' G_slice ∘ X ; μ] =
        H[QuotientAddGroup.mk' W ∘ X | QuotientAddGroup.mk' G_slice ∘ X ; μ] +
          H[QuotientAddGroup.mk' V_next ∘ X | QuotientAddGroup.mk' W ∘ X ; μ] := by
    have h1 := condEntropy_subgroup_chain_rule (μ := μ) (V_curr := G_slice) hVW hX
    rwa [condEntropy_pair_quotient_eq_left_of_le hWG hX] at h1
  -- Fiber cardinality bound: `H[mk' W ∘ X | mk' G_slice ∘ X] ≤ log [G_slice : W]`
  have hfiber_le :
      H[QuotientAddGroup.mk' W ∘ X | QuotientAddGroup.mk' G_slice ∘ X ; μ] ≤
        Real.log (Nat.card (G_slice ⧸ W.addSubgroupOf G_slice) : ℝ) := by
    let φ : G_slice →+ V ⧸ W := (QuotientAddGroup.mk' W).comp G_slice.subtype
    have hker : φ.ker = W.addSubgroupOf G_slice := by
      ext ⟨x, hx⟩
      simp [φ, AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, QuotientAddGroup.eq_zero_iff]
    have hrange_card : Nat.card φ.range = Nat.card (G_slice ⧸ W.addSubgroupOf G_slice) := by
      have e := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
        (QuotientAddGroup.quotientKerEquivRange φ)
      exact (Nat.card_congr e.toEquiv).symm
    refine condEntropy_le_log_card_of_fiber_card (Measurable.of_discrete.comp hX)
      (Measurable.of_discrete.comp hX) ?_
    intro y hy
    have hne : ((QuotientAddGroup.mk' G_slice ∘ X) ⁻¹' {y}).Nonempty :=
      MeasureTheory.nonempty_of_measure_ne_zero hy
    obtain ⟨ω₀, hω₀⟩ := hne
    let z₀ : V ⧸ W := QuotientAddGroup.mk' W (X ω₀)
    let A : Set (V ⧸ W) := (fun u => z₀ + u) '' (φ.range : Set (V ⧸ W))
    have hA_card : Nat.card A = Nat.card (G_slice ⧸ W.addSubgroupOf G_slice) := by
      let e : φ.range ≃ A :=
        { toFun := fun u => ⟨z₀ + u.1, ⟨u.1, u.2, rfl⟩⟩
          invFun := fun a => ⟨a.1 - z₀, by
            rcases a.2 with ⟨u, hu, hEq⟩
            simpa [← hEq] using hu⟩
          left_inv := fun u => by ext; simp
          right_inv := fun a => by ext; simp }
      rw [← hrange_card]
      exact (Nat.card_congr e).symm
    refine ⟨A, hA_card.le, ?_⟩
    have hae_y : ∀ᵐ ω ∂(μ[|(QuotientAddGroup.mk' G_slice ∘ X) ← y]),
        QuotientAddGroup.mk' G_slice (X ω) = y := by
      rw [ae_iff, cond_apply ((Measurable.of_discrete.comp hX) (.singleton y))]
      have hset : {ω | ¬ QuotientAddGroup.mk' G_slice (X ω) = y} =
          ((QuotientAddGroup.mk' G_slice ∘ X) ⁻¹' {y})ᶜ := by ext ω; simp
      rw [hset, Set.inter_compl_self, measure_empty, mul_zero]
    filter_upwards [hae_y] with ω hω
    have hq : QuotientAddGroup.mk' G_slice (X ω) = QuotientAddGroup.mk' G_slice (X ω₀) :=
      hω.trans hω₀.symm
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hq
    have hdiff_mem : X ω - X ω₀ ∈ G_slice := by
      simpa [sub_eq_add_neg, add_comm] using G_slice.neg_mem hq
    refine ⟨QuotientAddGroup.mk' W (X ω - X ω₀), ⟨⟨X ω - X ω₀, hdiff_mem⟩, rfl⟩, ?_⟩
    dsimp [z₀]
    abel
  -- Index multiplicativity: `[G_slice : V_next] = [G_slice : W] * [W : V_next]`
  have hcard_mul :
      Nat.card (G_slice ⧸ V_next.addSubgroupOf G_slice) =
        Nat.card (G_slice ⧸ W.addSubgroupOf G_slice) *
          Nat.card (W ⧸ V_next.addSubgroupOf W) := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (V_next.addSubgroupOf G_slice)
    have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (W.addSubgroupOf G_slice)
    have h3 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (V_next.addSubgroupOf W)
    have he1 : Nat.card (V_next.addSubgroupOf G_slice) = Nat.card V_next :=
      Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (hVW.trans hWG)).toEquiv
    have he2 : Nat.card (W.addSubgroupOf G_slice) = Nat.card W :=
      Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hWG).toEquiv
    have he3 : Nat.card (V_next.addSubgroupOf W) = Nat.card V_next :=
      Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hVW).toEquiv
    rw [he1] at h1
    rw [he2] at h2
    rw [he3] at h3
    have hmul :
        Nat.card (G_slice ⧸ V_next.addSubgroupOf G_slice) * Nat.card V_next =
          (Nat.card (G_slice ⧸ W.addSubgroupOf G_slice) *
            Nat.card (W ⧸ V_next.addSubgroupOf W)) * Nat.card V_next := by
      rw [← h1, h2, h3, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  have hlog_mul :
      Real.log (Nat.card (G_slice ⧸ V_next.addSubgroupOf G_slice) : ℝ) =
        Real.log (Nat.card (G_slice ⧸ W.addSubgroupOf G_slice) : ℝ) +
          Real.log (Nat.card (W ⧸ V_next.addSubgroupOf W) : ℝ) := by
    rw [hcard_mul, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  linarith [hchain, hfiber_le, hlog_mul]

/-- The quotient `((H ⊓ V_j) ⊔ V_{j+1}) / V_{j+1}` has the exact same cardinality as
`gradedSlice V_filt H j`. -/
lemma sup_quotient_card_eq_gradedSlice_card {V : Type*} [AddCommGroup V] {N : ℕ}
    (V_filt : Fin (N + 1) → AddSubgroup V) (H : AddSubgroup V) (j : Fin N) :
    Nat.card ((filtInter V_filt H j.castSucc ⊔ V_filt j.succ : AddSubgroup V) ⧸
      (V_filt j.succ).addSubgroupOf (filtInter V_filt H j.castSucc ⊔ V_filt j.succ)) =
      Nat.card (gradedSlice V_filt H j) := by
  let G_slice := filtInter V_filt H j.castSucc ⊔ V_filt j.succ
  let φ : G_slice →+ V ⧸ V_filt j.succ := (QuotientAddGroup.mk' (V_filt j.succ)).comp G_slice.subtype
  have hker : φ.ker = (V_filt j.succ).addSubgroupOf G_slice := by
    ext ⟨x, hx⟩
    simp [φ, AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, QuotientAddGroup.eq_zero_iff]
  have hrange : φ.range = gradedSlice V_filt H j := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨k, hk, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hx
      refine ⟨k, hk, ?_⟩
      change QuotientAddGroup.mk' (V_filt j.succ) k = QuotientAddGroup.mk' (V_filt j.succ) (k + v)
      simp only [map_add, QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff v).mpr hv, add_zero]
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, AddSubgroup.mem_sup_left hk⟩, rfl⟩
  have e := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    ((QuotientAddGroup.quotientKerEquivRange φ).trans (AddEquiv.addSubgroupCongr hrange))
  exact Nat.card_congr e.toEquiv

/-- Conditioning on `(mk' K₁ ∘ X, mk' K₂ ∘ X)` equals conditioning on `mk' K₂ ∘ X` when
`K₁ = K₂`. -/
lemma condEntropy_pair_quotient_eq_right {Ω V : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {K₀ K₁ K₂ : AddSubgroup V} (hK : K₁ = K₂)
    {X : Ω → V} (hX : Measurable X) :
    H[QuotientAddGroup.mk' K₀ ∘ X | ⟨QuotientAddGroup.mk' K₁ ∘ X, QuotientAddGroup.mk' K₂ ∘ X⟩ ; μ] =
      H[QuotientAddGroup.mk' K₀ ∘ X | QuotientAddGroup.mk' K₂ ∘ X ; μ] := by
  apply le_antisymm
  · have h1 : (Prod.snd : (V ⧸ K₁) × (V ⧸ K₂) → V ⧸ K₂) ∘
        ⟨QuotientAddGroup.mk' K₁ ∘ X, QuotientAddGroup.mk' K₂ ∘ X⟩ =
        QuotientAddGroup.mk' K₂ ∘ X := rfl
    rw [← h1]
    exact condEntropy_comp_ge μ
      ((Measurable.of_discrete.comp hX).prodMk (Measurable.of_discrete.comp hX))
      (Measurable.of_discrete.comp hX) Prod.snd
  · let e : (V ⧸ K₂) ≃+ (V ⧸ K₁) := QuotientAddGroup.quotientAddEquivOfEq hK.symm
    have h2 : (fun y : V ⧸ K₂ => (e y, y)) ∘ (QuotientAddGroup.mk' K₂ ∘ X) =
        ⟨QuotientAddGroup.mk' K₁ ∘ X, QuotientAddGroup.mk' K₂ ∘ X⟩ := by
      funext ω
      exact Prod.ext rfl rfl
    rw [← h2]
    exact condEntropy_comp_ge μ (Measurable.of_discrete.comp hX)
      (Measurable.of_discrete.comp hX) (fun y => (e y, y))

/-- Conditioning on `(Y, const 0)` equals conditioning on `Y`. -/
lemma condEntropy_pair_fin1_right {Ω S T : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Finite T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
    {X : Ω → S} {Y : Ω → T} (hX : Measurable X) (hY : Measurable Y) :
    H[X | ⟨Y, fun _ : Ω => (0 : Fin 1)⟩ ; μ] = H[X | Y ; μ] := by
  apply le_antisymm
  · have h1 : (Prod.fst : T × Fin 1 → T) ∘ ⟨Y, fun _ => (0 : Fin 1)⟩ = Y := rfl
    rw [← h1]
    exact condEntropy_comp_ge μ (hY.prodMk measurable_const) hX Prod.fst
  · have h2 : (fun t : T => (t, (0 : Fin 1))) ∘ Y = ⟨Y, fun _ => (0 : Fin 1)⟩ := rfl
    rw [← h2]
    exact condEntropy_comp_ge μ hY hX (fun t => (t, (0 : Fin 1)))

/-- Telescoping of unconditional block conditional entropies:
`∑ j : Fin N, H[X_{≤ j} | X_{< j} ; μ] = H[X ; μ]`. -/
lemma condEntropy_filtration_sum_eq {Ω V : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {N : ℕ} (V_filt : Fin (N + 1) → AddSubgroup V)
    (hV0 : V_filt 0 = ⊤) (hVN : V_filt (Fin.last N) = ⊥) (hV_anti : Antitone V_filt)
    {X : Ω → V} (hX : Measurable X) :
    ∑ j : Fin N,
      H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
        QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] =
      H[X ; μ] := by
  have htel := condEntropy_filtration_telescope (μ := μ) (W := fun _ : Ω => (0 : Fin 1))
    V_filt hV0 hVN hV_anti hX measurable_const
  have hunit : H[X | fun _ : Ω => (0 : Fin 1) ; μ] = H[X ; μ] := by
    rw [condEntropy_def]
    simp
  rw [hunit] at htel
  rw [← htel]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (condEntropy_pair_fin1_right (Measurable.of_discrete.comp hX)
    (Measurable.of_discrete.comp hX)).symm

/-- Exact Shannon chain rule inside block `j`:
`H[X_{≤ j} | X_{< j}] = H[π_{V/(K_j ⊔ V_{j+1})}(X) | X_{< j}] + H[X_{≤ j} | ⟨π_{V/(K_j ⊔ V_{j+1})}(X), X_{< j}⟩]`. -/
lemma condEntropy_block_chain_rule {Ω V : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {N : ℕ} (V_filt : Fin (N + 1) → AddSubgroup V) (H : AddSubgroup V) (j : Fin N)
    {X : Ω → V} (hX : Measurable X) :
    H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
        QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] =
      H[QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ X |
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] +
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
          ⟨QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ X,
            QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ ; μ] := by
  let proj : (V ⧸ V_filt j.succ) →+ (V ⧸ (filtInter V_filt H j.castSucc ⊔ V_filt j.succ)) :=
    QuotientAddGroup.map (V_filt j.succ) (filtInter V_filt H j.castSucc ⊔ V_filt j.succ)
      (AddMonoidHom.id V) (by simp)
  have hproj_comp : proj ∘ (QuotientAddGroup.mk' (V_filt j.succ) ∘ X) =
      QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ X := rfl
  have hpair :
      H[⟨QuotientAddGroup.mk' (V_filt j.succ) ∘ X,
          QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ X⟩ |
        QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] =
      H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
        QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] := by
    rw [← hproj_comp]
    exact condEntropy_comp_of_injective μ (Measurable.of_discrete.comp hX)
      (fun z => (z, proj z)) (fun _ _ h => (Prod.mk.inj h).1)
  have hcr := cond_chain_rule μ (Measurable.of_discrete.comp hX)
    (Measurable.of_discrete.comp hX) (Measurable.of_discrete.comp hX)
    (X := QuotientAddGroup.mk' (V_filt j.succ) ∘ X)
    (Y := QuotientAddGroup.mk' (filtInter V_filt H j.castSucc ⊔ V_filt j.succ) ∘ X)
    (Z := QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X)
  linarith [hpair, hcr]

open Classical in
/-- Shifting a set `S ⊆ Fin N_blk` of active blocks right by 1 drops at most the last block,
so the shifted set `good` satisfies `|S| - 1 ≤ |good|`. -/
lemma shifted_good_blocks_card_ge {N_blk : ℕ} (hN : 1 ≤ N_blk) (S : Finset (Fin N_blk)) :
    (S.card : ℝ) - 1 ≤
      ((Finset.univ.filter fun j' : Fin N_blk =>
        ∃ (j : Fin N_blk) (hj : j.val + 1 < N_blk), j' = ⟨j.val + 1, hj⟩ ∧ j ∈ S).card : ℝ) := by
  let lastBlk : Fin N_blk := ⟨N_blk - 1, by omega⟩
  let S' := S.erase lastBlk
  let good := Finset.univ.filter fun j' : Fin N_blk =>
    ∃ (j : Fin N_blk) (hj : j.val + 1 < N_blk), j' = ⟨j.val + 1, hj⟩ ∧ j ∈ S
  have hle_good : S'.card ≤ good.card := by
    refine Finset.card_le_card_of_injOn
      (fun j : Fin N_blk => if hj : j.val + 1 < N_blk then ⟨j.val + 1, hj⟩ else lastBlk) ?_ ?_
    · intro j hjS'
      have hj_ne : j ≠ lastBlk := (Finset.mem_erase.mp hjS').1
      have hjS : j ∈ S := (Finset.mem_erase.mp hjS').2
      have hlt : j.val + 1 < N_blk := by
        have : j.val ≠ N_blk - 1 := fun h => hj_ne (Fin.ext h)
        omega
      simp only [hlt, ↓reduceDIte, good, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hlt, rfl, hjS⟩
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1_lt : j₁.val + 1 < N_blk := by
        have : j₁.val ≠ N_blk - 1 := fun h => (Finset.mem_erase.mp hj₁).1 (Fin.ext h)
        omega
      have h2_lt : j₂.val + 1 < N_blk := by
        have : j₂.val ≠ N_blk - 1 := fun h => (Finset.mem_erase.mp hj₂).1 (Fin.ext h)
        omega
      simp only [h1_lt, h2_lt, ↓reduceDIte] at hEq
      have hval := congrArg Fin.val hEq
      dsimp at hval
      exact Fin.ext (by omega)
  have hS'_card : S.card - 1 ≤ S'.card := by
    by_cases hmem : lastBlk ∈ S
    · simp [S', Finset.card_erase_of_mem hmem]
    · simp [S', Finset.erase_eq_of_notMem hmem]
  have hnat : S.card ≤ good.card + 1 := by omega
  have hreal : (S.card : ℝ) ≤ (good.card : ℝ) + 1 := by exact_mod_cast hnat
  linarith

/-- Finite pigeonhole over `N ≥ 1` direction buckets: there exists a bucket `b_star : Fin N`
containing at least `|good| / N` elements of `good`. -/
lemma exists_bucket_card_ge {α : Type*} [DecidableEq α] {N : ℕ} (hN : 1 ≤ N)
    (good : Finset α) (bucket : α → Fin N) :
    ∃ b_star : Fin N,
      (good.card : ℝ) / (N : ℝ) ≤ ((good.filter fun j => bucket j = b_star).card : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hsum_nat : ∑ b : Fin N, (good.filter fun j => bucket j = b).card = good.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := bucket) (s := good) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have hsum_real : ∑ b : Fin N, ((good.filter fun j => bucket j = b).card : ℝ) = (good.card : ℝ) := by
    exact_mod_cast hsum_nat
  by_contra hall
  push Not at hall
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun b _ => hall b
  rw [hsum_real, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hN_pos.ne'] at hlt
  exact lt_irrefl _ hlt

/-- Pulling back independent random variables along a measure-preserving map preserves
independence. -/
lemma indepFun_comp_measurePreserving {Ω₁ Ω₂ α : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {g : Ω₁ → Ω₂} (hg : MeasurePreserving g μ₁ μ₂)
    {f₁ f₂ : Ω₂ → α} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hind12 : IndepFun f₁ f₂ μ₂) :
    IndepFun (f₁ ∘ g) (f₂ ∘ g) μ₁ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf₁.comp hg.measurable).aemeasurable
    (hf₂.comp hg.measurable).aemeasurable]
  have hpair_map : Measure.map (fun ω => ((f₁ ∘ g) ω, (f₂ ∘ g) ω)) μ₁ =
      Measure.map (fun ω => (f₁ ω, f₂ ω)) μ₂ := by
    rw [show (fun ω => ((f₁ ∘ g) ω, (f₂ ∘ g) ω)) = (fun ω => (f₁ ω, f₂ ω)) ∘ g from rfl,
      ← Measure.map_map (hf₁.prodMk hf₂) hg.measurable, hg.map_eq]
  have hf1_map : Measure.map (f₁ ∘ g) μ₁ = Measure.map f₁ μ₂ := by
    rw [← Measure.map_map hf₁ hg.measurable, hg.map_eq]
  have hf2_map : Measure.map (f₂ ∘ g) μ₁ = Measure.map f₂ μ₂ := by
    rw [← Measure.map_map hf₂ hg.measurable, hg.map_eq]
  rw [hpair_map, hf1_map, hf2_map]
  exact (indepFun_iff_map_prod_eq_prod_map_map hf₁.aemeasurable hf₂.aemeasurable).mp hind12

open Classical in
/-- **Core L1 + L2 Bridge on `TruncModule p m M`**:
Wires `theorem1_1_asymmetric_entropic_pfr_all_primes` (L1), `filtration_nonzero_slice_density`,
`lambda_propagation_iterated_kl`, and `theorem1_1_iv_graded_filtration_decomposition_uniform` (L2)
directly on `TruncModule p m M` to produce a subgroup `H` whose graded slices have density `≥ c`
and whose `2K`-iterated `λ`-shift span `H̃` obeys the exact graded-filtration KL bound. -/
theorem pfr_iterated_kl_bound_on_truncModule {Ω : Type*} [MeasurableSpace Ω]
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
    {η γ c : ℝ} (hη0 : 0 < η)
    (hadd : H[X + Y ; μ] - H[X ; μ] ≤
      η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) * ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)))
    (hY_ent : γ * ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)) ≤ H[Y ; μ])
    (hc_le : c + 128 * (p : ℝ) ^ 3 * η ≤ γ) :
    let V_filt := blockFilt p m M K N_blk
    ∃ H : AddSubgroup (TruncModule p m M),
      let H_tilde := iteratedSubgroupSpan (lambdaShift p m M) H (2 * K)
      c * (N_blk : ℝ) ≤
        ((Finset.univ.filter fun j : Fin N_blk => gradedSlice V_filt H j ≠ ⊥).card : ℝ) ∧
      ∑ j : Fin N_blk,
        (Real.log (Nat.card (gradedSlice V_filt H_tilde j) : ℝ) -
          H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
            ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j.castSucc ⊔ V_filt j.succ) ∘ X,
              QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ ; μ]) ≤
        ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η *
          ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have _ : 1 ≤ N_blk := hN_blk
  set V_filt := blockFilt p m M K N_blk
  have hlogV : Real.log (Nat.card (TruncModule p m M) : ℝ) =
      (m : ℝ) * (M : ℝ) * Real.log (p : ℝ) := by
    rw [truncModule_card p m M, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  have hadd' : H[X + Y ; μ] - H[X ; μ] ≤
      η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) * Real.log (Nat.card (TruncModule p m M) : ℝ) := by
    rwa [hlogV]
  -- Step 1: L1 Asymmetric Entropic PFR
  obtain ⟨H, ΩU, mΩU, μU, U, hμU, hU_meas, hUnif, _, hpart_ii_le, _, _, hpart_iii_lo, _⟩ :=
    theorem1_1_asymmetric_entropic_pfr_all_primes hp2 (truncModule_torsion p m M) hX hY hind hη0 hadd'
  let H_tilde := iteratedSubgroupSpan (lambdaShift p m M) H (2 * K)
  refine ⟨H, ?_, ?_⟩
  · -- Step 2: Nonzero graded-slice density via L2 (`filtration_nonzero_slice_density`)
    have hmK_pos : 1 ≤ m * K := Nat.mul_pos hm hK
    have hMblk_gt1 : (1 : ℝ) < ((p ^ (m * K) : ℕ) : ℝ) := by
      have hp1 : 1 < p := lt_of_lt_of_le Nat.one_lt_two hp2
      exact_mod_cast one_lt_pow₀ hp1 (Nat.pos_iff_ne_zero.mp hmK_pos)
    have hlogMblk : Real.log ((p ^ (m * K) : ℕ) : ℝ) = (m : ℝ) * (K : ℝ) * Real.log (p : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
    have hH_card : c * (N_blk : ℝ) * Real.log ((p ^ (m * K) : ℕ) : ℝ) ≤
        Real.log (Nat.card H : ℝ) := by
      rw [hlogMblk, hlogV] at *
      have hM_real : (M : ℝ) = (N_blk : ℝ) * (K : ℝ) := by exact_mod_cast hM
      have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hp2))
      have hmM_nonneg : 0 ≤ (m : ℝ) * (M : ℝ) * Real.log (p : ℝ) := by positivity
      have hc_mul : c * ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)) ≤
          (γ - 128 * (p : ℝ) ^ 3 * η) * ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hmM_nonneg
      have hring1 : c * (N_blk : ℝ) * ((m : ℝ) * (K : ℝ) * Real.log (p : ℝ)) =
          c * ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)) := by rw [hM_real]; ring
      rw [hring1]
      linarith [hpart_iii_lo, hY_ent, hc_mul]
    exact filtration_nonzero_slice_density V_filt (blockFilt_zero p m M K N_blk)
      (blockFilt_last p m M K N_blk hM) (blockFilt_antitone p m M K N_blk) H
      ((p ^ (m * K) : ℕ) : ℝ) c hMblk_gt1
      (fun j => by rw [blockFilt_layer_card p m M K N_blk hM j]) hH_card
  · -- Step 3: Lift to product space `(Ω × ΩU) × ΩL` and apply L2 `lambda_propagation_iterated_kl`
    -- + `theorem1_1_iv_graded_filtration_decomposition_uniform`
    have hHL_fin : (H_tilde : Set (TruncModule p m M)).Finite := Set.toFinite _
    obtain ⟨ΩL, mΩL, UL, μL, hμL, hUL_meas, hUL_unif_fin, _, _⟩ :=
      exists_isUniform hHL_fin.toFinset ⟨0, hHL_fin.mem_toFinset.mpr H_tilde.zero_mem⟩
    have hUL_unif : IsUniform (H_tilde : Set (TruncModule p m M)) UL μL := by
      simpa using hUL_unif_fin
    let μ' : Measure ((Ω × ΩU) × ΩL) := (μ.prod μU).prod μL
    have : IsProbabilityMeasure μ' := inferInstance
    let X' : (Ω × ΩU) × ΩL → TruncModule p m M := fun ω => X ω.1.1
    let U' : (Ω × ΩU) × ΩL → TruncModule p m M := fun ω => U ω.1.2
    let UL' : (Ω × ΩU) × ΩL → TruncModule p m M := fun ω => UL ω.2
    let A' : Fin (2 * K + 1) → (Ω × ΩU) × ΩL → TruncModule p m M := fun ℓ ω => A ℓ ω.1.1
    have hX' : Measurable X' := hX.comp (measurable_fst.comp measurable_fst)
    have hU' : Measurable U' := hU_meas.comp (measurable_snd.comp measurable_fst)
    have hUL' : Measurable UL' := hUL_meas.comp measurable_snd
    have hA' : ∀ ℓ, Measurable (A' ℓ) := fun ℓ => (hA ℓ).comp (measurable_fst.comp measurable_fst)
    have hmp_fst : MeasurePreserving (fun ω : (Ω × ΩU) × ΩL => ω.1.1) μ' μ :=
      MeasurePreserving.comp MeasureTheory.measurePreserving_fst MeasureTheory.measurePreserving_fst
    have hmp_U : MeasurePreserving (fun ω : (Ω × ΩU) × ΩL => ω.1.2) μ' μU :=
      MeasurePreserving.comp MeasureTheory.measurePreserving_snd MeasureTheory.measurePreserving_fst
    have hmp_UL : MeasurePreserving (fun ω : (Ω × ΩU) × ΩL => ω.2) μ' μL :=
      MeasureTheory.measurePreserving_snd
    have hid_X : IdentDistrib X' X μ' μ := (hmp_fst.identDistrib hX.aemeasurable).symm
    have hid_U : IdentDistrib U' U μ' μU := (hmp_U.identDistrib hU_meas.aemeasurable).symm
    have hid_UL : IdentDistrib UL' UL μ' μL := (hmp_UL.identDistrib hUL_meas.aemeasurable).symm
    have hU'_unif : IsUniform (H : Set (TruncModule p m M)) U' μ' :=
      hUnif.of_identDistrib hid_U.symm .of_discrete
    have hUL'_unif : IsUniform (H_tilde : Set (TruncModule p m M)) UL' μ' :=
      hUL_unif.of_identDistrib hid_UL.symm .of_discrete
    have hind_XU : IndepFun (X ∘ Prod.fst) (U ∘ Prod.snd) (μ.prod μU) :=
      (ProbabilityTheory.indepFun_fst_snd (μ := μ) (μ' := μU)).comp hX hU_meas
    have hind_X'U' : IndepFun X' U' μ' :=
      indepFun_comp_measurePreserving MeasureTheory.measurePreserving_fst
        (hX.comp measurable_fst) (hU_meas.comp measurable_snd) hind_XU
    have hind_X'UL' : IndepFun X' UL' μ' :=
      (ProbabilityTheory.indepFun_fst_snd (μ := μ.prod μU) (μ' := μL)).comp
        (hX.comp measurable_fst) hUL_meas
    have hind_A'X' : ∀ ℓ, IndepFun (A' ℓ) X' μ' := fun ℓ =>
      indepFun_comp_measurePreserving hmp_fst (hA ℓ) hX (h_indep_AX ℓ)
    have hself' : ∀ ℓ, IdentDistrib X' (A' ℓ + (homPow (lambdaShift p m M) ℓ.1) ∘ X') μ' μ' := by
      intro ℓ
      have hid_rhs : IdentDistrib (A' ℓ + (homPow (lambdaShift p m M) ℓ.1) ∘ X')
          (A ℓ + (homPow (lambdaShift p m M) ℓ.1) ∘ X) μ' μ :=
        (hmp_fst.identDistrib ((hA ℓ).add (Measurable.of_discrete.comp hX)).aemeasurable).symm
      exact (hid_X.trans (h_self_sim ℓ)).trans hid_rhs.symm
    have hdecomp := theorem1_1_iv_graded_filtration_decomposition_uniform (μ := μ')
      V_filt (blockFilt_zero p m M K N_blk) (blockFilt_last p m M K N_blk hM)
      (blockFilt_antitone p m M K N_blk) H_tilde hX' hUL' hind_X'UL' hUL'_unif
    have hprop := lambda_propagation_iterated_kl (μ := μ') (lambdaShift p m M) H (2 * K)
      hX' hU' hUL' hind_X'U' hind_X'UL' hU'_unif hUL'_unif hA' hind_A'X' hself'
    have hsum_eq :
        ∑ j : Fin N_blk,
          (Real.log (Nat.card (gradedSlice V_filt H_tilde j) : ℝ) -
            H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
              ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j.castSucc ⊔ V_filt j.succ) ∘ X,
                QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ ; μ]) =
        ∑ j : Fin N_blk,
          (Real.log (Nat.card (gradedSlice V_filt H_tilde j) : ℝ) -
            H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X' |
              ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j.castSucc ⊔ V_filt j.succ) ∘ X',
                QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X'⟩ ; μ']) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      let Φ_j : TruncModule p m M →
          (TruncModule p m M ⧸ V_filt j.succ) ×
            ((TruncModule p m M ⧸ (filtInter V_filt H_tilde j.castSucc ⊔ V_filt j.succ)) ×
              (TruncModule p m M ⧸ V_filt j.castSucc)) :=
        fun v => (QuotientAddGroup.mk' (V_filt j.succ) v,
          (QuotientAddGroup.mk' (filtInter V_filt H_tilde j.castSucc ⊔ V_filt j.succ) v,
            QuotientAddGroup.mk' (V_filt j.castSucc) v))
      have hpair_id : IdentDistrib (Φ_j ∘ X) (Φ_j ∘ X') μ μ' :=
        hid_X.symm.comp (u := Φ_j) .of_discrete
      exact hpair_id.condEntropy_eq (Measurable.of_discrete.comp hX)
        ((Measurable.of_discrete.comp hX).prodMk (Measurable.of_discrete.comp hX))
        (Measurable.of_discrete.comp hX')
        ((Measurable.of_discrete.comp hX').prodMk (Measurable.of_discrete.comp hX'))
    have hXU_id : IdentDistrib (X' + U') (X ∘ Prod.fst + U ∘ Prod.snd) μ' (μ.prod μU) :=
      (MeasureTheory.measurePreserving_fst.identDistrib
        ((hX.comp measurable_fst).add (hU_meas.comp measurable_snd)).aemeasurable).symm
    have hkl_X'U' : H[X' + U' ; μ'] - H[X' ; μ'] ≤
        (1 + 128 * (p : ℝ) ^ 3) * η * ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)) := by
      rw [hXU_id.entropy_congr, hid_X.entropy_congr]
      rw [hlogV] at hpart_ii_le
      linarith
    have h2K_nonneg : (0 : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := by positivity
    rw [hsum_eq]
    calc
      ∑ j : Fin N_blk,
          (Real.log (Nat.card (gradedSlice V_filt H_tilde j) : ℝ) -
            H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X' |
              ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j.castSucc ⊔ V_filt j.succ) ∘ X',
                QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X'⟩ ; μ'])
          ≤ H[X' + UL' ; μ'] - H[X' ; μ'] := hdecomp
      _ ≤ ((2 * K + 1 : ℕ) : ℝ) * (H[X' + U' ; μ'] - H[X' ; μ']) := hprop
      _ ≤ ((2 * K + 1 : ℕ) : ℝ) *
            ((1 + 128 * (p : ℝ) ^ 3) * η * ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hkl_X'U' h2K_nonneg
      _ = ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η *
            ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)) := by ring

open Classical in
/-- **Theorem 1.3b — Block-Entropy Lower Bound for `m = 1` (Prime-Field Uniformizers)**:
Directly wires L1 (`theorem1_1_asymmetric_entropic_pfr_all_primes`), L2
(`filtration_nonzero_slice_density`, `theorem1_1_iv_graded_filtration_decomposition_uniform`,
`lambda_propagation_iterated_kl`), and `next_block_full_fill_m1` on `TruncModule p 1 M`. -/
theorem theorem1_3b_uniformizer_block_entropy_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p M K N_blk : ℕ} [Fact p.Prime]
    [MeasurableSpace (TruncModule p 1 M)] [DiscreteMeasurableSpace (TruncModule p 1 M)]
    (hK : 1 ≤ K) (hN_blk : 1 ≤ N_blk) (hM : M = N_blk * K)
    {X Y : Ω → TruncModule p 1 M}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {A : Fin (2 * K + 1) → Ω → TruncModule p 1 M}
    (hA : ∀ ℓ, Measurable (A ℓ))
    (h_indep_AX : ∀ ℓ, IndepFun (A ℓ) X μ)
    (h_self_sim : ∀ ℓ, IdentDistrib X (A ℓ + (homPow (lambdaShift p 1 M) ℓ.1) ∘ X) μ μ)
    {η γ c : ℝ} (hη0 : 0 < η)
    (hadd : H[X + Y ; μ] - H[X ; μ] ≤
      η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) * ((M : ℝ) * Real.log (p : ℝ)))
    (hY_ent : γ * ((M : ℝ) * Real.log (p : ℝ)) ≤ H[Y ; μ])
    (hc_le : c + 128 * (p : ℝ) ^ 3 * η ≤ γ) :
    let V_filt := blockFilt p 1 M K N_blk
    ∃ good : Finset (Fin N_blk),
      c * (N_blk : ℝ) - 1 ≤ (good.card : ℝ) ∧
      (good.card : ℝ) * ((K : ℝ) * Real.log (p : ℝ)) +
        ∑ j ∈ goodᶜ,
          H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
            QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] -
        ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η * ((M : ℝ) * Real.log (p : ℝ)) ≤
      ∑ j : Fin N_blk,
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] ∧
      (c * (N_blk : ℝ) - 1) * ((K : ℝ) * Real.log (p : ℝ)) +
        ∑ j ∈ goodᶜ,
          H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
            QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] -
        ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η * ((M : ℝ) * Real.log (p : ℝ)) ≤
      ∑ j : Fin N_blk,
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] := by
  set V_filt := blockFilt p 1 M K N_blk
  obtain ⟨H, hdens, hkl⟩ := pfr_iterated_kl_bound_on_truncModule (m := 1) le_rfl hK hN_blk hM
    hX hY hind hA h_indep_AX h_self_sim hη0 (by simpa using hadd) (by simpa using hY_ent) hc_le
  set H_tilde := iteratedSubgroupSpan (lambdaShift p 1 M) H (2 * K)
  let S : Finset (Fin N_blk) := Finset.univ.filter fun j : Fin N_blk => gradedSlice V_filt H j ≠ ⊥
  let good : Finset (Fin N_blk) := Finset.univ.filter fun j' : Fin N_blk =>
    ∃ (j : Fin N_blk) (hj : j.val + 1 < N_blk), j' = ⟨j.val + 1, hj⟩ ∧ j ∈ S
  have hgood_card : c * (N_blk : ℝ) - 1 ≤ (good.card : ℝ) := by
    have hshift : (S.card : ℝ) - 1 ≤ (good.card : ℝ) := shifted_good_blocks_card_ge hN_blk S
    have hS : c * (N_blk : ℝ) ≤ (S.card : ℝ) := hdens
    linarith
  have hsub_sum :
      ∑ j' ∈ good,
        (Real.log (Nat.card (gradedSlice V_filt H_tilde j') : ℝ) -
          H[QuotientAddGroup.mk' (V_filt j'.succ) ∘ X |
            ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ) ∘ X,
              QuotientAddGroup.mk' (V_filt j'.castSucc) ∘ X⟩ ; μ]) ≤
      ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η * ((M : ℝ) * Real.log (p : ℝ)) := by
    have hle_univ :
        ∑ j' ∈ good,
          (Real.log (Nat.card (gradedSlice V_filt H_tilde j') : ℝ) -
            H[QuotientAddGroup.mk' (V_filt j'.succ) ∘ X |
              ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ) ∘ X,
                QuotientAddGroup.mk' (V_filt j'.castSucc) ∘ X⟩ ; μ]) ≤
        ∑ j : Fin N_blk,
          (Real.log (Nat.card (gradedSlice V_filt H_tilde j) : ℝ) -
            H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
              ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j.castSucc ⊔ V_filt j.succ) ∘ X,
                QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X⟩ ; μ]) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good) fun j _ _ => ?_
      exact sub_nonneg.mpr (gradedSlice_condEntropy_le_log_card V_filt H_tilde j hX)
    simpa using hle_univ.trans hkl
  have hgood_eq :
      ∑ j' ∈ good,
        (Real.log (Nat.card (gradedSlice V_filt H_tilde j') : ℝ) -
          H[QuotientAddGroup.mk' (V_filt j'.succ) ∘ X |
            ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ) ∘ X,
              QuotientAddGroup.mk' (V_filt j'.castSucc) ∘ X⟩ ; μ]) =
      (good.card : ℝ) * ((K : ℝ) * Real.log (p : ℝ)) -
        ∑ j' ∈ good,
          H[QuotientAddGroup.mk' (V_filt j'.succ) ∘ X |
            QuotientAddGroup.mk' (V_filt j'.castSucc) ∘ X ; μ] := by
    rw [Finset.sum_sub_distrib]
    congr 1
    · calc
        ∑ j' ∈ good, Real.log (Nat.card (gradedSlice V_filt H_tilde j') : ℝ)
            = ∑ _j' ∈ good, ((K : ℝ) * Real.log (p : ℝ)) := by
              refine Finset.sum_congr rfl fun j' hj' => ?_
              rcases (Finset.mem_filter.mp hj').2 with ⟨j, hj, rfl, hjS⟩
              have hne : gradedSlice V_filt H j ≠ ⊥ := (Finset.mem_filter.mp hjS).2
              have hfill := next_block_full_fill_m1 hM H j hj hne
              rw [hfill.1, Nat.cast_pow, Real.log_pow]
        _ = (good.card : ℝ) * ((K : ℝ) * Real.log (p : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    · refine Finset.sum_congr rfl fun j' hj' => ?_
      rcases (Finset.mem_filter.mp hj').2 with ⟨j, hj, rfl, hjS⟩
      have hne : gradedSlice V_filt H j ≠ ⊥ := (Finset.mem_filter.mp hjS).2
      have hfill := next_block_full_fill_m1 hM H j hj hne
      have hsup : filtInter V_filt H_tilde (⟨j.val + 1, hj⟩ : Fin N_blk).castSucc ⊔
          V_filt (⟨j.val + 1, hj⟩ : Fin N_blk).succ =
          V_filt (⟨j.val + 1, hj⟩ : Fin N_blk).castSucc := hfill.2.2
      exact condEntropy_pair_quotient_eq_right hsup hX
  rw [hgood_eq] at hsub_sum
  have hsplit_all :
      ∑ j : Fin N_blk,
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] =
      (∑ j ∈ good,
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ]) +
      (∑ j ∈ goodᶜ,
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ]) :=
    (Finset.sum_add_sum_compl good _).symm
  have hmain :
      (good.card : ℝ) * ((K : ℝ) * Real.log (p : ℝ)) +
        ∑ j ∈ goodᶜ,
          H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
            QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] -
        ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η * ((M : ℝ) * Real.log (p : ℝ)) ≤
      ∑ j : Fin N_blk,
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] := by
    linarith [hsub_sum, hsplit_all]
  have hKlogp_nonneg : 0 ≤ (K : ℝ) * Real.log (p : ℝ) := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hlogp : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hp2))
    positivity
  have hmain_c :
      (c * (N_blk : ℝ) - 1) * ((K : ℝ) * Real.log (p : ℝ)) +
        ∑ j ∈ goodᶜ,
          H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
            QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] -
        ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η * ((M : ℝ) * Real.log (p : ℝ)) ≤
      ∑ j : Fin N_blk,
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ] := by
    have hmul := mul_le_mul_of_nonneg_right hgood_card hKlogp_nonneg
    linarith [hmain, hmul]
  exact ⟨good, hgood_card, hmain, hmain_c⟩

/-- Shared block-averaging reduction from a dense good block subset `good_sub ⊆ Fin N_blk`
to the repaired-quantifier saturation bound `m * α ≥ projRate + 1 - 3 * ε`. -/
lemma block_averaging_to_saturation {p m M K N_blk : ℕ}
    (hp2 : 2 ≤ p) (hK : 1 ≤ K) (hN_blk : 1 ≤ N_blk) (hM : M = N_blk * K)
    (good_sub : Finset (Fin N_blk)) (H_blk : Fin N_blk → ℝ)
    {q_lo projRate α ε epsConv klAvg epsM : ℝ}
    (hε : 0 < ε) (hq_lo_pos : 0 < q_lo) (hq_ge : q_lo ≤ (good_sub.card : ℝ) / (N_blk : ℝ))
    (hgood_sum :
      (good_sub.card : ℝ) * ((projRate + 1) * ((K : ℝ) * Real.log (p : ℝ))) -
        klAvg * ((M : ℝ) * Real.log (p : ℝ)) ≤ ∑ j ∈ good_sub, H_blk j)
    (hsuperadd : ∀ j ∈ good_subᶜ,
      ((m : ℝ) * α - epsConv) * ((K : ℝ) * Real.log (p : ℝ)) ≤ H_blk j)
    (hsum_upper : ∑ j : Fin N_blk, H_blk j ≤ ((m : ℝ) * α + epsM) * ((M : ℝ) * Real.log (p : ℝ)))
    (hepsConv_nonneg : 0 ≤ epsConv) (hepsConv_le : epsConv ≤ q_lo * ε)
    (hkl_nonneg : 0 ≤ klAvg) (hkl_le : klAvg ≤ q_lo * ε)
    (hepsM_le : epsM ≤ q_lo * ε) :
    (m : ℝ) * α ≥ projRate + 1 - 3 * ε := by
  have hcompl_card : (good_subᶜ.card : ℝ) = (N_blk : ℝ) - (good_sub.card : ℝ) := by
    have hnat : good_sub.card + good_subᶜ.card = N_blk := by simp [Fintype.card_fin]
    have hreal : (good_sub.card : ℝ) + (good_subᶜ.card : ℝ) = (N_blk : ℝ) := by exact_mod_cast hnat
    linarith
  have hcompl_ge :
      ((N_blk : ℝ) - (good_sub.card : ℝ)) * (((m : ℝ) * α - epsConv) * ((K : ℝ) * Real.log (p : ℝ))) ≤
      ∑ j ∈ good_subᶜ, H_blk j := by
    calc
      ((N_blk : ℝ) - (good_sub.card : ℝ)) * (((m : ℝ) * α - epsConv) * ((K : ℝ) * Real.log (p : ℝ)))
          = ∑ _j ∈ good_subᶜ, (((m : ℝ) * α - epsConv) * ((K : ℝ) * Real.log (p : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcompl_card]
      _ ≤ ∑ j ∈ good_subᶜ, H_blk j := Finset.sum_le_sum hsuperadd
  have hsplit_all : ∑ j : Fin N_blk, H_blk j =
      (∑ j ∈ good_sub, H_blk j) + (∑ j ∈ good_subᶜ, H_blk j) :=
    (Finset.sum_add_sum_compl good_sub H_blk).symm
  have hN_blk_pos : (0 : ℝ) < (N_blk : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN_blk)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hp2))
  have hM_real : (M : ℝ) = (N_blk : ℝ) * (K : ℝ) := by exact_mod_cast hM
  have hMlogp_pos : 0 < (M : ℝ) * Real.log (p : ℝ) := by rw [hM_real]; positivity
  set q : ℝ := (good_sub.card : ℝ) / (N_blk : ℝ)
  have hq_pos : 0 < q := lt_of_lt_of_le hq_lo_pos hq_ge
  have hq_le1 : q ≤ 1 := by
    have hle : (good_sub.card : ℝ) ≤ (N_blk : ℝ) := by
      exact_mod_cast (good_sub.card_le_univ.trans_eq (Fintype.card_fin N_blk))
    exact (div_le_one hN_blk_pos).mpr hle
  have havg_mul :
      (q * (projRate + 1) + (1 - q) * ((m : ℝ) * α - epsConv) - klAvg) *
        ((M : ℝ) * Real.log (p : ℝ)) ≤
      ((m : ℝ) * α + epsM) * ((M : ℝ) * Real.log (p : ℝ)) := by
    have hrew1 : q * (projRate + 1) * ((M : ℝ) * Real.log (p : ℝ)) =
        (good_sub.card : ℝ) * ((projRate + 1) * ((K : ℝ) * Real.log (p : ℝ))) := by
      rw [hM_real]; dsimp [q]; field_simp
    have hrew2 : (1 - q) * ((m : ℝ) * α - epsConv) * ((M : ℝ) * Real.log (p : ℝ)) =
        ((N_blk : ℝ) - (good_sub.card : ℝ)) * (((m : ℝ) * α - epsConv) * ((K : ℝ) * Real.log (p : ℝ))) := by
      rw [hM_real]; dsimp [q]; field_simp
    have hcomb :
        (q * (projRate + 1) + (1 - q) * ((m : ℝ) * α - epsConv) - klAvg) *
          ((M : ℝ) * Real.log (p : ℝ)) =
        (good_sub.card : ℝ) * ((projRate + 1) * ((K : ℝ) * Real.log (p : ℝ))) +
          ((N_blk : ℝ) - (good_sub.card : ℝ)) * (((m : ℝ) * α - epsConv) * ((K : ℝ) * Real.log (p : ℝ))) -
          klAvg * ((M : ℝ) * Real.log (p : ℝ)) := by
      linarith [hrew1, hrew2]
    rw [hcomb]
    linarith [hgood_sum, hcompl_ge, hsplit_all, hsum_upper]
  have havg : (m : ℝ) * α + epsM ≥
      (q / ((1 : ℕ) : ℝ)) * (projRate + 1) +
        (1 - q / ((1 : ℕ) : ℝ)) * ((m : ℝ) * α - epsConv) - klAvg := by
    have hdiv := le_of_mul_le_mul_right havg_mul hMlogp_pos
    simpa using hdiv
  exact repaired_quantifier_averaging_step (N := 1) (m := m) (c := q) (projRate := projRate)
    le_rfl hq_pos hε (by simpa using hq_le1)
    hepsConv_nonneg (by simpa using hepsConv_le.trans (mul_le_mul_of_nonneg_right hq_ge hε.le))
    hkl_nonneg (by simpa using hkl_le.trans (mul_le_mul_of_nonneg_right hq_ge hε.le))
    (by simpa using hepsM_le.trans (mul_le_mul_of_nonneg_right hq_ge hε.le))
    havg

/-- **Theorem 1.3b — Crowning End-to-End Finite-Scale Bootstrap for `m = 1` (Prime-Field Uniformizers)**:
Combines `theorem1_3b_uniformizer_block_entropy_lower_bound`, exact block telescoping,
block superadditivity `∀ j, (α - epsConv) * K * log p ≤ H[X_{≤ j} | X_{< j}]`, and
`repaired_quantifier_averaging_step` to prove unconditionally `α ≥ 1 - 3 * ε`. -/
theorem theorem1_3b_uniformizer_finite_scale_bootstrap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p M K N_blk : ℕ} [Fact p.Prime]
    [MeasurableSpace (TruncModule p 1 M)] [DiscreteMeasurableSpace (TruncModule p 1 M)]
    (hK : 1 ≤ K) (hN_blk : 1 ≤ N_blk) (hM : M = N_blk * K)
    {X Y : Ω → TruncModule p 1 M}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {A : Fin (2 * K + 1) → Ω → TruncModule p 1 M}
    (hA : ∀ ℓ, Measurable (A ℓ))
    (h_indep_AX : ∀ ℓ, IndepFun (A ℓ) X μ)
    (h_self_sim : ∀ ℓ, IdentDistrib X (A ℓ + (homPow (lambdaShift p 1 M) ℓ.1) ∘ X) μ μ)
    {η γ c α ε epsConv epsM : ℝ} (hη0 : 0 < η) (hε : 0 < ε)
    (hc_eff_pos : 0 < c - 1 / (N_blk : ℝ))
    (hadd : H[X + Y ; μ] - H[X ; μ] ≤
      η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) * ((M : ℝ) * Real.log (p : ℝ)))
    (hY_ent : γ * ((M : ℝ) * Real.log (p : ℝ)) ≤ H[Y ; μ])
    (hc_le : c + 128 * (p : ℝ) ^ 3 * η ≤ γ)
    (hX_upper : H[X ; μ] ≤ (α + epsM) * ((M : ℝ) * Real.log (p : ℝ)))
    (hsuperadd : ∀ j : Fin N_blk,
      (α - epsConv) * ((K : ℝ) * Real.log (p : ℝ)) ≤
        H[QuotientAddGroup.mk' (blockFilt p 1 M K N_blk j.succ) ∘ X |
          QuotientAddGroup.mk' (blockFilt p 1 M K N_blk j.castSucc) ∘ X ; μ])
    (hepsConv_nonneg : 0 ≤ epsConv)
    (hepsConv_le : epsConv ≤ (c - 1 / (N_blk : ℝ)) * ε)
    (hkl_le : ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η ≤ (c - 1 / (N_blk : ℝ)) * ε)
    (hepsM_le : epsM ≤ (c - 1 / (N_blk : ℝ)) * ε) :
    α ≥ 1 - 3 * ε := by
  set V_filt := blockFilt p 1 M K N_blk
  obtain ⟨good, hgood_card, hmain, _⟩ :=
    theorem1_3b_uniformizer_block_entropy_lower_bound hK hN_blk hM hX hY hind
      hA h_indep_AX h_self_sim hη0 hadd hY_ent hc_le
  let H_blk : Fin N_blk → ℝ := fun j =>
    H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
      QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ]
  have htel : ∑ j : Fin N_blk, H_blk j = H[X ; μ] :=
    condEntropy_filtration_sum_eq V_filt (blockFilt_zero p 1 M K N_blk)
      (blockFilt_last p 1 M K N_blk hM) (blockFilt_antitone p 1 M K N_blk) hX
  have hN_pos : (0 : ℝ) < (N_blk : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN_blk)
  have hq_ge : c - 1 / (N_blk : ℝ) ≤ (good.card : ℝ) / (N_blk : ℝ) := by
    rw [show c - 1 / (N_blk : ℝ) = (c * (N_blk : ℝ) - 1) / (N_blk : ℝ) by field_simp]
    exact div_le_div_of_nonneg_right hgood_card hN_pos.le
  have hsplit : ∑ j : Fin N_blk, H_blk j = (∑ j ∈ good, H_blk j) + (∑ j ∈ goodᶜ, H_blk j) :=
    (Finset.sum_add_sum_compl good H_blk).symm
  have hgood_sum :
      (good.card : ℝ) * ((0 + 1) * ((K : ℝ) * Real.log (p : ℝ))) -
        (((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η) * ((M : ℝ) * Real.log (p : ℝ)) ≤
      ∑ j ∈ good, H_blk j := by
    have hmain' :
        (good.card : ℝ) * ((K : ℝ) * Real.log (p : ℝ)) + (∑ j ∈ goodᶜ, H_blk j) -
          (((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η) * ((M : ℝ) * Real.log (p : ℝ)) ≤
        ∑ j : Fin N_blk, H_blk j := hmain
    linarith [hmain', hsplit]
  have hres := block_averaging_to_saturation (m := 1) (Fact.out : p.Prime).two_le hK hN_blk hM
    good H_blk hε hc_eff_pos hq_ge hgood_sum
    (fun j _ => by simp only [Nat.cast_one, one_mul]; exact hsuperadd j)
    (by simp only [Nat.cast_one, one_mul, htel]; exact hX_upper)
    hepsConv_nonneg hepsConv_le (by positivity) hkl_le hepsM_le
  simpa using hres

open Classical in
/-- **Theorem 1.3a — Crowning End-to-End Finite-Scale Saturation for All `m ≥ 1`**:
Wires L1 (`theorem1_1_asymmetric_entropic_pfr_all_primes`), L2
(`filtration_nonzero_slice_density`, `theorem1_1_iv_graded_filtration_decomposition_uniform`,
`lambda_propagation_iterated_kl`), `next_block_exact_OL_line_subgroup`,
`block_kl_deficit_mono_subslice`, finite pigeonhole over `N` direction buckets
(`exists_bucket_card_ge`), exact block Shannon chain rule
(`condEntropy_subgroup_chain_rule`), and `repaired_quantifier_averaging_step` to prove
unconditionally `∃ b_star : Fin N, m * α ≥ projRate b_star + 1 - 3 * ε`.

Crucially, `hproj` quantifies ONLY over genuine block-`j'` `𝒪_L`-line subslices `W`
(`IsBlockOLLine p m M K N_blk j' W`, with `V_{j'+1} ≤ W ≤ V_{j'}` and exact index
`[W : V_{j'+1}] = p ^ K`), so every such `W` corresponds to a `1`-dimensional `𝒪_L`-line
`π_K(𝒪_L · v₀)` and can be bucketed directly into the projective cover `B₁, ..., B_N` of
`ℙ^{m-1}(L)` without dummy buckets (matching Paper Lemma 4.3 Step 5 verbatim). -/
theorem theorem1_3a_general_m_saturation_finite_scale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p m M K N_blk N : ℕ} [Fact p.Prime]
    [MeasurableSpace (TruncModule p m M)] [DiscreteMeasurableSpace (TruncModule p m M)]
    (hm : 1 ≤ m) (hK : 1 ≤ K) (hN_blk : 1 ≤ N_blk) (hN : 1 ≤ N) (hM : M = N_blk * K)
    {X Y : Ω → TruncModule p m M}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {A : Fin (2 * K + 1) → Ω → TruncModule p m M}
    (hA : ∀ ℓ, Measurable (A ℓ))
    (h_indep_AX : ∀ ℓ, IndepFun (A ℓ) X μ)
    (h_self_sim : ∀ ℓ, IdentDistrib X (A ℓ + (homPow (lambdaShift p m M) ℓ.1) ∘ X) μ μ)
    (bucket : Fin N_blk → AddSubgroup (TruncModule p m M) → Fin N)
    (projRate : Fin N → ℝ)
    (hproj : ∀ (j' : Fin N_blk) (W : AddSubgroup (TruncModule p m M)),
      IsBlockOLLine p m M K N_blk j' W →
      blockFilt p m M K N_blk j'.succ ≤ W →
      W ≤ blockFilt p m M K N_blk j'.castSucc →
      Nat.card (W ⧸ (blockFilt p m M K N_blk j'.succ).addSubgroupOf W) = p ^ K →
      projRate (bucket j' W) * ((K : ℝ) * Real.log (p : ℝ)) ≤
        H[QuotientAddGroup.mk' W ∘ X |
          QuotientAddGroup.mk' (blockFilt p m M K N_blk j'.castSucc) ∘ X ; μ])
    {η γ c α ε epsConv epsM : ℝ} (hη0 : 0 < η) (hε : 0 < ε)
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
    (hepsConv_nonneg : 0 ≤ epsConv)
    (hepsConv_le : epsConv ≤ ((c - 1 / (N_blk : ℝ)) / (N : ℝ)) * ε)
    (hkl_le : ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η * (m : ℝ) ≤
      ((c - 1 / (N_blk : ℝ)) / (N : ℝ)) * ε)
    (hepsM_le : epsM ≤ ((c - 1 / (N_blk : ℝ)) / (N : ℝ)) * ε) :
    ∃ b_star : Fin N, (m : ℝ) * α ≥ projRate b_star + 1 - 3 * ε := by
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
    linarith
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
  obtain ⟨b_star, hb_card⟩ := exists_bucket_card_ge hN good (fun j' => bucket j' (W_of j'))
  refine ⟨b_star, ?_⟩
  let good_b : Finset (Fin N_blk) := good.filter fun j' => bucket j' (W_of j') = b_star
  let H_blk : Fin N_blk → ℝ := fun j =>
    H[QuotientAddGroup.mk' (V_filt j.succ) ∘ X |
      QuotientAddGroup.mk' (V_filt j.castSucc) ∘ X ; μ]
  have hsub_kl :
      ∑ j' ∈ good_b,
        (Real.log (Nat.card (gradedSlice V_filt H_tilde j') : ℝ) -
          H[QuotientAddGroup.mk' (V_filt j'.succ) ∘ X |
            ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ) ∘ X,
              QuotientAddGroup.mk' (V_filt j'.castSucc) ∘ X⟩ ; μ]) ≤
      ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η *
        ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good_b) ?_) hkl
    intro j _ _
    exact sub_nonneg.mpr (gradedSlice_condEntropy_le_log_card V_filt H_tilde j hX)
  have hgood_b_point : ∀ j' ∈ good_b,
      (projRate b_star + 1) * ((K : ℝ) * Real.log (p : ℝ)) -
        (Real.log (Nat.card (gradedSlice V_filt H_tilde j') : ℝ) -
          H[QuotientAddGroup.mk' (V_filt j'.succ) ∘ X |
            ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ) ∘ X,
              QuotientAddGroup.mk' (V_filt j'.castSucc) ∘ X⟩ ; μ]) ≤
      H_blk j' := by
    intro j' hj'
    have hj'_good : j' ∈ good := (Finset.mem_filter.mp hj').1
    have hb_eq : bucket j' (W_of j') = b_star := (Finset.mem_filter.mp hj').2
    obtain ⟨hW_line, hW_lo, hW_hi, hW_card⟩ := hW_spec j' hj'_good
    have hG_le : filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ ≤ V_filt j'.castSucc :=
      sup_le inf_le_right (blockFilt_antitone p m M K N_blk (Fin.castSucc_le_succ j'))
    have hW_le_curr : W_of j' ≤ V_filt j'.castSucc := hW_hi.trans hG_le
    have hproj_j' :
        projRate b_star * ((K : ℝ) * Real.log (p : ℝ)) ≤
          H[QuotientAddGroup.mk' (W_of j') ∘ X |
            QuotientAddGroup.mk' (V_filt j'.castSucc) ∘ X ; μ] := by
      rw [← hb_eq]
      exact hproj j' (W_of j') hW_line hW_lo hW_le_curr hW_card
    have hchain_j' := condEntropy_subgroup_chain_rule (μ := μ) (V_curr := V_filt j'.castSucc) hW_lo hX
    have hmono_j' := block_kl_deficit_mono_subslice (μ := μ) hW_lo hW_hi hG_le hX
    rw [hW_card, Nat.cast_pow, Real.log_pow,
      sup_quotient_card_eq_gradedSlice_card V_filt H_tilde j'] at hmono_j'
    dsimp only [H_blk]
    linarith [hproj_j', hchain_j', hmono_j']
  have hgood_b_sum :
      (good_b.card : ℝ) * ((projRate b_star + 1) * ((K : ℝ) * Real.log (p : ℝ))) -
        (((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η * (m : ℝ)) *
          ((M : ℝ) * Real.log (p : ℝ)) ≤
      ∑ j' ∈ good_b, H_blk j' := by
    have hsum_point := Finset.sum_le_sum hgood_b_point
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_point
    have hkl_ring :
        (((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η * (m : ℝ)) *
          ((M : ℝ) * Real.log (p : ℝ)) =
        ((2 * K + 1 : ℕ) : ℝ) * (1 + 128 * (p : ℝ) ^ 3) * η *
          ((m : ℝ) * (M : ℝ) * Real.log (p : ℝ)) := by ring
    rw [hkl_ring]
    linarith [hsum_point, hsub_kl]
  have htel : ∑ j : Fin N_blk, H_blk j = H[X ; μ] :=
    condEntropy_filtration_sum_eq V_filt (blockFilt_zero p m M K N_blk)
      (blockFilt_last p m M K N_blk hM) (blockFilt_antitone p m M K N_blk) hX
  have hN_blk_pos : (0 : ℝ) < (N_blk : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN_blk)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hq_ge : (c - 1 / (N_blk : ℝ)) / (N : ℝ) ≤ (good_b.card : ℝ) / (N_blk : ℝ) := by
    have h1 : (c * (N_blk : ℝ) - 1) / (N : ℝ) ≤ (good_b.card : ℝ) :=
      (div_le_div_of_nonneg_right hgood_card hN_pos.le).trans hb_card
    have h2 : ((c * (N_blk : ℝ) - 1) / (N : ℝ)) / (N_blk : ℝ) ≤ (good_b.card : ℝ) / (N_blk : ℝ) :=
      div_le_div_of_nonneg_right h1 hN_blk_pos.le
    have hrew : (c - 1 / (N_blk : ℝ)) / (N : ℝ) =
        ((c * (N_blk : ℝ) - 1) / (N : ℝ)) / (N_blk : ℝ) := by field_simp
    rwa [hrew]
  exact block_averaging_to_saturation (Fact.out : p.Prime).two_le hK hN_blk hM
    good_b H_blk hε (div_pos hc_eff_pos hN_pos) hq_ge hgood_b_sum
    (fun j _ => hsuperadd j) (by rw [htel]; exact hX_upper)
    hepsConv_nonneg hepsConv_le (by positivity) hkl_le hepsM_le

end EndToEndAssembly

end CharpEntropyInverse
