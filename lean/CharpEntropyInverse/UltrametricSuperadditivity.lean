module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Exact Ultrametric $L^q$-Entropy Superadditivity, Joint Markov Good-Component Extraction, and Finite-Depth Exact-Dimensionality Partition-Shift Identity

This module proves unconditionally (ZERO `sorry`, ZERO custom axioms, ZERO warnings):

1. **Proposition 1.2 (Exact Ultrametric $L^q$-Submultiplicativity & Superadditivity for all $q \in [1, \infty]$)**:
   - `ultrametric_lq_submultiplicative`: for all $q \ge 1$,
     $(\sum_{a,y} \mu_{s+K}(a,y)^q)^{1/q} \le (\sum_a \nu(a)^q)^{1/q} \cdot (\sum_b \mu_K(b)^q)^{1/q}$.
   - `ultrametric_linfty_submultiplicative`:
     $\sup_{a,y} \mu_{s+K}(a,y) \le (\sup_a \nu(a)) \cdot (\sup_b \mu_K(b))$.
   - `ultrametric_renyi_superadditive` ($q > 1$), `ultrametric_minEntropy_superadditive` ($q = \infty$),
     and `ultrametric_shannon_superadditive` ($q = 1$).
2. **Theorem 1.3 Step A (Exact Conditional-Entropy Component Identity & Joint Markov/Reverse-Markov Extraction)**:
   - `ultrametric_shannon_decomp`, `ultrametric_shannon_component_identity`, and
     `shannonEntropy_addConv_sub_nonneg`.
   - `markov_bad_mass_le`, `reverse_markov_high_mass_ge`, `zero_entropy_gain_good_component_mass`,
     and `zero_entropy_gain_good_component_exists`.
3. **Finite-Depth Exact-Dimensionality Partition-Shift Identity**:
   - `exact_dim_partition_shift_identity`, `exact_dim_telescope`, `exact_dim_entropy_step`, and
     `exact_dim_entropy_identity`.
-/

@[expose] public section

open scoped BigOperators Classical
open Finset

namespace CharpEntropyInverse

/-! ## Section 1: Ultrametric Convolution & $L^q$ / $L^\infty$ Submultiplicativity -/

/-- Additive convolution of two functions on a finite additive group `B`. -/
def addConv {B : Type*} [Fintype B] [AddGroup B] (p q : B → ℝ) (y : B) : ℝ :=
  ∑ b : B, p b * q (y - b)

/-- Ultrametric refined distribution on `A × B`: convolution of `w a` with `μK` inside each
coarse coset `a : A`. -/
def ultrametricConv {A B : Type*} [Fintype B] [AddGroup B]
    (w : A → B → ℝ) (μK : B → ℝ) (x : A × B) : ℝ :=
  addConv (w x.1) μK x.2

/-- Normalized fine component weight `τ_a(b) = w a b / ν a`. -/
noncomputable def condWeight {A B : Type*} (ν : A → ℝ) (w : A → B → ℝ) (a : A) (b : B) : ℝ :=
  w a b / ν a

/-- Rényi entropy of order `q` (in natural logarithm):
`H_q(p) = (1 / (1 - q)) * log (∑ x, (p x) ^ q)`. -/
noncomputable def renyiEntropy {α : Type*} [Fintype α] (q : ℝ) (p : α → ℝ) : ℝ :=
  (1 / (1 - q)) * Real.log (∑ x : α, (p x) ^ q)

/-- Min-entropy ($q = \infty$): `H_∞(p) = -log (⨆ x, p x)`. -/
noncomputable def minEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -Real.log (⨆ x : α, p x)

/-- Shannon entropy ($q = 1$, in natural logarithm): `H_1(p) = ∑ x, negMulLog (p x)`. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x : α, Real.negMulLog (p x)

lemma addConv_nonneg {B : Type*} [Fintype B] [AddGroup B]
    {p q : B → ℝ} (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, 0 ≤ q b) (y : B) :
    0 ≤ addConv p q y :=
  Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (hq (y - b))

lemma ultrametricConv_nonneg {A B : Type*} [Fintype B] [AddGroup B]
    {w : A → B → ℝ} {μK : B → ℝ}
    (hw : ∀ a b, 0 ≤ w a b) (hμK : ∀ b, 0 ≤ μK b) (x : A × B) :
    0 ≤ ultrametricConv w μK x :=
  addConv_nonneg (hw x.1) hμK x.2

lemma sum_sub_right {B : Type*} [Fintype B] [AddGroup B] (f : B → ℝ) (b : B) :
    ∑ y : B, f (y - b) = ∑ z : B, f z :=
  Fintype.sum_equiv (Equiv.subRight b) _ _ fun _ => rfl

lemma sum_addConv {B : Type*} [Fintype B] [AddGroup B] (p q : B → ℝ) :
    ∑ y : B, addConv p q y = (∑ b : B, p b) * (∑ z : B, q z) := by
  unfold addConv
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_sub_right, ← Finset.sum_mul]

lemma sum_ultrametricConv {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    (ν : A → ℝ) (w : A → B → ℝ) (μK : B → ℝ)
    (hw_sum : ∀ a, ∑ b : B, w a b = ν a) :
    ∑ x : A × B, ultrametricConv w μK x = (∑ a : A, ν a) * (∑ z : B, μK z) := by
  rw [Fintype.sum_prod_type]
  simp_rw [ultrametricConv, sum_addConv, hw_sum, ← Finset.sum_mul]

/-- Young's $L^q$-inequality for convolution with a probability weight on a finite group:
`∑ y, (addConv τ μK y) ^ q ≤ ∑ z, (μK z) ^ q` for all `q ≥ 1`. -/
lemma sum_addConv_rpow_le {B : Type*} [Fintype B] [AddGroup B]
    {τ μK : B → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hτ_nonneg : ∀ b, 0 ≤ τ b) (hτ_sum : ∑ b : B, τ b = 1)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) :
    ∑ y : B, (addConv τ μK y) ^ q ≤ ∑ z : B, (μK z) ^ q := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ q) :=
    convexOn_rpow hq
  have hpoint : ∀ y : B, (addConv τ μK y) ^ q ≤ ∑ b : B, τ b * (μK (y - b)) ^ q := by
    intro y
    have h := hconv.map_sum_le (t := Finset.univ) (w := τ) (p := fun b => μK (y - b))
      (fun b _ => hτ_nonneg b) hτ_sum (fun b _ => hμK_nonneg (y - b))
    exact h
  calc
    ∑ y : B, (addConv τ μK y) ^ q
        ≤ ∑ y : B, ∑ b : B, τ b * (μK (y - b)) ^ q :=
          Finset.sum_le_sum fun y _ => hpoint y
    _ = ∑ b : B, τ b * ∑ y : B, (μK (y - b)) ^ q := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
    _ = ∑ b : B, τ b * ∑ z : B, (μK z) ^ q := by
          simp_rw [sum_sub_right (fun z => (μK z) ^ q)]
    _ = (∑ b : B, τ b) * ∑ z : B, (μK z) ^ q := by
          rw [← Finset.sum_mul]
    _ = ∑ z : B, (μK z) ^ q := by
          rw [hτ_sum, one_mul]

/-- Un-powered ultrametric $L^q$-submultiplicativity for all `q ≥ 1`:
`∑ x, (μ_{s+K} x) ^ q ≤ (∑ a, (ν a) ^ q) * (∑ b, (μK b) ^ q)`. -/
theorem ultrametric_lq_sum_le {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hν_nonneg : ∀ a, 0 ≤ ν a)
    (hw_nonneg : ∀ a b, 0 ≤ w a b)
    (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) :
    ∑ x : A × B, (ultrametricConv w μK x) ^ q ≤
      (∑ a : A, (ν a) ^ q) * (∑ b : B, (μK b) ^ q) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases eq_or_lt_of_le (hν_nonneg a) with hν0 | hνpos
  · have hw0 : ∀ b, w a b = 0 := fun b => by
      have hle : w a b ≤ ∑ c : B, w a c :=
        Finset.single_le_sum (fun c _ => hw_nonneg a c) (Finset.mem_univ b)
      linarith [hw_nonneg a b, hw_sum a]
    have hzero : ∀ y : B, ultrametricConv w μK (a, y) = 0 := fun y => by
      simp [ultrametricConv, addConv, hw0]
    simp [hzero, ← hν0, Real.zero_rpow (ne_of_gt hq_pos)]
  · have hτ_nonneg : ∀ b, 0 ≤ condWeight ν w a b :=
      fun b => div_nonneg (hw_nonneg a b) (le_of_lt hνpos)
    have hτ_sum : ∑ b : B, condWeight ν w a b = 1 := by
      simp_rw [condWeight, ← Finset.sum_div, hw_sum a, div_self (ne_of_gt hνpos)]
    have hscale : ∀ y : B, ultrametricConv w μK (a, y) = ν a * addConv (condWeight ν w a) μK y := by
      intro y
      simp only [ultrametricConv, addConv, condWeight, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hνpos)]
    calc
      ∑ y : B, (ultrametricConv w μK (a, y)) ^ q
          = ∑ y : B, (ν a) ^ q * (addConv (condWeight ν w a) μK y) ^ q := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hscale y, Real.mul_rpow (le_of_lt hνpos) (addConv_nonneg hτ_nonneg hμK_nonneg y)]
      _ = (ν a) ^ q * ∑ y : B, (addConv (condWeight ν w a) μK y) ^ q := by
            rw [← Finset.mul_sum]
      _ ≤ (ν a) ^ q * ∑ b : B, (μK b) ^ q := by
            exact mul_le_mul_of_nonneg_left
              (sum_addConv_rpow_le hq hτ_nonneg hτ_sum hμK_nonneg)
              (Real.rpow_nonneg (le_of_lt hνpos) q)

/-- **Proposition 1.2 ($L^q$-norm submultiplicativity, $1 \le q < \infty$)**:
`(\sum_{a,y} \mu_{s+K}(a,y)^q)^{1/q} \le (\sum_a \nu(a)^q)^{1/q} \cdot (\sum_b \mu_K(b)^q)^{1/q}`. -/
theorem ultrametric_lq_submultiplicative {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hν_nonneg : ∀ a, 0 ≤ ν a)
    (hw_nonneg : ∀ a b, 0 ≤ w a b)
    (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) :
    (∑ x : A × B, (ultrametricConv w μK x) ^ q) ^ (1 / q) ≤
      (∑ a : A, (ν a) ^ q) ^ (1 / q) * (∑ b : B, (μK b) ^ q) ^ (1 / q) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have h1q_nonneg : 0 ≤ 1 / q := div_nonneg zero_le_one (le_of_lt hq_pos)
  have hL_nonneg : 0 ≤ ∑ x : A × B, (ultrametricConv w μK x) ^ q :=
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (ultrametricConv_nonneg hw_nonneg hμK_nonneg x) q
  have hν_sum_nonneg : 0 ≤ ∑ a : A, (ν a) ^ q :=
    Finset.sum_nonneg fun a _ => Real.rpow_nonneg (hν_nonneg a) q
  have hμK_sum_nonneg : 0 ≤ ∑ b : B, (μK b) ^ q :=
    Finset.sum_nonneg fun b _ => Real.rpow_nonneg (hμK_nonneg b) q
  calc
    (∑ x : A × B, (ultrametricConv w μK x) ^ q) ^ (1 / q)
        ≤ ((∑ a : A, (ν a) ^ q) * (∑ b : B, (μK b) ^ q)) ^ (1 / q) :=
          Real.rpow_le_rpow hL_nonneg
            (ultrametric_lq_sum_le hq hν_nonneg hw_nonneg hw_sum hμK_nonneg) h1q_nonneg
    _ = (∑ a : A, (ν a) ^ q) ^ (1 / q) * (∑ b : B, (μK b) ^ q) ^ (1 / q) :=
          Real.mul_rpow hν_sum_nonneg hμK_sum_nonneg

/-- **Proposition 1.2 ($L^\infty$ submultiplicativity, $q = \infty$)**:
`\sup_{a,y} \mu_{s+K}(a,y) \le (\sup_a \nu(a)) \cdot (\sup_b \mu_K(b))`. -/
theorem ultrametric_linfty_submultiplicative {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ}
    (hw_nonneg : ∀ a b, 0 ≤ w a b)
    (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) :
    (⨆ x : A × B, ultrametricConv w μK x) ≤ (⨆ a : A, ν a) * (⨆ b : B, μK b) := by
  have hbdd_ν : BddAbove (Set.range ν) := (Set.finite_range ν).bddAbove
  have hbdd_μK : BddAbove (Set.range μK) := (Set.finite_range μK).bddAbove
  have hsup_μK_nonneg : 0 ≤ ⨆ b : B, μK b :=
    le_trans (hμK_nonneg (Classical.arbitrary B)) (le_ciSup hbdd_μK (Classical.arbitrary B))
  refine ciSup_le fun ⟨a, y⟩ => ?_
  calc
    ultrametricConv w μK (a, y)
        = ∑ b : B, w a b * μK (y - b) := rfl
    _ ≤ ∑ b : B, w a b * (⨆ z : B, μK z) :=
          Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (le_ciSup hbdd_μK (y - b)) (hw_nonneg a b)
    _ = (∑ b : B, w a b) * (⨆ z : B, μK z) := by rw [← Finset.sum_mul]
    _ = ν a * (⨆ z : B, μK z) := by rw [hw_sum a]
    _ ≤ (⨆ c : A, ν c) * (⨆ z : B, μK z) :=
          mul_le_mul_of_nonneg_right (le_ciSup hbdd_ν a) hsup_μK_nonneg

/-! ## Section 2: Rényi ($q > 1$), Min-Entropy ($q = \infty$), and Shannon ($q = 1$) Superadditivity & Exact Component Identity -/

private lemma exists_pos_of_sum_eq_one {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : α, p x = 1) : ∃ x : α, 0 < p x := by
  by_contra h
  push Not at h
  have h0 : ∀ x, p x = 0 := fun x => le_antisymm (h x) (hp x)
  simp [h0] at hsum

private lemma sum_rpow_pos_of_sum_eq_one {α : Type*} [Fintype α] {p : α → ℝ} {q : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : α, p x = 1) : 0 < ∑ x : α, (p x) ^ q := by
  obtain ⟨x₀, hx₀⟩ := exists_pos_of_sum_eq_one hp hsum
  exact Finset.sum_pos' (fun x _ => Real.rpow_nonneg (hp x) q)
    ⟨x₀, Finset.mem_univ x₀, Real.rpow_pos_of_pos hx₀ q⟩

/-- **Proposition 1.2 (Rényi entropy superadditivity, $q > 1$)**:
`H_q(ν) + H_q(μ_K) ≤ H_q(μ_{s+K})` for all `q > 1`. -/
theorem ultrametric_renyi_superadditive {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ} {q : ℝ} (hq : 1 < q)
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hν_sum : ∑ a : A, ν a = 1)
    (hw_nonneg : ∀ a b, 0 ≤ w a b) (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) (hμK_sum : ∑ b : B, μK b = 1) :
    renyiEntropy q ν + renyiEntropy q μK ≤ renyiEntropy q (ultrametricConv w μK) := by
  have hsum_conv : ∑ x : A × B, ultrametricConv w μK x = 1 := by
    rw [sum_ultrametricConv ν w μK hw_sum, hν_sum, hμK_sum, mul_one]
  have hpos_conv : 0 < ∑ x : A × B, (ultrametricConv w μK x) ^ q :=
    sum_rpow_pos_of_sum_eq_one (ultrametricConv_nonneg hw_nonneg hμK_nonneg) hsum_conv
  have hpos_ν : 0 < ∑ a : A, (ν a) ^ q := sum_rpow_pos_of_sum_eq_one hν_nonneg hν_sum
  have hpos_μK : 0 < ∑ b : B, (μK b) ^ q := sum_rpow_pos_of_sum_eq_one hμK_nonneg hμK_sum
  have hlog : Real.log (∑ x : A × B, (ultrametricConv w μK x) ^ q) ≤
      Real.log (∑ a : A, (ν a) ^ q) + Real.log (∑ b : B, (μK b) ^ q) := by
    rw [← Real.log_mul (ne_of_gt hpos_ν) (ne_of_gt hpos_μK)]
    exact Real.log_le_log hpos_conv
      (ultrametric_lq_sum_le (le_of_lt hq) hν_nonneg hw_nonneg hw_sum hμK_nonneg)
  have hcoeff : 1 / (1 - q) ≤ 0 :=
    le_of_lt (div_neg_of_pos_of_neg zero_lt_one (by linarith))
  unfold renyiEntropy
  rw [← mul_add]
  exact mul_le_mul_of_nonpos_left hlog hcoeff

/-- **Proposition 1.2 (Min-entropy superadditivity, $q = \infty$)**:
`H_∞(ν) + H_∞(μ_K) ≤ H_∞(μ_{s+K})`. -/
theorem ultrametric_minEntropy_superadditive {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hν_sum : ∑ a : A, ν a = 1)
    (hw_nonneg : ∀ a b, 0 ≤ w a b) (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) (hμK_sum : ∑ b : B, μK b = 1) :
    minEntropy ν + minEntropy μK ≤ minEntropy (ultrametricConv w μK) := by
  obtain ⟨a₀, ha₀⟩ := exists_pos_of_sum_eq_one hν_nonneg hν_sum
  obtain ⟨b₀, hb₀⟩ := exists_pos_of_sum_eq_one hμK_nonneg hμK_sum
  have : Nonempty A := ⟨a₀⟩
  have : Nonempty B := ⟨b₀⟩
  have hsum_conv : ∑ x : A × B, ultrametricConv w μK x = 1 := by
    rw [sum_ultrametricConv ν w μK hw_sum, hν_sum, hμK_sum, mul_one]
  obtain ⟨x₀, hx₀⟩ := exists_pos_of_sum_eq_one (ultrametricConv_nonneg hw_nonneg hμK_nonneg) hsum_conv
  have hpos_conv : 0 < ⨆ x : A × B, ultrametricConv w μK x :=
    lt_of_lt_of_le hx₀ (le_ciSup (Set.finite_range _).bddAbove x₀)
  have hpos_ν : 0 < ⨆ a : A, ν a :=
    lt_of_lt_of_le ha₀ (le_ciSup (Set.finite_range _).bddAbove a₀)
  have hpos_μK : 0 < ⨆ b : B, μK b :=
    lt_of_lt_of_le hb₀ (le_ciSup (Set.finite_range _).bddAbove b₀)
  have hlog : Real.log (⨆ x : A × B, ultrametricConv w μK x) ≤
      Real.log (⨆ a : A, ν a) + Real.log (⨆ b : B, μK b) := by
    rw [← Real.log_mul (ne_of_gt hpos_ν) (ne_of_gt hpos_μK)]
    exact Real.log_le_log hpos_conv
      (ultrametric_linfty_submultiplicative hw_nonneg hw_sum hμK_nonneg)
  unfold minEntropy
  linarith

private lemma negMulLog_mul_of_nonneg {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Real.negMulLog (c * t) = t * Real.negMulLog c + c * Real.negMulLog t := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.negMulLog]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.negMulLog]
    · unfold Real.negMulLog
      rw [Real.log_mul (ne_of_gt hc_pos) (ne_of_gt ht_pos)]
      ring

/-- Concavity of Shannon entropy under group convolution: `H_1(μ_K) ≤ H_1(τ * μ_K)`. -/
theorem shannonEntropy_addConv_ge {B : Type*} [Fintype B] [AddGroup B]
    {τ μK : B → ℝ}
    (hτ_nonneg : ∀ b, 0 ≤ τ b) (hτ_sum : ∑ b : B, τ b = 1)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) :
    shannonEntropy μK ≤ shannonEntropy (addConv τ μK) := by
  have hpoint : ∀ y : B,
      ∑ b : B, τ b * Real.negMulLog (μK (y - b)) ≤ Real.negMulLog (addConv τ μK y) := by
    intro y
    have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := τ)
      (p := fun b => μK (y - b)) (fun b _ => hτ_nonneg b) hτ_sum (fun b _ => hμK_nonneg (y - b))
    exact h
  calc
    shannonEntropy μK
        = (∑ b : B, τ b) * shannonEntropy μK := by rw [hτ_sum, one_mul]
    _ = ∑ b : B, τ b * ∑ z : B, Real.negMulLog (μK z) := by
          rw [Finset.sum_mul]; rfl
    _ = ∑ b : B, τ b * ∑ y : B, Real.negMulLog (μK (y - b)) := by
          simp_rw [sum_sub_right (fun z => Real.negMulLog (μK z))]
    _ = ∑ y : B, ∑ b : B, τ b * Real.negMulLog (μK (y - b)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ y : B, Real.negMulLog (addConv τ μK y) :=
          Finset.sum_le_sum fun y _ => hpoint y

/-- Non-negativity of every convolution entropy-gain term: `0 ≤ H_1(τ * μ_K) - H_1(μ_K)`. -/
theorem shannonEntropy_addConv_sub_nonneg {B : Type*} [Fintype B] [AddGroup B]
    {τ μK : B → ℝ}
    (hτ_nonneg : ∀ b, 0 ≤ τ b) (hτ_sum : ∑ b : B, τ b = 1)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) :
    0 ≤ shannonEntropy (addConv τ μK) - shannonEntropy μK :=
  sub_nonneg.mpr (shannonEntropy_addConv_ge hτ_nonneg hτ_sum hμK_nonneg)

/-- Exact ultrametric conditional-entropy decomposition for Shannon entropy ($q = 1$):
`H_1(μ_{s+K}) = H_1(ν) + ∑_{a : ν(a) > 0} ν(a) H_1(τ_a * μ_K)`. -/
theorem ultrametric_shannon_decomp {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a)
    (hw_nonneg : ∀ a b, 0 ≤ w a b) (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) (hμK_sum : ∑ b : B, μK b = 1) :
    shannonEntropy (ultrametricConv w μK) =
      shannonEntropy ν +
        ∑ a ∈ Finset.univ.filter (fun a => 0 < ν a),
          ν a * shannonEntropy (addConv (condWeight ν w a) μK) := by
  have hfiber : ∀ a : A,
      ∑ y : B, Real.negMulLog (ultrametricConv w μK (a, y)) =
        Real.negMulLog (ν a) +
          if 0 < ν a then ν a * shannonEntropy (addConv (condWeight ν w a) μK) else 0 := by
    intro a
    rcases eq_or_lt_of_le (hν_nonneg a) with hν0 | hνpos
    · have hw0 : ∀ b, w a b = 0 := fun b => by
        have hle : w a b ≤ ∑ c : B, w a c :=
          Finset.single_le_sum (fun c _ => hw_nonneg a c) (Finset.mem_univ b)
        linarith [hw_nonneg a b, hw_sum a]
      have hzero : ∀ y : B, ultrametricConv w μK (a, y) = 0 := fun y => by
        simp [ultrametricConv, addConv, hw0]
      simp [hzero, ← hν0, Real.negMulLog]
    · have hτ_nonneg : ∀ b, 0 ≤ condWeight ν w a b :=
        fun b => div_nonneg (hw_nonneg a b) (le_of_lt hνpos)
      have hτ_sum : ∑ b : B, condWeight ν w a b = 1 := by
        simp_rw [condWeight, ← Finset.sum_div, hw_sum a, div_self (ne_of_gt hνpos)]
      have hconv_sum : ∑ y : B, addConv (condWeight ν w a) μK y = 1 := by
        rw [sum_addConv, hτ_sum, hμK_sum, mul_one]
      have hscale : ∀ y : B,
          ultrametricConv w μK (a, y) = ν a * addConv (condWeight ν w a) μK y := by
        intro y
        simp only [ultrametricConv, addConv, condWeight, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hνpos)]
      simp only [hνpos, ↓reduceIte]
      calc
        ∑ y : B, Real.negMulLog (ultrametricConv w μK (a, y))
            = ∑ y : B, (addConv (condWeight ν w a) μK y * Real.negMulLog (ν a) +
                ν a * Real.negMulLog (addConv (condWeight ν w a) μK y)) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [hscale y, negMulLog_mul_of_nonneg (le_of_lt hνpos)
                (addConv_nonneg hτ_nonneg hμK_nonneg y)]
        _ = (∑ y : B, addConv (condWeight ν w a) μK y) * Real.negMulLog (ν a) +
              ν a * ∑ y : B, Real.negMulLog (addConv (condWeight ν w a) μK y) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = Real.negMulLog (ν a) + ν a * shannonEntropy (addConv (condWeight ν w a) μK) := by
              rw [hconv_sum, one_mul]; rfl
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  simp_rw [hfiber, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rfl

/-- **Theorem 1.3 Step A (Exact Ultrametric Shannon Component Identity)**:
`∑_{a : ν(a) > 0} ν(a) (H_1(τ_a * μ_K) - H_1(μ_K)) = H_1(μ_{s+K}) - H_1(ν) - H_1(μ_K)`. -/
theorem ultrametric_shannon_component_identity {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hν_sum : ∑ a : A, ν a = 1)
    (hw_nonneg : ∀ a b, 0 ≤ w a b) (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) (hμK_sum : ∑ b : B, μK b = 1) :
    ∑ a ∈ Finset.univ.filter (fun a => 0 < ν a),
        ν a * (shannonEntropy (addConv (condWeight ν w a) μK) - shannonEntropy μK) =
      shannonEntropy (ultrametricConv w μK) - shannonEntropy ν - shannonEntropy μK := by
  have hpos_sum : ∑ a ∈ Finset.univ.filter (fun a => 0 < ν a), ν a = 1 := by
    rw [← hν_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    exact le_antisymm ha (hν_nonneg a)
  have hdecomp := ultrametric_shannon_decomp hν_nonneg hw_nonneg hw_sum hμK_nonneg hμK_sum
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpos_sum, one_mul]
  linarith

/-- **Proposition 1.2 (Shannon entropy superadditivity, $q = 1$)**:
`H_1(ν) + H_1(μ_K) ≤ H_1(μ_{s+K})`. -/
theorem ultrametric_shannon_superadditive {A B : Type*} [Fintype A] [Fintype B] [AddGroup B]
    {ν : A → ℝ} {w : A → B → ℝ} {μK : B → ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hν_sum : ∑ a : A, ν a = 1)
    (hw_nonneg : ∀ a b, 0 ≤ w a b) (hw_sum : ∀ a, ∑ b : B, w a b = ν a)
    (hμK_nonneg : ∀ b, 0 ≤ μK b) (hμK_sum : ∑ b : B, μK b = 1) :
    shannonEntropy ν + shannonEntropy μK ≤ shannonEntropy (ultrametricConv w μK) := by
  have hid := ultrametric_shannon_component_identity hν_nonneg hν_sum hw_nonneg hw_sum
    hμK_nonneg hμK_sum
  have hnonneg : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a => 0 < ν a),
      ν a * (shannonEntropy (addConv (condWeight ν w a) μK) - shannonEntropy μK) := by
    refine Finset.sum_nonneg fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hτ_nonneg : ∀ b, 0 ≤ condWeight ν w a b :=
      fun b => div_nonneg (hw_nonneg a b) (le_of_lt ha)
    have hτ_sum : ∑ b : B, condWeight ν w a b = 1 := by
      simp_rw [condWeight, ← Finset.sum_div, hw_sum a, div_self (ne_of_gt ha)]
    exact mul_nonneg (le_of_lt ha)
      (shannonEntropy_addConv_sub_nonneg hτ_nonneg hτ_sum hμK_nonneg)
  linarith

/-! ## Section 3: Joint Markov & Reverse-Markov Good-Component Extraction -/

/-- Markov inequality for the bad set `{a : g a > δ}`:
`ν({a : g a > δ}) ≤ ε₁ / δ`. -/
theorem markov_bad_mass_le {A : Type*} [Fintype A]
    {ν g : A → ℝ} {ε₁ δ : ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hg_nonneg : ∀ a, 0 ≤ g a)
    (hδ : 0 < δ) (hsum_g : ∑ a : A, ν a * g a ≤ ε₁) :
    ∑ a ∈ Finset.univ.filter (fun a => δ < g a), ν a ≤ ε₁ / δ := by
  rw [le_div_iff₀ hδ]
  calc
    (∑ a ∈ Finset.univ.filter (fun a => δ < g a), ν a) * δ
        = ∑ a ∈ Finset.univ.filter (fun a => δ < g a), ν a * δ := by rw [Finset.sum_mul]
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a => δ < g a), ν a * g a := by
          refine Finset.sum_le_sum fun a ha => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact mul_le_mul_of_nonneg_left (le_of_lt ha) (hν_nonneg a)
    _ ≤ ∑ a : A, ν a * g a :=
          Finset.sum_le_univ_sum_of_nonneg fun a => mul_nonneg (hν_nonneg a) (hg_nonneg a)
    _ ≤ ε₁ := hsum_g

/-- Strict Markov bound: if `∑ ν(a) g(a) < (γ / 2) * δ`, then `ν({a : g a > δ}) < γ / 2`. -/
theorem markov_bad_mass_lt {A : Type*} [Fintype A]
    {ν g : A → ℝ} {γ δ : ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hg_nonneg : ∀ a, 0 ≤ g a)
    (hδ : 0 < δ) (hsum_g : ∑ a : A, ν a * g a < (γ / 2) * δ) :
    ∑ a ∈ Finset.univ.filter (fun a => δ < g a), ν a < γ / 2 := by
  have hle := markov_bad_mass_le hν_nonneg hg_nonneg hδ (le_refl (∑ a : A, ν a * g a))
  have hlt : (∑ a : A, ν a * g a) / δ < γ / 2 := (div_lt_iff₀ hδ).mpr hsum_g
  exact lt_of_le_of_lt hle hlt

/-- Reverse Markov inequality for bounded component entropies `h a ≤ Hmax`:
if `∑ ν(a) h(a) ≥ γ * Hmax`, then `ν({a : h a ≥ (γ / 2) * Hmax}) ≥ γ / 2`. -/
theorem reverse_markov_high_mass_ge {A : Type*} [Fintype A]
    {ν h : A → ℝ} {γ Hmax : ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hν_sum : ∑ a : A, ν a = 1)
    (hh_le : ∀ a, h a ≤ Hmax) (hHmax : 0 < Hmax) (hγ : 0 ≤ γ)
    (hsum_h : γ * Hmax ≤ ∑ a : A, ν a * h a) :
    γ / 2 ≤ ∑ a ∈ Finset.univ.filter (fun a => (γ / 2) * Hmax ≤ h a), ν a := by
  set Sh := Finset.univ.filter (fun a => (γ / 2) * Hmax ≤ h a)
  set Slow := Finset.univ.filter (fun a => ¬ (γ / 2) * Hmax ≤ h a)
  have hsplit : ∑ a : A, ν a * h a =
      (∑ a ∈ Sh, ν a * h a) + ∑ a ∈ Slow, ν a * h a :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have h1 : ∑ a ∈ Sh, ν a * h a ≤ (∑ a ∈ Sh, ν a) * Hmax := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hh_le a) (hν_nonneg a)
  have h2 : ∑ a ∈ Slow, ν a * h a ≤ (γ / 2) * Hmax := by
    have hlow_sum : ∑ a ∈ Slow, ν a ≤ 1 := by
      rw [← hν_sum]
      exact Finset.sum_le_univ_sum_of_nonneg hν_nonneg
    calc
      ∑ a ∈ Slow, ν a * h a
          ≤ ∑ a ∈ Slow, ν a * ((γ / 2) * Hmax) := by
            refine Finset.sum_le_sum fun a ha => ?_
            simp only [Slow, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha
            exact mul_le_mul_of_nonneg_left (le_of_lt ha) (hν_nonneg a)
      _ = (∑ a ∈ Slow, ν a) * ((γ / 2) * Hmax) := by rw [← Finset.sum_mul]
      _ ≤ 1 * ((γ / 2) * Hmax) :=
            mul_le_mul_of_nonneg_right hlow_sum
              (mul_nonneg (div_nonneg hγ zero_le_two) (le_of_lt hHmax))
      _ = (γ / 2) * Hmax := one_mul _
  have hmul : (γ / 2) * Hmax ≤ (∑ a ∈ Sh, ν a) * Hmax := by linarith
  exact le_of_mul_le_mul_right hmul hHmax

/-- Quantitative lower bound on the `ν`-mass of good components
`{a : g a ≤ δ ∧ (γ / 2) * Hmax ≤ h a}`: mass is at least `γ / 2 - ε₁ / δ`. -/
theorem zero_entropy_gain_good_component_mass {A : Type*} [Fintype A]
    {ν g h : A → ℝ} {ε₁ γ δ Hmax : ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hν_sum : ∑ a : A, ν a = 1)
    (hg_nonneg : ∀ a, 0 ≤ g a) (hh_le : ∀ a, h a ≤ Hmax)
    (hHmax : 0 < Hmax) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hsum_g : ∑ a : A, ν a * g a ≤ ε₁)
    (hsum_h : γ * Hmax ≤ ∑ a : A, ν a * h a) :
    γ / 2 - ε₁ / δ ≤
      ∑ a ∈ Finset.univ.filter (fun a => g a ≤ δ ∧ (γ / 2) * Hmax ≤ h a), ν a := by
  set Sgood := Finset.univ.filter (fun a => g a ≤ δ ∧ (γ / 2) * Hmax ≤ h a)
  set Sh := Finset.univ.filter (fun a => (γ / 2) * Hmax ≤ h a)
  set Sbad := Finset.univ.filter (fun a => δ < g a)
  have hsub : Sh ⊆ Sgood ∪ Sbad := by
    intro a ha
    simp only [Sh, Sgood, Sbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha ⊢
    rcases le_or_gt (g a) δ with hle | hgt
    · exact Or.inl ⟨hle, ha⟩
    · exact Or.inr hgt
  have hdisj : Disjoint Sgood Sbad := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Sgood, Sbad, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    linarith
  have hle_union : ∑ a ∈ Sh, ν a ≤ (∑ a ∈ Sgood, ν a) + ∑ a ∈ Sbad, ν a := by
    calc
      ∑ a ∈ Sh, ν a ≤ ∑ a ∈ Sgood ∪ Sbad, ν a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hν_nonneg a
      _ = (∑ a ∈ Sgood, ν a) + ∑ a ∈ Sbad, ν a :=
        Finset.sum_union hdisj
  have hrev := reverse_markov_high_mass_ge hν_nonneg hν_sum hh_le hHmax hγ hsum_h
  have hmarkov := markov_bad_mass_le hν_nonneg hg_nonneg hδ hsum_g
  linarith

/-- **Theorem 1.3 Step A (Joint Markov + Reverse-Markov Good-Component Existence)**:
If `∑ ν(a) g(a) ≤ ε₁ < (γ / 2) * δ` and `∑ ν(a) h(a) ≥ γ * Hmax` with `0 ≤ g(a)` and
`h(a) ≤ Hmax`, then there exists a component `a` with `ν(a) > 0`, `g(a) ≤ δ`, and
`h(a) ≥ (γ / 2) * Hmax`. -/
theorem zero_entropy_gain_good_component_exists {A : Type*} [Fintype A]
    {ν g h : A → ℝ} {ε₁ γ δ Hmax : ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hν_sum : ∑ a : A, ν a = 1)
    (hg_nonneg : ∀ a, 0 ≤ g a) (hh_le : ∀ a, h a ≤ Hmax)
    (hHmax : 0 < Hmax) (hγ : 0 < γ) (hδ : 0 < δ)
    (hsum_g : ∑ a : A, ν a * g a ≤ ε₁)
    (hsum_h : γ * Hmax ≤ ∑ a : A, ν a * h a)
    (hε : ε₁ < (γ / 2) * δ) :
    ∃ a : A, 0 < ν a ∧ g a ≤ δ ∧ (γ / 2) * Hmax ≤ h a := by
  have hmass := zero_entropy_gain_good_component_mass hν_nonneg hν_sum hg_nonneg hh_le
    hHmax (le_of_lt hγ) hδ hsum_g hsum_h
  have hpos : 0 < ∑ a ∈ Finset.univ.filter (fun a => g a ≤ δ ∧ (γ / 2) * Hmax ≤ h a), ν a := by
    have hdiv : ε₁ / δ < γ / 2 := (div_lt_iff₀ hδ).mpr hε
    linarith
  obtain ⟨a, ha_mem, ha_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
  exact ⟨a, lt_of_le_of_ne (hν_nonneg a) (Ne.symm ha_pos), ha_mem.1, ha_mem.2⟩

/-- Convenience specialization of `zero_entropy_gain_good_component_exists` under
`ε₁ ≤ (γ / 4) * δ`. -/
theorem zero_entropy_gain_good_component_exists_quarter {A : Type*} [Fintype A]
    {ν g h : A → ℝ} {ε₁ γ δ Hmax : ℝ}
    (hν_nonneg : ∀ a, 0 ≤ ν a) (hν_sum : ∑ a : A, ν a = 1)
    (hg_nonneg : ∀ a, 0 ≤ g a) (hh_le : ∀ a, h a ≤ Hmax)
    (hHmax : 0 < Hmax) (hγ : 0 < γ) (hδ : 0 < δ)
    (hsum_g : ∑ a : A, ν a * g a ≤ ε₁)
    (hsum_h : γ * Hmax ≤ ∑ a : A, ν a * h a)
    (hε : ε₁ ≤ (γ / 4) * δ) :
    ∃ a : A, 0 < ν a ∧ g a ≤ δ ∧ (γ / 2) * Hmax ≤ h a :=
  zero_entropy_gain_good_component_exists hν_nonneg hν_sum hg_nonneg hh_le hHmax hγ hδ
    hsum_g hsum_h (lt_of_le_of_lt hε (by nlinarith))

/-! ## Section 4: Finite-Depth Exact-Dimensionality Partition-Shift Identity & Telescope -/

/-- Product probability of a length-`n` cylinder word `w : Fin n → Fin k`. -/
def wordProb {k : ℕ} (p : Fin k → ℝ) {n : ℕ} (w : Fin n → Fin k) : ℝ :=
  ∏ j : Fin n, p (w j)

/-- Pushforward probability `μ_n(x) = ℙ_n(π_n = x)` of `wordProb p` under `πn`. -/
def codingMeasure {k n : ℕ} {α : Type*} [DecidableEq α]
    (p : Fin k → ℝ) (πn : (Fin n → Fin k) → α) (x : α) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w => πn w = x), wordProb p w

/-- Joint mass `ℙ_{n+1}(head = i ∧ π_{n+1} = x)`. -/
def headCodingJoint {k n : ℕ} {α : Type*} [DecidableEq α]
    (p : Fin k → ℝ) (πn1 : (Fin (n + 1) → Fin k) → α) (i : Fin k) (x : α) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u => u 0 = i ∧ πn1 u = x), wordProb p u

/-- Conditional probability `ℙ_{n+1}([head = i] | π_{n+1} = x)`. -/
noncomputable def condHeadProb {k n : ℕ} {α : Type*} [DecidableEq α]
    (p : Fin k → ℝ) (πn1 : (Fin (n + 1) → Fin k) → α) (i : Fin k) (x : α) : ℝ :=
  headCodingJoint p πn1 i x / codingMeasure p πn1 x

/-- Conditional Shannon entropy `H(𝒫 | ℬ_{n+1})` of the head symbol given `π_{n+1}`. -/
noncomputable def condHeadEntropy {k n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : Fin k → ℝ) (πn1 : (Fin (n + 1) → Fin k) → α) : ℝ :=
  ∑ x : α, codingMeasure p πn1 x * ∑ i : Fin k, Real.negMulLog (condHeadProb p πn1 i x)

/-- Exact ultrametric partition-shift identity `𝒫 ∨ ℬ_{n+1} = 𝒫 ∨ σ⁻¹ ℬ_n`:
fixing the head symbol `i`, two words have the same level-`(n+1)` code iff their tails
have the same level-`n` code. -/
def PartitionShiftEquiv {k n : ℕ} {αn αn1 : Type*}
    (πn : (Fin n → Fin k) → αn) (πn1 : (Fin (n + 1) → Fin k) → αn1) : Prop :=
  ∀ (i : Fin k) (w w' : Fin n → Fin k),
    πn1 (Fin.cons i w) = πn1 (Fin.cons i w') ↔ πn w = πn w'

/-- Atom-level equivalence formulation of `𝒫 ∨ ℬ_{n+1} = 𝒫 ∨ σ⁻¹ ℬ_n`. -/
lemma partitionShiftEquiv_iff_atoms {k n : ℕ} {αn αn1 : Type*}
    (πn : (Fin n → Fin k) → αn) (πn1 : (Fin (n + 1) → Fin k) → αn1) :
    PartitionShiftEquiv πn πn1 ↔
      ∀ u v : Fin (n + 1) → Fin k,
        (u 0 = v 0 ∧ πn1 u = πn1 v) ↔ (u 0 = v 0 ∧ πn (Fin.tail u) = πn (Fin.tail v)) := by
  constructor
  · intro h u v
    constructor
    · rintro ⟨hhead, hcode⟩
      refine ⟨hhead, ?_⟩
      have hu : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
      have hv : Fin.cons (u 0) (Fin.tail v) = v := by rw [hhead]; exact Fin.cons_self_tail v
      rw [← h (u 0), hu, hv]
      exact hcode
    · rintro ⟨hhead, htail⟩
      refine ⟨hhead, ?_⟩
      have hu : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
      have hv : Fin.cons (u 0) (Fin.tail v) = v := by rw [hhead]; exact Fin.cons_self_tail v
      rw [← hu, ← hv, h (u 0)]
      exact htail
  · intro h i w w'
    have h0 := h (Fin.cons i w) (Fin.cons i w')
    simpa [Fin.cons_zero, Fin.tail_cons] using h0

/-- Suffix of length `m` of a length-`n` word `w` (for `m ≤ n`). -/
def wordSuffix {k n : ℕ} (w : Fin n → Fin k) (m : ℕ) (hm : m ≤ n) : Fin m → Fin k :=
  fun r => w ⟨n - m + r.val, by omega⟩

lemma wordSuffix_zero {k n : ℕ} (w : Fin n → Fin k) :
    wordSuffix w 0 (Nat.zero_le n) = Fin.elim0 := by
  funext r
  exact Fin.elim0 r

lemma wordSuffix_self {k n : ℕ} (w : Fin n → Fin k) :
    wordSuffix w n le_rfl = w := by
  funext r
  simp [wordSuffix]

lemma wordSuffix_tail {k n m : ℕ} (u : Fin (n + 1) → Fin k) (hm : m ≤ n) :
    wordSuffix (Fin.tail u) m hm = wordSuffix u m (Nat.le_succ_of_le hm) := by
  funext r
  simp only [wordSuffix, Fin.tail]
  congr 1
  ext
  simp only [Fin.val_succ]
  omega

lemma wordProb_cons {k n : ℕ} (p : Fin k → ℝ) (i : Fin k) (w : Fin n → Fin k) :
    wordProb p (Fin.cons i w) = p i * wordProb p w := by
  unfold wordProb
  rw [Fin.prod_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

lemma wordProb_pos {k n : ℕ} {p : Fin k → ℝ} (hp_pos : ∀ i, 0 < p i)
    (w : Fin n → Fin k) : 0 < wordProb p w :=
  Finset.prod_pos fun j _ => hp_pos (w j)

lemma wordProb_nonneg {k n : ℕ} {p : Fin k → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i)
    (w : Fin n → Fin k) : 0 ≤ wordProb p w :=
  Finset.prod_nonneg fun j _ => hp_nonneg (w j)

lemma sum_wordProb {k : ℕ} {p : Fin k → ℝ} (hp_sum : ∑ i : Fin k, p i = 1) :
    ∀ n : ℕ, ∑ w : Fin n → Fin k, wordProb p w = 1
  | 0 => by simp [wordProb]
  | n + 1 => by
      rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin k))
        (fun x => wordProb p (Fin.cons x.1 x.2)) (wordProb p) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [wordProb_cons, ← Finset.mul_sum, sum_wordProb hp_sum n, mul_one, hp_sum]

lemma codingMeasure_pos {k n : ℕ} {α : Type*} [DecidableEq α]
    {p : Fin k → ℝ} (hp_pos : ∀ i, 0 < p i)
    (πn : (Fin n → Fin k) → α) (w : Fin n → Fin k) :
    0 < codingMeasure p πn (πn w) := by
  unfold codingMeasure
  exact Finset.sum_pos' (fun u _ => le_of_lt (wordProb_pos hp_pos u))
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩, wordProb_pos hp_pos w⟩

lemma codingMeasure_zero_level {k : ℕ} {α : Type*} [DecidableEq α]
    (p : Fin k → ℝ) (π0 : (Fin 0 → Fin k) → α) (w : Fin 0 → Fin k) :
    codingMeasure p π0 (π0 w) = 1 := by
  unfold codingMeasure
  have hfilt : Finset.univ.filter (fun u : Fin 0 → Fin k => π0 u = π0 w) = {w} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have huw : u = w := Subsingleton.elim u w
    subst huw
    simp
  rw [hfilt, Finset.sum_singleton]
  simp [wordProb]

lemma headCodingJoint_eq_mul_codingMeasure {k n : ℕ} {αn αn1 : Type*}
    [DecidableEq αn] [DecidableEq αn1]
    {p : Fin k → ℝ} {πn : (Fin n → Fin k) → αn} {πn1 : (Fin (n + 1) → Fin k) → αn1}
    (hshift : PartitionShiftEquiv πn πn1) (i : Fin k) (w : Fin n → Fin k) :
    headCodingJoint p πn1 i (πn1 (Fin.cons i w)) = p i * codingMeasure p πn (πn w) := by
  unfold headCodingJoint codingMeasure
  rw [Finset.mul_sum]
  refine Finset.sum_nbij Fin.tail ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hu' : Fin.cons i (Fin.tail u) = u := by
      rw [← hu.1]; exact Fin.cons_self_tail u
    rw [← hshift i (Fin.tail u) w, hu']
    exact hu.2
  · intro u₁ hu₁ u₂ hu₂ htail
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    calc
      u₁ = Fin.cons (u₁ 0) (Fin.tail u₁) := (Fin.cons_self_tail u₁).symm
      _ = Fin.cons i (Fin.tail u₁) := by rw [hu₁.1]
      _ = Fin.cons i (Fin.tail u₂) := by rw [htail]
      _ = Fin.cons (u₂ 0) (Fin.tail u₂) := by rw [hu₂.1]
      _ = u₂ := Fin.cons_self_tail u₂
  · intro w' hw'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
    refine ⟨Fin.cons i w', Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp, (hshift i w' w).mpr hw'⟩), by simp⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hu' : Fin.cons i (Fin.tail u) = u := by
      rw [← hu.1]; exact Fin.cons_self_tail u
    conv_lhs => rw [← hu']
    exact wordProb_cons p i (Fin.tail u)

/-- Exact conditional-head probability formula under `𝒫 ∨ ℬ_{n+1} = 𝒫 ∨ σ⁻¹ ℬ_n`:
`ℙ_{n+1}([head = i] | π_{n+1} = π_{n+1}(i :: w)) = p_i * μ_n(π_n(w)) / μ_{n+1}(π_{n+1}(i :: w))`. -/
theorem condHeadProb_eq {k n : ℕ} {αn αn1 : Type*}
    [DecidableEq αn] [DecidableEq αn1]
    {p : Fin k → ℝ} {πn : (Fin n → Fin k) → αn} {πn1 : (Fin (n + 1) → Fin k) → αn1}
    (hshift : PartitionShiftEquiv πn πn1) (i : Fin k) (w : Fin n → Fin k) :
    condHeadProb p πn1 i (πn1 (Fin.cons i w)) =
      (p i * codingMeasure p πn (πn w)) / codingMeasure p πn1 (πn1 (Fin.cons i w)) := by
  unfold condHeadProb
  rw [headCodingJoint_eq_mul_codingMeasure hshift i w]

/-- **Finite-Depth Exact-Dimensionality Pointwise Partition-Shift Identity**:
`-\log \mu_{n+1}(\pi_{n+1}(i :: w)) - (-\log \mu_n(\pi_n(w))) = -\log p_i - (-\log \mathbb{P}_{n+1}([\text{head} = i] \mid \pi_{n+1} = \pi_{n+1}(i :: w)))`. -/
theorem exact_dim_partition_shift_identity {k n : ℕ} {αn αn1 : Type*}
    [DecidableEq αn] [DecidableEq αn1]
    {p : Fin k → ℝ} (hp_pos : ∀ i, 0 < p i)
    {πn : (Fin n → Fin k) → αn} {πn1 : (Fin (n + 1) → Fin k) → αn1}
    (hshift : PartitionShiftEquiv πn πn1) (i : Fin k) (w : Fin n → Fin k) :
    -Real.log (codingMeasure p πn1 (πn1 (Fin.cons i w))) -
        (-Real.log (codingMeasure p πn (πn w))) =
      -Real.log (p i) -
        (-Real.log (condHeadProb p πn1 i (πn1 (Fin.cons i w)))) := by
  have hp_i : 0 < p i := hp_pos i
  have hμn : 0 < codingMeasure p πn (πn w) := codingMeasure_pos hp_pos πn w
  have hμn1 : 0 < codingMeasure p πn1 (πn1 (Fin.cons i w)) :=
    codingMeasure_pos hp_pos πn1 (Fin.cons i w)
  rw [condHeadProb_eq hshift i w,
    Real.log_div (ne_of_gt (mul_pos hp_i hμn)) (ne_of_gt hμn1),
    Real.log_mul (ne_of_gt hp_i) (ne_of_gt hμn)]
  ring

/-- **Finite-Depth Exact-Dimensionality Pointwise Telescope**:
Summing `exact_dim_partition_shift_identity` over `j = 0, ..., n - 1` yields
`-\log \mu_n(\pi_n(w)) = \sum_{j < n} (-\log p(w_j)) - \sum_{j < n} (-\log \mathbb{P}_{j+1}([\text{head} = (\text{suf}_{j+1} w)_0] \mid \pi_{j+1} = \pi_{j+1}(\text{suf}_{j+1} w)))`. -/
theorem exact_dim_telescope {k : ℕ} {α : ℕ → Type*} [∀ m, DecidableEq (α m)]
    {p : Fin k → ℝ} (hp_pos : ∀ i, 0 < p i)
    (π : ∀ m : ℕ, (Fin m → Fin k) → α m)
    (hshift : ∀ m : ℕ, PartitionShiftEquiv (π m) (π (m + 1))) :
    ∀ (n : ℕ) (w : Fin n → Fin k),
      -Real.log (codingMeasure p (π n) (π n w)) =
        (∑ j : Fin n, -Real.log (p (w j))) -
          ∑ j : Fin n,
            -Real.log (condHeadProb p (π (j.val + 1))
              (wordSuffix w (j.val + 1) j.isLt 0)
              (π (j.val + 1) (wordSuffix w (j.val + 1) j.isLt)))
  | 0, w => by
      simp [codingMeasure_zero_level]
  | n + 1, u => by
      have hstep := exact_dim_partition_shift_identity hp_pos (hshift n) (u 0) (Fin.tail u)
      have hu : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
      rw [hu] at hstep
      have hih := exact_dim_telescope hp_pos π hshift n (Fin.tail u)
      have hsum_p : ∑ j : Fin (n + 1), -Real.log (p (u j)) =
          -Real.log (p (u 0)) + ∑ j : Fin n, -Real.log (p (Fin.tail u j)) := by
        rw [Fin.sum_univ_succ]
        rfl
      have hsum_cond :
          (∑ j : Fin (n + 1),
            -Real.log (condHeadProb p (π (j.val + 1))
              (wordSuffix u (j.val + 1) j.isLt 0)
              (π (j.val + 1) (wordSuffix u (j.val + 1) j.isLt)))) =
          (∑ j : Fin n,
            -Real.log (condHeadProb p (π (j.val + 1))
              (wordSuffix (Fin.tail u) (j.val + 1) j.isLt 0)
              (π (j.val + 1) (wordSuffix (Fin.tail u) (j.val + 1) j.isLt)))) +
          -Real.log (condHeadProb p (π (n + 1)) (u 0) (π (n + 1) u)) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.val_castSucc]
          rw [wordSuffix_tail u j.isLt]
        · simp only [Fin.val_last]
          rw [wordSuffix_self u]
      linarith

private lemma sum_wordProb_negLog_codingMeasure {k m : ℕ} {αm : Type*} [Fintype αm] [DecidableEq αm]
    (p : Fin k → ℝ) (πm : (Fin m → Fin k) → αm) :
    ∑ w : Fin m → Fin k, wordProb p w * (-Real.log (codingMeasure p πm (πm w))) =
      shannonEntropy (codingMeasure p πm) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := πm) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  unfold shannonEntropy
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcongr : ∑ w ∈ Finset.univ.filter (fun w => πm w = x),
      wordProb p w * (-Real.log (codingMeasure p πm (πm w))) =
      ∑ w ∈ Finset.univ.filter (fun w => πm w = x),
      wordProb p w * (-Real.log (codingMeasure p πm x)) :=
    Finset.sum_congr rfl fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [hw]
  rw [hcongr, ← Finset.sum_mul]
  change codingMeasure p πm x * (-Real.log (codingMeasure p πm x)) =
    Real.negMulLog (codingMeasure p πm x)
  unfold Real.negMulLog
  ring

private lemma sum_wordProb_negLog_condHeadProb {k n : ℕ} {αn1 : Type*} [Fintype αn1] [DecidableEq αn1]
    {p : Fin k → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (πn1 : (Fin (n + 1) → Fin k) → αn1) :
    ∑ u : Fin (n + 1) → Fin k,
        wordProb p u * (-Real.log (condHeadProb p πn1 (u 0) (πn1 u))) =
      condHeadEntropy p πn1 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => (πn1 u, u 0))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Fintype.sum_prod_type]
  unfold condHeadEntropy
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilt : Finset.univ.filter (fun u : Fin (n + 1) → Fin k => (πn1 u, u 0) = (x, i)) =
      Finset.univ.filter (fun u : Fin (n + 1) → Fin k => u 0 = i ∧ πn1 u = x) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    tauto
  rw [hfilt]
  have hcongr : ∑ u ∈ Finset.univ.filter (fun u => u 0 = i ∧ πn1 u = x),
      wordProb p u * (-Real.log (condHeadProb p πn1 (u 0) (πn1 u))) =
      ∑ u ∈ Finset.univ.filter (fun u => u 0 = i ∧ πn1 u = x),
      wordProb p u * (-Real.log (condHeadProb p πn1 i x)) :=
    Finset.sum_congr rfl fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [hu.1, hu.2]
  rw [hcongr, ← Finset.sum_mul]
  change headCodingJoint p πn1 i x * (-Real.log (condHeadProb p πn1 i x)) =
    codingMeasure p πn1 x * Real.negMulLog (condHeadProb p πn1 i x)
  by_cases hμ : codingMeasure p πn1 x = 0
  · have hjoint_le : headCodingJoint p πn1 i x ≤ codingMeasure p πn1 x :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact hu.2)
        (fun u _ _ => wordProb_nonneg hp_nonneg u)
    have hjoint_nonneg : 0 ≤ headCodingJoint p πn1 i x :=
      Finset.sum_nonneg fun u _ => wordProb_nonneg hp_nonneg u
    have hjoint0 : headCodingJoint p πn1 i x = 0 := le_antisymm (by linarith) hjoint_nonneg
    rw [hμ, hjoint0]
    ring
  · have hmul : headCodingJoint p πn1 i x = codingMeasure p πn1 x * condHeadProb p πn1 i x := by
      unfold condHeadProb
      rw [mul_div_cancel₀ _ hμ]
    rw [hmul]
    unfold Real.negMulLog
    ring

/-- One-step expectation of the partition-shift identity:
`H_1(\mu_{n+1}) - H_1(\mu_n) = H_1(p) - H(\mathcal{P} \mid \mathcal{B}_{n+1})`. -/
theorem exact_dim_entropy_step {k n : ℕ} {αn αn1 : Type*}
    [Fintype αn] [DecidableEq αn] [Fintype αn1] [DecidableEq αn1]
    {p : Fin k → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin k, p i = 1)
    {πn : (Fin n → Fin k) → αn} {πn1 : (Fin (n + 1) → Fin k) → αn1}
    (hshift : PartitionShiftEquiv πn πn1) :
    shannonEntropy (codingMeasure p πn1) - shannonEntropy (codingMeasure p πn) =
      shannonEntropy p - condHeadEntropy p πn1 := by
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => le_of_lt (hp_pos i)
  have hpoint : ∀ u : Fin (n + 1) → Fin k,
      wordProb p u * (-Real.log (codingMeasure p πn1 (πn1 u))) -
        wordProb p u * (-Real.log (codingMeasure p πn (πn (Fin.tail u)))) =
      wordProb p u * (-Real.log (p (u 0))) -
        wordProb p u * (-Real.log (condHeadProb p πn1 (u 0) (πn1 u))) := by
    intro u
    have hid := exact_dim_partition_shift_identity hp_pos hshift (u 0) (Fin.tail u)
    rw [Fin.cons_self_tail u] at hid
    linear_combination wordProb p u * hid
  have hsum :
      (∑ u : Fin (n + 1) → Fin k, wordProb p u * (-Real.log (codingMeasure p πn1 (πn1 u)))) -
      (∑ u : Fin (n + 1) → Fin k, wordProb p u * (-Real.log (codingMeasure p πn (πn (Fin.tail u))))) =
      (∑ u : Fin (n + 1) → Fin k, wordProb p u * (-Real.log (p (u 0)))) -
      (∑ u : Fin (n + 1) → Fin k, wordProb p u * (-Real.log (condHeadProb p πn1 (u 0) (πn1 u)))) := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => hpoint u
  have hterm1 : ∑ u : Fin (n + 1) → Fin k, wordProb p u * (-Real.log (codingMeasure p πn1 (πn1 u))) =
      shannonEntropy (codingMeasure p πn1) :=
    sum_wordProb_negLog_codingMeasure p πn1
  have hterm2 : ∑ u : Fin (n + 1) → Fin k,
      wordProb p u * (-Real.log (codingMeasure p πn (πn (Fin.tail u)))) =
      shannonEntropy (codingMeasure p πn) := by
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin k))
      (fun x => wordProb p (Fin.cons x.1 x.2) * (-Real.log (codingMeasure p πn (πn x.2))))
      (fun u => wordProb p u * (-Real.log (codingMeasure p πn (πn (Fin.tail u)))))
      (fun x => by simp [Fin.consEquiv, Fin.tail_cons])]
    rw [Fintype.sum_prod_type]
    simp_rw [wordProb_cons, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
      hp_sum, one_mul]
    exact sum_wordProb_negLog_codingMeasure p πn
  have hterm3 : ∑ u : Fin (n + 1) → Fin k, wordProb p u * (-Real.log (p (u 0))) =
      shannonEntropy p := by
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin k))
      (fun x => wordProb p (Fin.cons x.1 x.2) * (-Real.log (p x.1)))
      (fun u => wordProb p u * (-Real.log (p (u 0))))
      (fun x => by simp [Fin.consEquiv, Fin.cons_zero])]
    rw [Fintype.sum_prod_type]
    simp_rw [wordProb_cons]
    have hrearr : ∀ i : Fin k,
        ∑ w : Fin n → Fin k, p i * wordProb p w * (-Real.log (p i)) =
          Real.negMulLog (p i) * ∑ w : Fin n → Fin k, wordProb p w := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold Real.negMulLog
      ring
    simp_rw [hrearr, sum_wordProb hp_sum n, mul_one]
    rfl
  have hterm4 : ∑ u : Fin (n + 1) → Fin k,
      wordProb p u * (-Real.log (condHeadProb p πn1 (u 0) (πn1 u))) =
      condHeadEntropy p πn1 :=
    sum_wordProb_negLog_condHeadProb hp_nonneg πn1
  rw [hterm1, hterm2, hterm3, hterm4] at hsum
  exact hsum

/-- **Finite-Depth Exact-Dimensionality Expectation Identity**:
`H_1(\mu_n) = n \cdot H_1(p) - \sum_{j = 0}^{n - 1} H(\mathcal{P} \mid \mathcal{B}_{j + 1})`. -/
theorem exact_dim_entropy_identity {k : ℕ} {α : ℕ → Type*}
    [∀ m, Fintype (α m)] [∀ m, DecidableEq (α m)]
    {p : Fin k → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin k, p i = 1)
    (π : ∀ m : ℕ, (Fin m → Fin k) → α m)
    (hshift : ∀ m : ℕ, PartitionShiftEquiv (π m) (π (m + 1))) :
    ∀ n : ℕ,
      shannonEntropy (codingMeasure p (π n)) =
        (n : ℝ) * shannonEntropy p - ∑ j : Fin n, condHeadEntropy p (π (j.val + 1))
  | 0 => by
      have h0 : shannonEntropy (codingMeasure p (π 0)) = 0 := by
        unfold shannonEntropy
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = π 0 Fin.elim0
        · subst hx
          rw [codingMeasure_zero_level, Real.negMulLog_one]
        · have hzero : codingMeasure p (π 0) x = 0 := by
            unfold codingMeasure
            refine Finset.sum_eq_zero fun w hw => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            have hw0 : w = Fin.elim0 := Subsingleton.elim w Fin.elim0
            subst hw0
            exact absurd hw.symm hx
          rw [hzero, Real.negMulLog_zero]
      simp [h0]
  | n + 1 => by
      have hstep := exact_dim_entropy_step hp_pos hp_sum (hshift n)
      have hih := exact_dim_entropy_identity hp_pos hp_sum π hshift n
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      linarith

end CharpEntropyInverse
