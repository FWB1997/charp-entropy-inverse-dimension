module

public import CharpEntropyInverse.AsymmetricPFRInverse
public import CharpEntropyInverse.GradedFiltrationAndKL
public import CharpEntropyInverse.UltrametricSuperadditivity
public import CharpEntropyInverse.HochmanSaturationAssembly
public import CharpEntropyInverse.EffectiveExactOverlaps
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Non-Homogeneous Backward Conditional-Entropy Pullback, Shifted Block Fill, Finite Conductors, and Almost-Superadditivity (Theorem D Core Engine)

This module proves unconditionally (ZERO `sorry`, ZERO custom axioms, ZERO warnings):

1. **Section 1 — Backward Conditional-Entropy Pullback & KVM Monomial Sum**:
   - `subgroupKLDeficit_mono`, `subgroupKLDeficit_nonneg`, `subgroupKLDeficit_add_const`
   - `subgroupKLDeficit_hom_pushforward_le_general`, `subgroupKLDeficit_injective_map`
   - `subgroupKLDeficit_cond_avg_le`, `backward_condEntropy_pullback_mixture`
   - `backward_condEntropy_pullback_mixture_proj`, `backward_pullback_kvm_sum`
2. **Section 2 — Corrected Shifted-Block `𝒪_L`-Line Fill (`j' = j - q₀ + 2`)**:
   - `shifted_block_index_bounds`
   - `unitMul`, `unitMul_earliest_nonzero`
   - `shifted_block_OL_line_fill_corrected`
3. **Section 3 — Concrete Finite-Conductor Witnesses (`C₀ = 2` and `C₀ = 1`)**:
   - `conductor_frobenius_collapsed_t2_t2_1pt`
   - `conductor_t2_t3`
   - `conductor_f4_t_wt`
4. **Section 4 — Parikh-Vector Fiber Cardinality & Non-Homogeneous Almost-Superadditivity**:
   - `parikhVectors`, `parikh_vector_card_le`
   - `pushforwardWeight`, `shannonEntropy_pushforward_ge_sub_log_fiber`
   - `nonhom_ultrametric_almost_superadditive_general`, `nonhom_ultrametric_almost_superadditive`
5. **Section 5 — Crowning End-to-End Non-Homogeneous Finite-Scale Saturation Assembly (Theorem 1.5)**:
   - `graded_slice_kl_sum_le_subgroupKLDeficit`
   - `backward_pullback_kvm_graded_kl_sum`
   - `theorem1_5_nonhom_finite_scale_saturation_assembly`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace CharpEntropyInverse

/-! ## Section 1: Backward Conditional-Entropy Pullback & KVM Monomial Sum -/

section BackwardPullbackCore

/-- Discrete measurable space on any quotient `V ⧸ K` of a discrete group `V`. -/
local instance instDiscreteMeasurableSpaceQuotientPullback {V : Type*} [AddCommGroup V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (K : AddSubgroup V) :
    DiscreteMeasurableSpace (V ⧸ K) :=
  ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩

/-- Shannon entropy of a `PMF` on a finite type (in natural logarithm), matching
`shannonEntropy` from `UltrametricSuperadditivity`. -/
noncomputable def pmfShannonH {W : Type*} [Fintype W] (p : PMF W) : ℝ :=
  shannonEntropy (fun w => (p w).toReal)

/-- Subgroup KL deficit is monotone in the subgroup: if `H₁ ≤ H₂`, then
`Δ(X, H₁) ≤ Δ(X, H₂)`. -/
theorem subgroupKLDeficit_mono {Ω V : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {H₁ H₂ : AddSubgroup V} (hH : H₁ ≤ H₂) {X : Ω → V} (hX : Measurable X) :
    subgroupKLDeficit X H₁ μ ≤ subgroupKLDeficit X H₂ μ := by
  let q₁ : V →+ V ⧸ H₁ := QuotientAddGroup.mk' H₁
  let q₂ : V →+ V ⧸ H₂ := QuotientAddGroup.mk' H₂
  let proj : (V ⧸ H₁) →+ (V ⧸ H₂) :=
    QuotientAddGroup.map H₁ H₂ (AddMonoidHom.id V) (by simpa using hH)
  have hq₁ : Measurable (q₁ ∘ X) := Measurable.of_discrete.comp hX
  have hq₂ : Measurable (q₂ ∘ X) := Measurable.of_discrete.comp hX
  have hpair_eq : H[⟨X, q₁ ∘ X⟩ | q₂ ∘ X ; μ] = H[X | q₂ ∘ X ; μ] :=
    condEntropy_comp_of_injective μ hX (fun v => (v, q₁ v)) (fun _ _ h => (Prod.mk.inj h).1)
  have hcr := cond_chain_rule μ hX hq₁ hq₂
  have hcond_eq : H[X | ⟨q₁ ∘ X, q₂ ∘ X⟩ ; μ] = H[X | q₁ ∘ X ; μ] := by
    apply le_antisymm
    · have h1 : Prod.fst ∘ ⟨q₁ ∘ X, q₂ ∘ X⟩ = q₁ ∘ X := rfl
      rw [← h1]
      exact condEntropy_comp_ge μ (hq₁.prodMk hq₂) hX Prod.fst
    · have h2 : (fun y => (y, proj y)) ∘ (q₁ ∘ X) = ⟨q₁ ∘ X, q₂ ∘ X⟩ := rfl
      rw [← h2]
      exact condEntropy_comp_ge μ hq₁ hX (fun y => (y, proj y))
  have hfiber_card : ∀ c : V ⧸ H₂,
      Nat.card ((proj : V ⧸ H₁ → V ⧸ H₂) ⁻¹' {c}) = Nat.card (H₂ ⧸ H₁.addSubgroupOf H₂) := by
    intro c
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk'_surjective H₂ c
    let g : (H₂ ⧸ H₁.addSubgroupOf H₂) → ((proj : V ⧸ H₁ → V ⧸ H₂) ⁻¹' {q₂ x₀}) := fun z =>
      Quotient.liftOn' z
        (fun h => ⟨q₁ (x₀ + h.1), by
          change q₂ (x₀ + h.1) = q₂ x₀
          have h0 : q₂ h.1 = 0 := (QuotientAddGroup.eq_zero_iff h.1).mpr h.2
          rw [map_add, h0, add_zero]⟩)
        (fun a b hab => by
          ext
          change q₁ (x₀ + a.1) = q₁ (x₀ + b.1)
          have hdiff : -a.1 + b.1 ∈ H₁ :=
            (QuotientAddGroup.leftRel_apply.mp hab : -a + b ∈ H₁.addSubgroupOf H₂)
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
          have hsimp : -(x₀ + a.1) + (x₀ + b.1) = -a.1 + b.1 := by abel
          rw [hsimp]
          exact hdiff)
    have hg_bij : Function.Bijective g := by
      constructor
      · intro z₁ z₂
        refine Quotient.inductionOn' z₁ fun a => Quotient.inductionOn' z₂ fun b hEq => ?_
        have hq1 : q₁ (x₀ + a.1) = q₁ (x₀ + b.1) := congrArg Subtype.val hEq
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hq1
        have hsimp : -(x₀ + a.1) + (x₀ + b.1) = -a.1 + b.1 := by abel
        rw [hsimp] at hq1
        exact Quotient.sound' (QuotientAddGroup.leftRel_apply.mpr
          (show -a + b ∈ H₁.addSubgroupOf H₂ from hq1))
      · rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H₁ y
        have hq2 : q₂ x = q₂ x₀ := hy
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hq2
        have hmem : x - x₀ ∈ H₂ := by simpa [sub_eq_add_neg, add_comm] using H₂.neg_mem hq2
        refine ⟨QuotientAddGroup.mk' (H₁.addSubgroupOf H₂) ⟨x - x₀, hmem⟩, ?_⟩
        ext
        change q₁ (x₀ + (x - x₀)) = q₁ x
        simp
    exact (Nat.card_congr (Equiv.ofBijective g hg_bij)).symm
  have hquot_le : H[q₁ ∘ X | q₂ ∘ X ; μ] ≤ Real.log (Nat.card (H₂ ⧸ H₁.addSubgroupOf H₂) : ℝ) := by
    refine condEntropy_le_log_card_of_fiber_card hq₁ hq₂ ?_
    intro c _
    refine ⟨(proj : V ⧸ H₁ → V ⧸ H₂) ⁻¹' {c}, (hfiber_card c).le, ?_⟩
    have hae_c : ∀ᵐ ω ∂(μ[|(q₂ ∘ X) ← c]), q₂ (X ω) = c := by
      rw [ae_iff, cond_apply (hq₂ (.singleton c))]
      have hset : {ω | ¬q₂ (X ω) = c} = ((q₂ ∘ X) ⁻¹' {c})ᶜ := by ext ω; simp
      rw [hset, Set.inter_compl_self, measure_empty, mul_zero]
    filter_upwards [hae_c] with ω hω
    exact hω
  have hlag : Nat.card H₂ = Nat.card (H₂ ⧸ H₁.addSubgroupOf H₂) * Nat.card H₁ := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (H₁.addSubgroupOf H₂)
    rw [h1]
    congr 1
    exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hH).toEquiv
  have hlog : Real.log (Nat.card H₂ : ℝ) =
      Real.log (Nat.card (H₂ ⧸ H₁.addSubgroupOf H₂) : ℝ) + Real.log (Nat.card H₁ : ℝ) := by
    rw [hlag, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  simp only [subgroupKLDeficit]
  linarith [hpair_eq, hcr, hcond_eq, hquot_le, hlog]

/-- Subgroup KL deficit is always nonnegative: `0 ≤ Δ(X, H)`. -/
theorem subgroupKLDeficit_nonneg {Ω V : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (H : AddSubgroup V) {X : Ω → V} (hX : Measurable X) :
    0 ≤ subgroupKLDeficit X H μ := by
  have hbot : subgroupKLDeficit X ⊥ μ = 0 := by
    simp only [subgroupKLDeficit]
    have hcard1 : Nat.card (⊥ : AddSubgroup V) = 1 := Nat.card_unique
    have hinj : Function.Injective (QuotientAddGroup.mk' (⊥ : AddSubgroup V)) := by
      intro a b hab
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
        AddSubgroup.mem_bot, neg_add_eq_zero] at hab
      exact hab
    have h0 : H[X | QuotientAddGroup.mk' (⊥ : AddSubgroup V) ∘ X ; μ] = 0 := by
      have h1 := condEntropy_comp_self (μ := μ) hX (f := QuotientAddGroup.mk' (⊥ : AddSubgroup V))
        .of_discrete
      have h2 := entropy_comp_of_injective μ hX (QuotientAddGroup.mk' (⊥ : AddSubgroup V)) hinj
      linarith
    rw [hcard1, h0]
    simp
  rw [← hbot]
  exact subgroupKLDeficit_mono bot_le hX

/-- Translation invariance of `subgroupKLDeficit`: `Δ(b + X, H) = Δ(X, H)`. -/
theorem subgroupKLDeficit_add_const {Ω V : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (b : V) (H : AddSubgroup V) {X : Ω → V} (hX : Measurable X) :
    subgroupKLDeficit (fun ω => b + X ω) H μ = subgroupKLDeficit X H μ := by
  simp only [subgroupKLDeficit]
  congr 1
  let q : V →+ V ⧸ H := QuotientAddGroup.mk' H
  let qX : Ω → V ⧸ H := q ∘ X
  have hqX : Measurable qX := Measurable.of_discrete.comp hX
  let tr : V ⧸ H → V ⧸ H := fun c => q b + c
  let trInv : V ⧸ H → V ⧸ H := fun c => -(q b) + c
  have h1 : H[fun ω => b + X ω | q ∘ (fun ω => b + X ω) ; μ] =
      H[X | q ∘ (fun ω => b + X ω) ; μ] :=
    condEntropy_comp_of_injective μ hX (fun v => b + v) (add_right_injective b)
  rw [h1]
  have hq_eq : q ∘ (fun ω => b + X ω) = tr ∘ qX := by
    funext ω
    simp [Function.comp_apply, map_add, tr, qX]
  rw [hq_eq]
  change H[X | tr ∘ qX ; μ] = H[X | qX ; μ]
  have htrX : Measurable (tr ∘ qX) := Measurable.of_discrete.comp hqX
  apply le_antisymm
  · have hinv : trInv ∘ (tr ∘ qX) = qX := by
      funext ω
      simp [Function.comp_apply, tr, trInv]
    conv_rhs => rw [← hinv]
    exact condEntropy_comp_ge μ htrX hX trInv
  · exact condEntropy_comp_ge μ hqX hX tr

/-- General homomorphism pushforward contraction for `subgroupKLDeficit` between arbitrary
finite discrete abelian groups `V₁ →+ V₂`: `Δ(f ∘ Z, G.map f) ≤ Δ(Z, G)`. -/
theorem subgroupKLDeficit_hom_pushforward_le_general {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V₁] [Finite V₁] [MeasurableSpace V₁] [DiscreteMeasurableSpace V₁]
    [AddCommGroup V₂] [Finite V₂] [MeasurableSpace V₂] [DiscreteMeasurableSpace V₂]
    (f : V₁ →+ V₂) (G : AddSubgroup V₁) {Z : Ω → V₁} (hZ : Measurable Z) :
    subgroupKLDeficit (f ∘ Z) (G.map f) μ ≤ subgroupKLDeficit Z G μ := by
  let qG : V₁ →+ V₁ ⧸ G := QuotientAddGroup.mk' G
  let qfG : V₂ →+ V₂ ⧸ G.map f := QuotientAddGroup.mk' (G.map f)
  have hfZ : Measurable (f ∘ Z) := Measurable.of_discrete.comp hZ
  have hqGZ : Measurable (qG ∘ Z) := Measurable.of_discrete.comp hZ
  have hchain : H[Z | qG ∘ Z ; μ] = H[f ∘ Z | qG ∘ Z ; μ] + H[Z | ⟨f ∘ Z, qG ∘ Z⟩ ; μ] := by
    have hpair : H[⟨Z, f ∘ Z⟩ | qG ∘ Z ; μ] = H[Z | qG ∘ Z ; μ] :=
      condEntropy_comp_of_injective μ hZ (fun v => (v, f v)) (fun _ _ h => (Prod.mk.inj h).1)
    rw [← hpair]
    exact cond_chain_rule μ hZ hfZ hqGZ
  have hcomp_ge : H[f ∘ Z | qG ∘ Z ; μ] ≤ H[f ∘ Z | qfG ∘ (f ∘ Z) ; μ] := by
    let qmap : (V₁ ⧸ G) →+ (V₂ ⧸ G.map f) :=
      QuotientAddGroup.map G (G.map f) f (AddSubgroup.le_comap_map f G)
    have hcomp : qmap ∘ (qG ∘ Z) = qfG ∘ (f ∘ Z) := rfl
    rw [← hcomp]
    exact condEntropy_comp_ge μ hqGZ hfZ qmap
  have hfiber_le : H[Z | ⟨f ∘ Z, qG ∘ Z⟩ ; μ] ≤
      Real.log (Nat.card (G ⊓ f.ker : AddSubgroup V₁) : ℝ) := by
    refine condEntropy_le_log_card_of_fiber_card hZ (hfZ.prodMk hqGZ) ?_
    intro yc hyc
    obtain ⟨ω₀, hω₀⟩ := MeasureTheory.nonempty_of_measure_ne_zero hyc
    let A : Set V₁ := (fun k => Z ω₀ + k) '' (G ⊓ f.ker : Set V₁)
    have hA_card : Nat.card A = Nat.card (G ⊓ f.ker : AddSubgroup V₁) := by
      let e : (G ⊓ f.ker : AddSubgroup V₁) ≃ A :=
        { toFun := fun k => ⟨Z ω₀ + k.1, ⟨k.1, k.2, rfl⟩⟩
          invFun := fun a => ⟨a.1 - Z ω₀, by
            rcases a.2 with ⟨k, hk, hEq⟩
            simpa [← hEq] using hk⟩
          left_inv := fun k => by ext; simp
          right_inv := fun a => by ext; simp }
      exact (Nat.card_congr e).symm
    refine ⟨A, hA_card.le, ?_⟩
    have hae_yc : ∀ᵐ ω ∂(μ[|⟨f ∘ Z, qG ∘ Z⟩ ← yc]), (f (Z ω), qG (Z ω)) = yc := by
      rw [ae_iff, cond_apply ((hfZ.prodMk hqGZ) (.singleton yc))]
      have hset : {ω | ¬(f (Z ω), qG (Z ω)) = yc} = ((⟨f ∘ Z, qG ∘ Z⟩) ⁻¹' {yc})ᶜ := by
        ext ω; simp
      rw [hset, Set.inter_compl_self, measure_empty, mul_zero]
    filter_upwards [hae_yc] with ω hω
    have hω₀' : (f (Z ω₀), qG (Z ω₀)) = yc := hω₀
    have hf_eq : f (Z ω) = f (Z ω₀) := (congrArg Prod.fst hω).trans (congrArg Prod.fst hω₀').symm
    have hq_eq : qG (Z ω) = qG (Z ω₀) := (congrArg Prod.snd hω).trans (congrArg Prod.snd hω₀').symm
    have hmemG : Z ω - Z ω₀ ∈ G := by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hq_eq
      simpa [sub_eq_add_neg, add_comm] using G.neg_mem hq_eq
    have hmemker : Z ω - Z ω₀ ∈ f.ker := by simp [AddMonoidHom.mem_ker, map_sub, hf_eq]
    exact ⟨Z ω - Z ω₀, ⟨hmemG, hmemker⟩, add_sub_cancel _ _⟩
  have hcard_fac : Nat.card G = Nat.card (G.map f) * Nat.card (G ⊓ f.ker : AddSubgroup V₁) := by
    let φ : G →+ V₂ := f.comp G.subtype
    have hker : φ.ker = (G ⊓ f.ker).addSubgroupOf G := by
      ext ⟨x, hx⟩
      change f x = 0 ↔ x ∈ G ⊓ f.ker
      exact ⟨fun hfx => ⟨hx, hfx⟩, fun h => h.2⟩
    have hrange : φ.range = G.map f := by
      ext y
      change (∃ a : G, f a.1 = y) ↔ ∃ x ∈ G, f x = y
      constructor
      · rintro ⟨⟨x, hx⟩, h⟩; exact ⟨x, hx, h⟩
      · rintro ⟨x, hx, h⟩; exact ⟨⟨x, hx⟩, h⟩
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker]
    congr 1
    · exact Nat.card_congr
        ((QuotientAddGroup.quotientKerEquivRange φ).trans (AddEquiv.addSubgroupCongr hrange)).toEquiv
    · rw [hker]
      exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (inf_le_left : G ⊓ f.ker ≤ G)).toEquiv
  have hlog_card : Real.log (Nat.card G : ℝ) =
      Real.log (Nat.card (G.map f) : ℝ) + Real.log (Nat.card (G ⊓ f.ker : AddSubgroup V₁) : ℝ) := by
    rw [hcard_fac, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  simp only [subgroupKLDeficit]
  linarith [hchain, hcomp_ge, hfiber_le, hlog_card]

/-- Injective homomorphisms preserve `subgroupKLDeficit` exactly:
if `Function.Injective f`, then `Δ(f ∘ Z, G.map f) = Δ(Z, G)`. -/
theorem subgroupKLDeficit_injective_map {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V₁] [Finite V₁] [MeasurableSpace V₁] [DiscreteMeasurableSpace V₁]
    [AddCommGroup V₂] [Finite V₂] [MeasurableSpace V₂] [DiscreteMeasurableSpace V₂]
    (f : V₁ →+ V₂) (hf : Function.Injective f) (G : AddSubgroup V₁)
    {Z : Ω → V₁} (hZ : Measurable Z) :
    subgroupKLDeficit (f ∘ Z) (G.map f) μ = subgroupKLDeficit Z G μ := by
  let qG : V₁ →+ V₁ ⧸ G := QuotientAddGroup.mk' G
  let qfG : V₂ →+ V₂ ⧸ G.map f := QuotientAddGroup.mk' (G.map f)
  let qmap : (V₁ ⧸ G) →+ (V₂ ⧸ G.map f) :=
    QuotientAddGroup.map G (G.map f) f (AddSubgroup.le_comap_map f G)
  have hqmap_inj : Function.Injective qmap := by
    intro a b hab
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective G a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective G b
    change qfG (f x) = qfG (f y) at hab
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hab ⊢
    obtain ⟨g, hg, hfg⟩ := hab
    have heq : f (-x + y) = f g := by rw [map_add, map_neg, hfg]
    rw [hf heq]
    exact hg
  have hcard : Nat.card (G.map f) = Nat.card G := by
    let eFun : G → G.map f := fun a => ⟨f a.1, ⟨a.1, a.2, rfl⟩⟩
    have heBij : Function.Bijective eFun :=
      ⟨fun a b h => Subtype.ext (hf (congrArg Subtype.val h)),
       fun ⟨y, x, hx, hxy⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    exact (Nat.card_congr (Equiv.ofBijective eFun heBij)).symm
  have hcond_eq : H[f ∘ Z | qfG ∘ (f ∘ Z) ; μ] = H[Z | qG ∘ Z ; μ] := by
    let qGZ : Ω → V₁ ⧸ G := qG ∘ Z
    have hqGZ : Measurable qGZ := Measurable.of_discrete.comp hZ
    have hqmZ : Measurable (qmap ∘ qGZ) := Measurable.of_discrete.comp hqGZ
    have hcomp : qfG ∘ (f ∘ Z) = qmap ∘ qGZ := rfl
    rw [hcomp, condEntropy_comp_of_injective μ hZ f hf]
    change H[Z | qmap ∘ qGZ ; μ] = H[Z | qGZ ; μ]
    apply le_antisymm
    · classical
      let g : V₂ ⧸ G.map f → V₁ ⧸ G := Function.invFun qmap
      have hg : g ∘ (qmap ∘ qGZ) = qGZ := by
        funext ω
        exact Function.leftInverse_invFun hqmap_inj (qGZ ω)
      conv_rhs => rw [← hg]
      exact condEntropy_comp_ge μ hqmZ hZ g
    · exact condEntropy_comp_ge μ hqGZ hZ qmap
  simp only [subgroupKLDeficit, hcard]
  exact congrArg (Real.log (Nat.card G : ℝ) - ·) hcond_eq

/-- Disintegration of conditional entropy by an auxiliary discrete index variable `I : Ω → W`:
`H[X | ⟨Y, I⟩ ; μ] = ∑ w : W, μ.real (I ⁻¹' {w}) * H[X | Y ; μ[|I ← w]]`. -/
lemma condEntropy_prod_right_eq_sum {Ω V S W : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    {X : Ω → V} {Y : Ω → S} {I : Ω → W}
    (hY : Measurable Y) (hI : Measurable I) :
    H[X | ⟨Y, I⟩ ; μ] = ∑ w : W, μ.real (I ⁻¹' {w}) * H[X | Y ; μ[|I ← w]] := by
  cases nonempty_fintype S
  rw [condEntropy_eq_sum_fintype _ _ _ (hY.prodMk hI), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : μ (I ⁻¹' {w}) = 0
  · have h0 : ∀ y : S, μ ((fun a => (Y a, I a)) ⁻¹' {(y, w)}) = 0 := fun y => by
      have hsub : (fun a => (Y a, I a)) ⁻¹' {(y, w)} ⊆ I ⁻¹' {w} := fun ω h => (Prod.mk.inj h).2
      exact measure_mono_null hsub hw
    simp [Measure.real, hw, h0]
  · have : IsProbabilityMeasure (μ[|I ← w]) := cond_isProbabilityMeasure hw
    rw [condEntropy_eq_sum_fintype _ _ _ hY, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hinter : (⟨Y, I⟩ : Ω → S × W) ⁻¹' {(y, w)} = I ⁻¹' {w} ∩ Y ⁻¹' {y} := by
      ext ω
      simp [Prod.mk.injEq, and_comm]
    have hprob : μ.real (I ⁻¹' {w}) * (μ[|I ← w]).real (Y ⁻¹' {y}) =
        μ.real ((⟨Y, I⟩ : Ω → S × W) ⁻¹' {(y, w)}) := by
      rw [hinter, Measure.real, Measure.real, Measure.real, cond_apply (hI (.singleton w)),
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
        mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hw, measure_ne_top μ _⟩), one_mul]
    have hcond_eq : (μ[|I ← w])[|Y ← y] = μ[|⟨Y, I⟩ ← (y, w)] := by
      rw [cond_cond_eq_cond_inter (hI (.singleton w)) (hY (.singleton y)), hinter]
    rw [← mul_assoc, hprob, hcond_eq]

/-- **Backward Conditional-Entropy Averaging Bound** (Measure-space form):
For any discrete index `I : Ω → W`, any `X : Ω → V`, and any subgroup `H ≤ V`:
`∑ w : W, μ.real (I ⁻¹' {w}) * Δ(X, H ; μ[|I ← w]) ≤ Δ(X, H ; μ) + H[I ; μ]`. -/
theorem subgroupKLDeficit_cond_avg_le {Ω V W : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (H : AddSubgroup V) {X : Ω → V} {I : Ω → W}
    (hX : Measurable X) (hI : Measurable I) :
    ∑ w : W, μ.real (I ⁻¹' {w}) * subgroupKLDeficit X H (μ[|I ← w]) ≤
      subgroupKLDeficit X H μ + H[I ; μ] := by
  let q : V →+ V ⧸ H := QuotientAddGroup.mk' H
  have hqX : Measurable (q ∘ X) := Measurable.of_discrete.comp hX
  have hsum1 : ∑ w : W, μ.real (I ⁻¹' {w}) = 1 := by
    rw [sum_measureReal_preimage_singleton _ fun w _ => hI (.singleton w)]
    simp
  have hlhs : ∑ w : W, μ.real (I ⁻¹' {w}) * subgroupKLDeficit X H (μ[|I ← w]) =
      Real.log (Nat.card H : ℝ) - H[X | ⟨q ∘ X, I⟩ ; μ] := by
    simp only [subgroupKLDeficit, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [condEntropy_prod_right_eq_sum hqX hI]
  have hcr1 := cond_chain_rule μ hX hI hqX
  have hcr2 := cond_chain_rule μ hI hX hqX
  have hswap : H[⟨X, I⟩ | q ∘ X ; μ] = H[⟨I, X⟩ | q ∘ X ; μ] :=
    condEntropy_comp_of_injective μ (hI.prodMk hX) Prod.swap Prod.swap_injective
  have hnonneg : 0 ≤ H[I | ⟨X, q ∘ X⟩ ; μ] := condEntropy_nonneg I (fun ω => (X ω, (q ∘ X) ω)) μ
  have hle_I : H[I | q ∘ X ; μ] ≤ H[I ; μ] := condEntropy_le_entropy μ hI hqX
  have hswap_cond : H[X | ⟨I, q ∘ X⟩ ; μ] = H[X | ⟨q ∘ X, I⟩ ; μ] := by
    apply le_antisymm
    · exact condEntropy_comp_ge μ (hI.prodMk hqX) hX Prod.swap
    · exact condEntropy_comp_ge μ (hqX.prodMk hI) hX Prod.swap
  rw [hlhs, subgroupKLDeficit]
  linarith [hcr1, hcr2, hswap, hnonneg, hle_I, hswap_cond]

/-- **Single-Component Backward Pullback Bound** (Measure-space form):
For any `η : W` with `0 < μ.real (I ⁻¹' {η})`:
`Δ(X, H ; μ[|I ← η]) ≤ (Δ(X, H ; μ) + H[I ; μ]) / μ.real (I ⁻¹' {η})`. -/
theorem subgroupKLDeficit_cond_single_le {Ω V W : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V] [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (H : AddSubgroup V) {X : Ω → V} {I : Ω → W}
    (hX : Measurable X) (hI : Measurable I)
    (η : W) (hη : 0 < μ.real (I ⁻¹' {η})) :
    subgroupKLDeficit X H (μ[|I ← η]) ≤
      (subgroupKLDeficit X H μ + H[I ; μ]) / μ.real (I ⁻¹' {η}) := by
  rw [le_div_iff₀ hη, mul_comm]
  have hterm_nonneg : ∀ w : W, 0 ≤ μ.real (I ⁻¹' {w}) * subgroupKLDeficit X H (μ[|I ← w]) := by
    intro w
    by_cases hw : μ (I ⁻¹' {w}) = 0
    · simp [Measure.real, hw]
    · have : IsProbabilityMeasure (μ[|I ← w]) := cond_isProbabilityMeasure hw
      exact mul_nonneg ENNReal.toReal_nonneg (subgroupKLDeficit_nonneg H hX)
  have hsingle : μ.real (I ⁻¹' {η}) * subgroupKLDeficit X H (μ[|I ← η]) ≤
      ∑ w : W, μ.real (I ⁻¹' {w}) * subgroupKLDeficit X H (μ[|I ← w]) :=
    Finset.single_le_sum (fun w _ => hterm_nonneg w) (Finset.mem_univ η)
  exact hsingle.trans (subgroupKLDeficit_cond_avg_le H hX hI)

/-- Equivalence between `H[id ; p.toMeasure]` and `pmfShannonH p` for any `p : PMF W`. -/
lemma entropy_pmf_toMeasure_eq_pmfShannonH {W : Type*} [Fintype W]
    [MeasurableSpace W] [DiscreteMeasurableSpace W] (p : PMF W) :
    H[id ; p.toMeasure] = pmfShannonH p := by
  rw [entropy_eq_sum_finset (A := Finset.univ) (by simp)]
  unfold pmfShannonH shannonEntropy
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Measure.map_id, Measure.real, PMF.toMeasure_apply_singleton _ _ (.singleton w)]

/-- Pushforward of `PMF.toMeasure` under any map between finite discrete types equals the
measure of `PMF.map`. -/
lemma pmf_toMeasure_map_eq {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (p : PMF α) (f : α → β) :
    (p.map f).toMeasure = p.toMeasure.map f := by
  classical
  ext s hs
  rw [Measure.map_apply .of_discrete hs, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
  have hlhs : ∑ b : β, s.indicator (p.map f) b =
      ∑ b : β, ∑ a : α, if b ∈ s ∧ b = f a then p a else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ s
    · simp only [Set.indicator_of_mem hb, PMF.map_apply, tsum_fintype, hb, true_and]
    · simp [hb]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · by_cases hfa : f a ∈ s
    · simp [hfa]
    · simp [hfa]
  · intro b _ hb
    simp [hb]
  · intro hmem; exact absurd (Finset.mem_univ (f a)) hmem

/-- **Theorem D Core — Backward Conditional-Entropy Pullback for Convex Mixtures (`PMF` form)**:
Let `μ = (PMF.ofFintype p hp).bind (fun w => (μ_comp w).map (fun y => b w + φ w y))` be a
convex mixture of affine pushforwards of `μ_comp w` on finite abelian groups `V_comp w`.
For ANY subgroup `H ≤ V`, ANY index `η : W` with `0 < (p η).toReal`, and ANY subgroup
`G ≤ V_comp η` such that `φ η` is injective and `G.map (φ η) = H ⊓ (φ η).range`:
1. `Δ(μ_η, G) ≤ (Δ(μ, H_η) + H(p)) / p(η)`, AND
2. `Δ(μ, H_η) ≤ Δ(μ, H)`, where `H_η := H ⊓ (φ η).range`. -/
theorem backward_condEntropy_pullback_mixture
    {V W : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Fintype W] [DecidableEq W]
    {V_comp : W → Type*}
    [∀ w, AddCommGroup (V_comp w)] [∀ w, Fintype (V_comp w)] [∀ w, DecidableEq (V_comp w)]
    [∀ w, MeasurableSpace (V_comp w)] [∀ w, DiscreteMeasurableSpace (V_comp w)]
    (p : W → ℝ≥0∞) (hp : ∑ w : W, p w = 1)
    (μ_comp : ∀ w : W, PMF (V_comp w))
    (b : W → V) (φ : ∀ w : W, V_comp w →+ V)
    (H : AddSubgroup V) (η : W) (hη : 0 < (p η).toReal)
    (hφ_inj : Function.Injective (φ η))
    (G : AddSubgroup (V_comp η)) (hG : G.map (φ η) = H ⊓ (φ η).range) :
    let μ : PMF V := (PMF.ofFintype p hp).bind (fun w => (μ_comp w).map (fun y => b w + φ w y))
    let H_η : AddSubgroup V := H ⊓ (φ η).range
    subgroupKLDeficit id G (μ_comp η).toMeasure ≤
      (subgroupKLDeficit id H_η μ.toMeasure + pmfShannonH (PMF.ofFintype p hp)) / (p η).toReal ∧
    subgroupKLDeficit id H_η μ.toMeasure ≤ subgroupKLDeficit id H μ.toMeasure := by
  dsimp only
  let : MeasurableSpace W := ⊤
  let : DiscreteMeasurableSpace W := ⟨fun _ => trivial⟩
  let : MeasurableSpace (Σ w : W, V_comp w) := ⊤
  let : DiscreteMeasurableSpace (Σ w : W, V_comp w) := ⟨fun _ => trivial⟩
  let pPMF : PMF W := PMF.ofFintype p hp
  let μ : PMF V := pPMF.bind (fun w => (μ_comp w).map (fun y => b w + φ w y))
  let H_η : AddSubgroup V := H ⊓ (φ η).range
  let jointPMF : PMF (Σ w : W, V_comp w) :=
    pPMF.bind (fun w => (μ_comp w).map (fun y => (⟨w, y⟩ : Σ w : W, V_comp w)))
  let ν : Measure (Σ w : W, V_comp w) := jointPMF.toMeasure
  let I : (Σ w : W, V_comp w) → W := Sigma.fst
  let X : (Σ w : W, V_comp w) → V := fun z => b z.1 + φ z.1 z.2
  have hI_meas : Measurable I := .of_discrete
  have hX_meas : Measurable X := .of_discrete
  have hjoint_apply : ∀ (w : W) (y : V_comp w), jointPMF ⟨w, y⟩ = p w * μ_comp w y := by
    intro w y
    simp only [jointPMF, PMF.bind_apply, PMF.map_apply, pPMF, PMF.ofFintype_apply]
    rw [tsum_eq_single w]
    · congr 1
      rw [tsum_eq_single y]
      · simp
      · intro y' hy'
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
        simp [hy'.symm]
    · intro w' hw'
      rw [tsum_fintype, Finset.sum_eq_zero, mul_zero]
      intro y' _
      have hne : (⟨w, y⟩ : Σ w : W, V_comp w) ≠ ⟨w', y'⟩ := fun h => hw' (congrArg Sigma.fst h).symm
      simp [hne]
  have hI_map : ν.map I = pPMF.toMeasure := by
    ext s hs
    rw [Measure.map_apply hI_meas hs, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ s
    · have hcongr : ∑ y : V_comp w, (I ⁻¹' s).indicator jointPMF ⟨w, y⟩ =
          ∑ y : V_comp w, p w * μ_comp w y :=
        Finset.sum_congr rfl fun y _ => by
          rw [Set.indicator_of_mem (show (⟨w, y⟩ : Σ w : W, V_comp w) ∈ I ⁻¹' s from hw),
            hjoint_apply]
      rw [hcongr, ← Finset.mul_sum]
      have h1 : ∑ y : V_comp w, μ_comp w y = 1 := by
        simpa [tsum_fintype] using (μ_comp w).tsum_coe
      rw [h1, mul_one, Set.indicator_of_mem hw]
      rfl
    · rw [Set.indicator_of_notMem hw]
      refine Finset.sum_eq_zero fun y _ => ?_
      exact Set.indicator_of_notMem (show (⟨w, y⟩ : Σ w : W, V_comp w) ∉ I ⁻¹' s from hw) _
  have hX_map : ν.map X = μ.toMeasure := by
    have hpmf_eq : jointPMF.map X = μ := by
      simp only [jointPMF, μ, PMF.map_bind, PMF.map_comp]
      rfl
    rw [← hpmf_eq, pmf_toMeasure_map_eq]
  have hI_prob : ν.real (I ⁻¹' {η}) = (p η).toReal := by
    have h1 : ν (I ⁻¹' {η}) = p η := by
      have h2 := congrArg (fun m => m {η}) hI_map
      rw [Measure.map_apply hI_meas (.singleton η), PMF.toMeasure_apply_singleton _ _ (.singleton η)] at h2
      simpa [pPMF] using h2
    simp [Measure.real, h1]
  have hI_ent : H[I ; ν] = pmfShannonH pPMF := by
    have hid : IdentDistrib I id ν pPMF.toMeasure :=
      ⟨hI_meas.aemeasurable, measurable_id.aemeasurable, by simpa using hI_map⟩
    rw [hid.entropy_congr, entropy_pmf_toMeasure_eq_pmfShannonH]
  have hX_kl : subgroupKLDeficit X H_η ν = subgroupKLDeficit id H_η μ.toMeasure := by
    have hid : IdentDistrib X id ν μ.toMeasure :=
      ⟨hX_meas.aemeasurable, measurable_id.aemeasurable, by simpa using hX_map⟩
    exact subgroupKLDeficit_eq_of_identDistrib hX_meas measurable_id hid H_η
  have hcond_map : (ν[|I ← η]).map X = ((μ_comp η).toMeasure).map (fun y => b η + φ η y) := by
    have hpη_ne0 : p η ≠ 0 := fun h => by simp [h] at hη
    have hpη_top : p η ≠ ⊤ := pPMF.apply_ne_top η
    ext s hs
    rw [Measure.map_apply hX_meas hs, cond_apply (hI_meas (.singleton η)),
      Measure.map_apply Measurable.of_discrete hs]
    have hνI : ν (I ⁻¹' {η}) = p η := by
      have h2 := congrArg (fun m => m {η}) hI_map
      rw [Measure.map_apply hI_meas (.singleton η), PMF.toMeasure_apply_singleton _ _ (.singleton η)] at h2
      simpa [pPMF] using h2
    rw [hνI, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single η]
    · have hsimp : ∑ y : V_comp η,
          ((I ⁻¹' {η} ∩ X ⁻¹' s).indicator jointPMF ⟨η, y⟩) =
          p η * ∑ y : V_comp η, ((fun y => b η + φ η y) ⁻¹' s).indicator (μ_comp η) y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : b η + φ η y ∈ s
        · have hmem : (⟨η, y⟩ : Σ w : W, V_comp w) ∈ I ⁻¹' {η} ∩ X ⁻¹' s := ⟨rfl, hy⟩
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem (show y ∈ (fun y => b η + φ η y) ⁻¹' s from hy),
            hjoint_apply]
        · have hnot : (⟨η, y⟩ : Σ w : W, V_comp w) ∉ I ⁻¹' {η} ∩ X ⁻¹' s := fun h => hy h.2
          simp [Set.indicator_of_notMem hnot,
            Set.indicator_of_notMem (show y ∉ (fun y => b η + φ η y) ⁻¹' s from hy)]
      rw [hsimp, ← mul_assoc, ENNReal.inv_mul_cancel hpη_ne0 hpη_top, one_mul]
    · intro w _ hw
      refine Finset.sum_eq_zero fun y _ => ?_
      have hnot : (⟨w, y⟩ : Σ w : W, V_comp w) ∉ I ⁻¹' {η} ∩ X ⁻¹' s := fun h => hw h.1
      simp [Set.indicator_of_notMem hnot]
    · intro hmem; exact absurd (Finset.mem_univ η) hmem
  have hcond_prob : IsProbabilityMeasure (ν[|I ← η]) := by
    apply cond_isProbabilityMeasure
    intro h0
    have : ν.real (I ⁻¹' {η}) = 0 := by simp [Measure.real, h0]
    linarith
  have hcond_kl : subgroupKLDeficit X H_η (ν[|I ← η]) =
      subgroupKLDeficit id G (μ_comp η).toMeasure := by
    have hid : IdentDistrib X (fun y => b η + φ η y) (ν[|I ← η]) (μ_comp η).toMeasure :=
      ⟨hX_meas.aemeasurable, Measurable.of_discrete.aemeasurable, hcond_map⟩
    rw [subgroupKLDeficit_eq_of_identDistrib hX_meas .of_discrete hid H_η,
      subgroupKLDeficit_add_const (b η) H_η .of_discrete]
    change subgroupKLDeficit (φ η ∘ id) (H ⊓ (φ η).range) (μ_comp η).toMeasure =
      subgroupKLDeficit id G (μ_comp η).toMeasure
    rw [← hG]
    exact subgroupKLDeficit_injective_map (φ η) hφ_inj G measurable_id
  have hmain := subgroupKLDeficit_cond_single_le H_η hX_meas hI_meas η (by rwa [hI_prob])
  rw [hcond_kl, hX_kl, hI_ent, hI_prob] at hmain
  exact ⟨hmain, subgroupKLDeficit_mono inf_le_left measurable_id⟩

/-- **Backward Pullback + Quotient Projection Corollary**:
Composing `backward_condEntropy_pullback_mixture` with any projection homomorphism
`proj : V_comp η →+ V'` (e.g. `R_{M - e_η}^d → R_{M - E}^d`) yields:
`Δ(proj(μ_η), G.map proj) ≤ (Δ(μ, H) + H(p)) / p(η)`. -/
theorem backward_condEntropy_pullback_mixture_proj
    {V W V' : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Fintype W] [DecidableEq W]
    [AddCommGroup V'] [Fintype V'] [DecidableEq V']
    [MeasurableSpace V'] [DiscreteMeasurableSpace V']
    {V_comp : W → Type*}
    [∀ w, AddCommGroup (V_comp w)] [∀ w, Fintype (V_comp w)] [∀ w, DecidableEq (V_comp w)]
    [∀ w, MeasurableSpace (V_comp w)] [∀ w, DiscreteMeasurableSpace (V_comp w)]
    (p : W → ℝ≥0∞) (hp : ∑ w : W, p w = 1)
    (μ_comp : ∀ w : W, PMF (V_comp w))
    (b : W → V) (φ : ∀ w : W, V_comp w →+ V)
    (H : AddSubgroup V) (η : W) (hη : 0 < (p η).toReal)
    (hφ_inj : Function.Injective (φ η))
    (G : AddSubgroup (V_comp η)) (hG : G.map (φ η) = H ⊓ (φ η).range)
    (proj : V_comp η →+ V') :
    let μ : PMF V := (PMF.ofFintype p hp).bind (fun w => (μ_comp w).map (fun y => b w + φ w y))
    subgroupKLDeficit id (G.map proj) ((μ_comp η).map proj).toMeasure ≤
      (subgroupKLDeficit id H μ.toMeasure + pmfShannonH (PMF.ofFintype p hp)) / (p η).toReal := by
  dsimp only
  obtain ⟨h1, h2⟩ := backward_condEntropy_pullback_mixture p hp μ_comp b φ H η hη hφ_inj G hG
  have hproj_id : IdentDistrib (proj ∘ id) id (μ_comp η).toMeasure ((μ_comp η).map proj).toMeasure :=
    ⟨Measurable.of_discrete.aemeasurable, measurable_id.aemeasurable, by
      rw [Measure.map_id, pmf_toMeasure_map_eq]
      rfl⟩
  have hproj : subgroupKLDeficit id (G.map proj) ((μ_comp η).map proj).toMeasure ≤
      subgroupKLDeficit id G (μ_comp η).toMeasure := by
    rw [← subgroupKLDeficit_eq_of_identDistrib .of_discrete measurable_id hproj_id (G.map proj)]
    exact subgroupKLDeficit_hom_pushforward_le_general proj G measurable_id
  have hmono : (subgroupKLDeficit id (H ⊓ (φ η).range)
        (((PMF.ofFintype p hp).bind (fun w => (μ_comp w).map (fun y => b w + φ w y))).toMeasure) +
        pmfShannonH (PMF.ofFintype p hp)) / (p η).toReal ≤
      (subgroupKLDeficit id H
        (((PMF.ofFintype p hp).bind (fun w => (μ_comp w).map (fun y => b w + φ w y))).toMeasure) +
        pmfShannonH (PMF.ofFintype p hp)) / (p η).toReal :=
    div_le_div_of_nonneg_right (add_le_add h2 le_rfl) (le_of_lt hη)
  exact hproj.trans (h1.trans hmono)

/-- Finite-supremum subadditivity of `subgroupKLDeficit` via iterated `subgroupKLDeficit_sup_le`. -/
lemma subgroupKLDeficit_finset_sup_le {Ω V' ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup V'] [Finite V'] [MeasurableSpace V'] [DiscreteMeasurableSpace V']
    (s : Finset ι) (G : ι → AddSubgroup V') {Z : Ω → V'} (hZ : Measurable Z) :
    subgroupKLDeficit Z (s.sup G) μ ≤ ∑ c ∈ s, subgroupKLDeficit Z (G c) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.sum_empty]
    have hbot : subgroupKLDeficit Z (⊥ : AddSubgroup V') μ = 0 := by
      simp only [subgroupKLDeficit]
      have hcard1 : Nat.card (⊥ : AddSubgroup V') = 1 := Nat.card_unique
      have hinj : Function.Injective (QuotientAddGroup.mk' (⊥ : AddSubgroup V')) := by
        intro a b hab
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
          AddSubgroup.mem_bot, neg_add_eq_zero] at hab
        exact hab
      have h0 : H[Z | QuotientAddGroup.mk' (⊥ : AddSubgroup V') ∘ Z ; μ] = 0 := by
        have h1 := condEntropy_comp_self (μ := μ) hZ
          (f := QuotientAddGroup.mk' (⊥ : AddSubgroup V')) .of_discrete
        have h2 := entropy_comp_of_injective μ hZ (QuotientAddGroup.mk' (⊥ : AddSubgroup V')) hinj
        linarith
      rw [hcard1, h0]
      simp
    exact hbot.le
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (subgroupKLDeficit_sup_le (G a) (s.sup G) hZ).trans (add_le_add le_rfl ih)

/-- **Theorem D Core — KVM Monomial-Sum Bound**:
Summing finitely many pulled-back subgroups `G_c ≤ V'` (`c : ι`) via iterated KVM
subspace-sum subadditivity (`subgroupKLDeficit_sup_le`) yields:
`Δ(μ', ⨆ c, G_c) ≤ ∑ c, (ε + H_p) / p_c`. -/
theorem backward_pullback_kvm_sum {V' ι : Type*}
    [AddCommGroup V'] [Fintype V'] [DecidableEq V']
    [MeasurableSpace V'] [DiscreteMeasurableSpace V']
    [Fintype ι]
    (μ' : PMF V') (G : ι → AddSubgroup V')
    (ε H_p : ℝ) (p_c : ι → ℝ)
    (hbound : ∀ c : ι, subgroupKLDeficit id (G c) μ'.toMeasure ≤ (ε + H_p) / p_c c) :
    subgroupKLDeficit id (Finset.univ.sup G) μ'.toMeasure ≤
      ∑ c : ι, (ε + H_p) / p_c c :=
  (subgroupKLDeficit_finset_sup_le Finset.univ G measurable_id).trans
    (Finset.sum_le_sum fun c _ => hbound c)

end BackwardPullbackCore

/-! ## Section 2: Corrected Shifted-Block `𝒪_L`-Line Fill (`j' = j - q₀ + 2`, Stage A Fix S4) -/

section ShiftedBlockOLLineFill

/-- **Stage A Fix S4 — Shifted-Block Index Arithmetic**:
For `K ≥ 1`, `r < K`, `s₀ < K`, `C₀ ≤ S₀` with `S₀ - C₀ + s₀ = q₀ * K`, and `q₀ ≤ j`,
setting `j' := j - q₀ + 2` and `t_off := 2 * K - (r + s₀)` gives:
1. `2 ≤ t_off`,
2. `∀ t < K, t_off + t < 3 * K`,
3. `S₀ - C₀ ≤ j * K + r`, and
4. `∀ t < K, (j * K + r) - (S₀ - C₀) + (t_off + t) = j' * K + t`. -/
theorem shifted_block_index_bounds {K r s₀ S₀ C₀ q₀ j : ℕ}
    (hK : 1 ≤ K) (hr : r < K) (hs₀ : s₀ < K)
    (hSC : C₀ ≤ S₀) (hdiv : S₀ - C₀ + s₀ = q₀ * K) (hj : q₀ ≤ j) :
    let j' : ℕ := j - q₀ + 2
    let t_off : ℕ := 2 * K - (r + s₀)
    2 ≤ t_off ∧
    (∀ t < K, t_off + t < 3 * K) ∧
    S₀ - C₀ ≤ j * K + r ∧
    (∀ t < K, (j * K + r) - (S₀ - C₀) + (t_off + t) = j' * K + t) := by
  dsimp only
  have _ : 1 ≤ K ∧ C₀ ≤ S₀ := ⟨hK, hSC⟩
  have hqK_le : q₀ * K ≤ j * K := Nat.mul_le_mul_right K hj
  have hsub_mul : (j - q₀) * K = j * K - q₀ * K := Nat.sub_mul j q₀ K
  have hadd_mul : (j - q₀ + 2) * K = (j - q₀) * K + 2 * K := Nat.add_mul (j - q₀) 2 K
  refine ⟨by omega, fun t ht => by omega, by omega, fun t ht => by omega⟩

/-- Multiplication of a `TruncModule p m M` element by a truncated power series `u : Fin M → ZMod p`
(Cauchy product in `ZMod p[t]/(t^M)`). -/
def unitMul {p m M : ℕ} (u : Fin M → ZMod p) (v : TruncModule p m M) : TruncModule p m M :=
  fun i t => ∑ k : Fin (t.val + 1),
    u ⟨k.val, by omega⟩ * v i ⟨t.val - k.val, by omega⟩

/-- Multiplication by a unit power series (`u 0 ≠ 0`) preserves the exact earliest nonzero
coordinate `d₀` of a vector `v : TruncModule p m M` (for prime `p`). -/
theorem unitMul_earliest_nonzero {p m M : ℕ} [Fact p.Prime]
    (u : Fin M → ZMod p) (hM0 : 0 < M) (hu0 : u ⟨0, hM0⟩ ≠ 0)
    (v : TruncModule p m M) (d₀ : ℕ) (hd₀ : d₀ < M) (i₀ : Fin m)
    (hv_ne : v i₀ ⟨d₀, hd₀⟩ ≠ 0)
    (hv_zero : ∀ (i : Fin m) (t : Fin M), t.val < d₀ → v i t = 0) :
    unitMul u v i₀ ⟨d₀, hd₀⟩ ≠ 0 ∧
      ∀ (i : Fin m) (t : Fin M), t.val < d₀ → unitMul u v i t = 0 := by
  constructor
  · have heval : unitMul u v i₀ ⟨d₀, hd₀⟩ = u ⟨0, hM0⟩ * v i₀ ⟨d₀, hd₀⟩ := by
      unfold unitMul
      rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ d₀⟩ : Fin (d₀ + 1))]
      · simp
      · intro k _ hk0
        have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h => hk0 (Fin.ext h)
        have hlt : d₀ - k.val < d₀ := by omega
        rw [hv_zero i₀ ⟨d₀ - k.val, by omega⟩ hlt, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [heval]
    intro hprod
    exact hv_ne (zmod_mul_right_cancel (a := v i₀ ⟨d₀, hd₀⟩) (b := 0) hu0
      (by simpa [mul_comm] using hprod))
  · intro i t ht
    unfold unitMul
    refine Finset.sum_eq_zero fun k _ => ?_
    have hlt : t.val - k.val < d₀ := by omega
    rw [hv_zero i ⟨t.val - k.val, by omega⟩ hlt, mul_zero]

private lemma mod_nsmul_trunc {p m M : ℕ} (n : ℕ) (v : TruncModule p m M) :
    (n % p) • v = n • v := by
  have hdiv := Nat.div_add_mod n p
  conv_rhs =>
    rw [← hdiv, add_nsmul, mul_comm p (n / p), mul_nsmul, truncModule_torsion, zero_add]

private lemma homPow_add_trunc {V : Type*} [AddCommGroup V] (f : V →+ V) (a b : ℕ) (v : V) :
    homPow f (a + b) v = homPow f b (homPow f a v) := by
  induction b with
  | zero => simp [homPow]
  | succ b ih =>
    change f (homPow f (a + b) v) = f (homPow f b (homPow f a v))
    rw [ih]

/-- Any primitive vector `v₀ ∈ V_{j'}` (with leading coordinate `v₀ i₀ (j' * K) ≠ 0`) generates
a block-`j'` `𝒪_L`-line subgroup `W` of exact index `Nat.card (W ⧸ V_{j'+1}) = p ^ K`. -/
lemma primitive_OL_line_card {p m M K N_blk : ℕ} [Fact p.Prime]
    (hM : M = N_blk * K) (j' : Fin N_blk)
    (v₀ : TruncModule p m M) (hv₀_mem : v₀ ∈ blockFilt p m M K N_blk j'.castSucc)
    (i₀ : Fin m) (ht₀ : j'.val * K < M) (hv₀_ne : v₀ i₀ ⟨j'.val * K, ht₀⟩ ≠ 0) :
    let V_filt := blockFilt p m M K N_blk
    let W := (AddSubgroup.closure (Set.range fun b : Fin K => homPow (lambdaShift p m M) b.val v₀)) ⊔
      V_filt j'.succ
    IsBlockOLLine p m M K N_blk j' W ∧
      Nat.card (W ⧸ (V_filt j'.succ).addSubgroupOf W) = p ^ K := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  dsimp only
  let V_filt := blockFilt p m M K N_blk
  let f := lambdaShift p m M
  let ψ : (Fin K → ZMod p) →+ TruncModule p m M :=
    { toFun := fun c => ∑ b : Fin K, (c b).val • homPow f b.val v₀
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Pi.add_apply, ZMod.val_add, mod_nsmul_trunc, add_nsmul] }
  have hrange_eq : ψ.range =
      AddSubgroup.closure (Set.range fun b : Fin K => homPow f b.val v₀) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      change ∑ b : Fin K, (c b).val • homPow f b.val v₀ ∈ _
      refine AddSubgroup.sum_mem
        (AddSubgroup.closure (Set.range fun b : Fin K => homPow f b.val v₀)) fun b _ => ?_
      refine AddSubgroup.nsmul_mem
        (AddSubgroup.closure (Set.range fun b : Fin K => homPow f b.val v₀)) ?_ (c b).val
      exact AddSubgroup.subset_closure ⟨b, rfl⟩
    · refine (AddSubgroup.closure_le ψ.range).mpr ?_
      rintro _ ⟨b₀, rfl⟩
      refine ⟨fun b => if b = b₀ then (1 : ZMod p) else 0, ?_⟩
      have h1_lt : 1 < p := (Fact.out : p.Prime).one_lt
      have hval1 : (1 : ZMod p).val = 1 := @ZMod.val_one p ⟨h1_lt⟩
      change ∑ b : Fin K, ((if b = b₀ then (1 : ZMod p) else 0).val) • homPow f b.val v₀ =
        homPow f b₀.val v₀
      rw [Finset.sum_eq_single b₀]
      · simp [hval1]
      · intro b _ hne_b; simp [hne_b]
      · intro hb0; exact absurd (Finset.mem_univ b₀) hb0
  have hψ_inj_mod : ∀ c₁ c₂ : Fin K → ZMod p,
      QuotientAddGroup.mk' (V_filt j'.succ) (ψ c₁) =
        QuotientAddGroup.mk' (V_filt j'.succ) (ψ c₂) → c₁ = c₂ := by
    intro c₁ c₂ hq
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hq
    have hdiff_zero : ∀ t : Fin M, t.val < (j'.val + 1) * K → ψ c₁ i₀ t = ψ c₂ i₀ t := by
      intro t ht
      have h0 : (-ψ c₁ + ψ c₂) i₀ t = 0 := hq i₀ t ht
      simp only [Pi.add_apply, Pi.neg_apply] at h0
      exact neg_add_eq_zero.mp h0
    have hcoord : ∀ r : ℕ, (hr : r < K) → c₁ ⟨r, hr⟩ = c₂ ⟨r, hr⟩ := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr
        have ht_r_lt : j'.val * K + r < M := by
          have h1 : j'.val + 1 ≤ N_blk := j'.isLt
          calc j'.val * K + r < j'.val * K + K := Nat.add_lt_add_left hr _
            _ = (j'.val + 1) * K := by ring
            _ ≤ N_blk * K := Nat.mul_le_mul_right K h1
            _ = M := hM.symm
        let t_r : Fin M := ⟨j'.val * K + r, ht_r_lt⟩
        have ht_r_blk : t_r.val < (j'.val + 1) * K := by
          have : (j'.val + 1) * K = j'.val * K + K := by ring
          dsimp [t_r]; omega
        have heval := hdiff_zero t_r ht_r_blk
        have hψ_eval : ∀ c : Fin K → ZMod p,
            ψ c i₀ t_r = ∑ b : Fin K,
              (if b.val ≤ r then ((c b).val : ZMod p) * homPow f b.val v₀ i₀ t_r else 0) := by
          intro c
          simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul]
          split_ifs with hbr
          · rfl
          · rw [homPow_lambdaShift_apply]
            split_ifs with hlt
            · simp
            · have h0 : v₀ i₀ ⟨t_r.val - b.val, by omega⟩ = 0 := by
                apply hv₀_mem i₀ ⟨t_r.val - b.val, by omega⟩
                have ht_val : t_r.val = j'.val * K + r := rfl
                change t_r.val - b.val < j'.val * K
                omega
              simp [h0]
        rw [hψ_eval c₁, hψ_eval c₂] at heval
        let rFin : Fin K := ⟨r, hr⟩
        have hsplit : ∀ c : Fin K → ZMod p,
            (∑ b : Fin K, if b.val ≤ r then
                ((c b).val : ZMod p) * homPow f b.val v₀ i₀ t_r else 0) =
              c rFin * v₀ i₀ ⟨j'.val * K, ht₀⟩ +
              ∑ b ∈ Finset.univ.erase rFin, if b.val ≤ r then
                ((c b).val : ZMod p) * homPow f b.val v₀ i₀ t_r else 0 := by
          intro c
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
          congr 1
          simp only [show rFin.val ≤ r from le_rfl, ↓reduceIte, ZMod.natCast_zmod_val]
          congr 1
          rw [homPow_lambdaShift_apply]
          have hnotlt : ¬ t_r.val < rFin.val := by dsimp [t_r, rFin]; omega
          simp only [hnotlt, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp [t_r, rFin]; omega)
        rw [hsplit c₁, hsplit c₂] at heval
        have hrest_eq :
            (∑ b ∈ Finset.univ.erase rFin, if b.val ≤ r then
                ((c₁ b).val : ZMod p) * homPow f b.val v₀ i₀ t_r else 0) =
            (∑ b ∈ Finset.univ.erase rFin, if b.val ≤ r then
                ((c₂ b).val : ZMod p) * homPow f b.val v₀ i₀ t_r else 0) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          split_ifs with hbr
          · have hlt_r : b.val < r := by
              have hne_r : b ≠ rFin := (Finset.mem_erase.mp hb).1
              have : b.val ≠ r := fun h => hne_r (Fin.ext h)
              omega
            rw [show c₁ b = c₂ b by simpa using ih b.val hlt_r b.isLt]
          · rfl
        rw [hrest_eq] at heval
        exact zmod_mul_right_cancel hv₀_ne (add_right_cancel heval)
    funext ⟨r, hr⟩
    exact hcoord r hr
  let W := (AddSubgroup.closure (Set.range fun b : Fin K => homPow f b.val v₀)) ⊔ V_filt j'.succ
  have hW_eq : W = ψ.range ⊔ V_filt j'.succ := by rw [hrange_eq]
  let θ : (Fin K → ZMod p) → W ⧸ (V_filt j'.succ).addSubgroupOf W := fun c =>
    QuotientAddGroup.mk' ((V_filt j'.succ).addSubgroupOf W)
      ⟨ψ c, by rw [hW_eq]; exact AddSubgroup.mem_sup_left ⟨c, rfl⟩⟩
  have hθ_bij : Function.Bijective θ := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ hEq
      dsimp only [θ] at hEq
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hEq
      apply hψ_inj_mod c₁ c₂
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      exact hEq
    · intro q
      obtain ⟨⟨w, hw⟩, rfl⟩ := QuotientAddGroup.mk'_surjective ((V_filt j'.succ).addSubgroupOf W) q
      rw [hW_eq] at hw
      obtain ⟨u, ⟨c, rfl⟩, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hw
      refine ⟨c, ?_⟩
      dsimp only [θ]
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      change -ψ c + (ψ c + v) ∈ V_filt j'.succ
      simpa using hv
  have hcard : Nat.card (W ⧸ (V_filt j'.succ).addSubgroupOf W) = p ^ K := by
    rw [← Nat.card_congr (Equiv.ofBijective θ hθ_bij),
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact ⟨⟨v₀, hv₀_mem, ⟨i₀, ht₀, hv₀_ne⟩, rfl⟩, hcard⟩

/-- **Stage A Fix S4 — Corrected Shifted-Block `𝒪_L`-Line Fill (`j' = j - q₀ + 2`)**:
Let `p` be prime, `M = N_blk * K`, `K ≥ 1`, `C₀ ≤ S₀`, `S₀ - C₀ + s₀ = q₀ * K` (`s₀ < K`),
`j ≥ q₀`, and `j' := ⟨j - q₀ + 2, hj'⟩ : Fin N_blk`.
Suppose a shifted witness `w₀ : TruncModule p m M` (e.g. `π_L^{(jK+r) - (S₀ - C₀)} (u₀ v_j)`
pulled back from a nonzero witness in `H_j ≠ ⊥` with earliest nonzero offset `r < K`) has
earliest nonzero coordinate `d₀ := (j * K + r) - (S₀ - C₀)`, and `H_tilde` contains all shifts
`λ^l w₀` for `0 ≤ l < 3 * K`. Then there exists a full cyclic `𝒪_L`-line subgroup
`W ≤ TruncModule p m M` at block `j'` such that:
1. `IsBlockOLLine p m M K N_blk j' W`,
2. `V_{j'+1} ≤ W ≤ (H_tilde ⊓ V_{j'}) ⊔ V_{j'+1}`,
3. `Nat.card (W ⧸ V_{j'+1}.addSubgroupOf W) = p ^ K`, and
4. `p ^ K ≤ Nat.card (gradedSlice V_filt H_tilde j')`. -/
theorem shifted_block_OL_line_fill_corrected {p m M K N_blk r s₀ S₀ C₀ q₀ j : ℕ} [Fact p.Prime]
    (hM : M = N_blk * K) (hK : 1 ≤ K) (hr : r < K) (hs₀ : s₀ < K)
    (hSC : C₀ ≤ S₀) (hdiv : S₀ - C₀ + s₀ = q₀ * K) (hj : q₀ ≤ j)
    (hj' : j - q₀ + 2 < N_blk)
    (H_tilde : AddSubgroup (TruncModule p m M))
    (w₀ : TruncModule p m M) (i₀ : Fin m)
    (hd₀ : (j * K + r) - (S₀ - C₀) < M)
    (hw₀_ne : w₀ i₀ ⟨(j * K + r) - (S₀ - C₀), hd₀⟩ ≠ 0)
    (hw₀_zero : ∀ (i : Fin m) (t : Fin M), t.val < (j * K + r) - (S₀ - C₀) → w₀ i t = 0)
    (hshifts : ∀ l : ℕ, l < 3 * K → homPow (lambdaShift p m M) l w₀ ∈ H_tilde) :
    let V_filt := blockFilt p m M K N_blk
    let j' : Fin N_blk := ⟨j - q₀ + 2, hj'⟩
    ∃ W : AddSubgroup (TruncModule p m M),
      IsBlockOLLine p m M K N_blk j' W ∧
      V_filt j'.succ ≤ W ∧
      W ≤ filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ ∧
      Nat.card (W ⧸ (V_filt j'.succ).addSubgroupOf W) = p ^ K ∧
      p ^ K ≤ Nat.card (gradedSlice V_filt H_tilde j') := by
  dsimp only
  let V_filt := blockFilt p m M K N_blk
  let f := lambdaShift p m M
  let j' : Fin N_blk := ⟨j - q₀ + 2, hj'⟩
  let t_off : ℕ := 2 * K - (r + s₀)
  let d₀ : ℕ := (j * K + r) - (S₀ - C₀)
  obtain ⟨_, ht_lt, _, hidx_eq⟩ := shifted_block_index_bounds hK hr hs₀ hSC hdiv hj
  have hK_pos : 0 < K := Nat.zero_lt_of_lt hr
  have hidx0 : d₀ + t_off = j'.val * K := by
    simpa [d₀, t_off, j'] using hidx_eq 0 hK_pos
  let v₀ : TruncModule p m M := homPow f t_off w₀
  have hv₀_mem : v₀ ∈ V_filt j'.castSucc := by
    intro i t ht
    dsimp only [v₀, f]
    rw [homPow_lambdaShift_apply]
    split_ifs with hlt
    · rfl
    · apply hw₀_zero i ⟨t.val - t_off, by omega⟩
      have ht' : t.val < j'.val * K := ht
      change t.val - t_off < d₀
      omega
  have ht₀' : j'.val * K < M := by
    have h1 : j'.val + 1 ≤ N_blk := j'.isLt
    calc j'.val * K < j'.val * K + K := Nat.lt_add_of_pos_right hK_pos
      _ = (j'.val + 1) * K := by ring
      _ ≤ N_blk * K := Nat.mul_le_mul_right K h1
      _ = M := hM.symm
  have hv₀_ne : v₀ i₀ ⟨j'.val * K, ht₀'⟩ ≠ 0 := by
    have hnotlt : ¬ j'.val * K < t_off := by omega
    have hfin : (⟨j'.val * K - t_off, by omega⟩ : Fin M) = ⟨d₀, hd₀⟩ :=
      Fin.ext (by dsimp; omega)
    simpa [v₀, f, homPow_lambdaShift_apply, hnotlt, hfin] using hw₀_ne
  obtain ⟨hW_line, hW_card⟩ := primitive_OL_line_card hM j' v₀ hv₀_mem i₀ ht₀' hv₀_ne
  let W := (AddSubgroup.closure (Set.range fun b : Fin K => homPow f b.val v₀)) ⊔ V_filt j'.succ
  have hW_lo : V_filt j'.succ ≤ W := le_sup_right
  have hW_hi : W ≤ filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ := by
    refine sup_le ?_ le_sup_right
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨b, rfl⟩
    refine AddSubgroup.mem_sup_left ⟨?_, ?_⟩
    · dsimp only
      rw [show homPow f b.val v₀ = homPow f (t_off + b.val) w₀ from (homPow_add_trunc f t_off b.val w₀).symm]
      exact hshifts (t_off + b.val) (ht_lt b.val b.isLt)
    · intro i t ht
      dsimp only [f]
      rw [homPow_lambdaShift_apply]
      split_ifs with hlt
      · rfl
      · exact hv₀_mem i ⟨t.val - b.val, by omega⟩ (by
          have ht' : t.val < j'.val * K := ht
          change t.val - b.val < j'.val * K
          omega)
  have hslice_le : p ^ K ≤ Nat.card (gradedSlice V_filt H_tilde j') := by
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
  exact ⟨W, hW_line, hW_lo, hW_hi, hW_card, hslice_le⟩

end ShiftedBlockOLLineFill

/-! ## Section 3: Concrete Finite-Conductor Witnesses (`C₀ = 2` and `C₀ = 1`) -/

section ConcreteConductors

open Polynomial

/-- **Conductor Witness 1 (`C₀ = 2`, Frobenius-Collapsed Pair `{t², t²(1 + t)}`)**:
Over `Polynomial (ZMod p)` for every `p` (in particular every prime `p`), every monomial `X^n`
with `n ≥ 2` lies in the `ZMod p`-linear span of `{ (X^2)^a * (X^2 * (1 + X))^b | a + b ≥ 1 }`. -/
theorem conductor_frobenius_collapsed_t2_t2_1pt (p : ℕ) :
    let g₁ : Polynomial (ZMod p) := X ^ 2
    let g₂ : Polynomial (ZMod p) := X ^ 2 * (1 + X)
    let S : Set (Polynomial (ZMod p)) := {q | ∃ a b : ℕ, 1 ≤ a + b ∧ q = g₁ ^ a * g₂ ^ b}
    ∀ n : ℕ, 2 ≤ n → (X : Polynomial (ZMod p)) ^ n ∈ Submodule.span (ZMod p) S := by
  dsimp only
  let g₁ : Polynomial (ZMod p) := X ^ 2
  let g₂ : Polynomial (ZMod p) := X ^ 2 * (1 + X)
  let S : Set (Polynomial (ZMod p)) := {q | ∃ a b : ℕ, 1 ≤ a + b ∧ q = g₁ ^ a * g₂ ^ b}
  have hmul : ∀ f ∈ Submodule.span (ZMod p) S, g₁ * f ∈ Submodule.span (ZMod p) S := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro q ⟨a, b, hab, rfl⟩
      apply Submodule.subset_span
      refine ⟨a + 1, b, by omega, ?_⟩
      ring
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hx
  have h2 : (X : Polynomial (ZMod p)) ^ 2 ∈ Submodule.span (ZMod p) S := by
    apply Submodule.subset_span
    exact ⟨1, 0, by omega, by simp [g₁]⟩
  have h3 : (X : Polynomial (ZMod p)) ^ 3 ∈ Submodule.span (ZMod p) S := by
    have hg₂ : g₂ ∈ Submodule.span (ZMod p) S :=
      Submodule.subset_span ⟨0, 1, by omega, by simp⟩
    have hdiff : (X : Polynomial (ZMod p)) ^ 3 = g₂ - g₁ := by
      dsimp [g₁, g₂]; ring
    rw [hdiff]
    exact Submodule.sub_mem _ hg₂ h2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => exact h2
    | 3 => exact h3
    | m + 4 =>
      have hpow : (X : Polynomial (ZMod p)) ^ (m + 4) = g₁ * (X : Polynomial (ZMod p)) ^ (m + 2) := by
        dsimp [g₁]; ring
      rw [hpow]
      exact hmul _ (ih (m + 2) (by omega) (by omega))

/-- **Conductor Witness 2 (`C₀ = 2`, Pair `{t², t³}`)**:
Over `Polynomial (ZMod p)` for every `p`, every monomial `X^n` with `n ≥ 2` lies in the
`ZMod p`-linear span of `{ (X^2)^a * (X^3)^b | a + b ≥ 1 }`. -/
theorem conductor_t2_t3 (p : ℕ) :
    let g₁ : Polynomial (ZMod p) := X ^ 2
    let g₂ : Polynomial (ZMod p) := X ^ 3
    let S : Set (Polynomial (ZMod p)) := {q | ∃ a b : ℕ, 1 ≤ a + b ∧ q = g₁ ^ a * g₂ ^ b}
    ∀ n : ℕ, 2 ≤ n → (X : Polynomial (ZMod p)) ^ n ∈ Submodule.span (ZMod p) S := by
  dsimp only
  let g₁ : Polynomial (ZMod p) := X ^ 2
  let g₂ : Polynomial (ZMod p) := X ^ 3
  let S : Set (Polynomial (ZMod p)) := {q | ∃ a b : ℕ, 1 ≤ a + b ∧ q = g₁ ^ a * g₂ ^ b}
  have hmul : ∀ f ∈ Submodule.span (ZMod p) S, g₁ * f ∈ Submodule.span (ZMod p) S := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro q ⟨a, b, hab, rfl⟩
      apply Submodule.subset_span
      refine ⟨a + 1, b, by omega, ?_⟩
      ring
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hx
  have h2 : (X : Polynomial (ZMod p)) ^ 2 ∈ Submodule.span (ZMod p) S :=
    Submodule.subset_span ⟨1, 0, by omega, by simp [g₁]⟩
  have h3 : (X : Polynomial (ZMod p)) ^ 3 ∈ Submodule.span (ZMod p) S :=
    Submodule.subset_span ⟨0, 1, by omega, by simp [g₂]⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => exact h2
    | 3 => exact h3
    | m + 4 =>
      have hpow : (X : Polynomial (ZMod p)) ^ (m + 4) = g₁ * (X : Polynomial (ZMod p)) ^ (m + 2) := by
        dsimp [g₁]; ring
      rw [hpow]
      exact hmul _ (ih (m + 2) (by omega) (by omega))

/-- Defining polynomial `X^2 + X + 1 ∈ 𝔽₂[X]` for `𝔽₄ = AdjoinRoot (X^2 + X + 1)`. -/
noncomputable def f4Poly : Polynomial (ZMod 2) := X ^ 2 + X + 1

/-- **Conductor Witness 3 (`C₀ = 1`, `𝔽₄[t]` Pair `{t, ω t}`)**:
Over `𝔽₄[t]` where `𝔽₄ = AdjoinRoot (X^2 + X + 1 : Polynomial (ZMod 2))` and `ω` is the
adjoined root, EVERY `C c * X^n` (`c ∈ 𝔽₄`, `n ≥ 1`) lies in the `ZMod 2`-linear span of
`{ X^a * (C ω * X)^b | a + b ≥ 1 }`. -/
theorem conductor_f4_t_wt :
    let F4 := AdjoinRoot f4Poly
    let ω : F4 := AdjoinRoot.root f4Poly
    let g₁ : Polynomial F4 := X
    let g₂ : Polynomial F4 := C ω * X
    let S : Set (Polynomial F4) := {q | ∃ a b : ℕ, 1 ≤ a + b ∧ q = g₁ ^ a * g₂ ^ b}
    ∀ (c : F4) (n : ℕ), 1 ≤ n → C c * (X : Polynomial F4) ^ n ∈ Submodule.span (ZMod 2) S := by
  dsimp only
  let F4 := AdjoinRoot f4Poly
  let ω : F4 := AdjoinRoot.root f4Poly
  let g₁ : Polynomial F4 := X
  let g₂ : Polynomial F4 := C ω * X
  let S : Set (Polynomial F4) := {q | ∃ a b : ℕ, 1 ≤ a + b ∧ q = g₁ ^ a * g₂ ^ b}
  have hω_sq : ω ^ 2 = ω + 1 := by
    have hroot : Polynomial.aeval ω f4Poly = 0 :=
      (AdjoinRoot.aeval_eq f4Poly).trans AdjoinRoot.mk_self
    have h0 : ω ^ 2 + ω + 1 = 0 := by
      simpa [f4Poly, map_add, map_pow, map_one] using hroot
    have hchar2 : ∀ x : F4, x + x = 0 := fun x => by
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      have h2' : (2 : F4) = 0 := by
        simpa [map_ofNat] using congrArg (algebraMap (ZMod 2) F4) h2
      calc x + x = (2 : F4) * x := by ring
        _ = 0 := by rw [h2', zero_mul]
    calc ω ^ 2 = (ω ^ 2 + ω + 1) + (ω + 1) := by
          have := hchar2 (ω + 1)
          linear_combination -this
      _ = 0 + (ω + 1) := by rw [h0]
      _ = ω + 1 := zero_add _
  have hf4_span : ∀ c : F4, ∃ a₀ a₁ : ZMod 2,
      c = algebraMap (ZMod 2) F4 a₀ + algebraMap (ZMod 2) F4 a₁ * ω := by
    intro c
    refine AdjoinRoot.induction_on f4Poly c fun g => ?_
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a₀, a₁, ha⟩ := hp
      obtain ⟨b₀, b₁, hb⟩ := hq
      refine ⟨a₀ + b₀, a₁ + b₁, ?_⟩
      rw [map_add, ha, hb, map_add, map_add]
      ring
    | monomial k r =>
      have hω_pow : ∀ m : ℕ, ∃ u₀ u₁ : ZMod 2,
          ω ^ m = algebraMap (ZMod 2) F4 u₀ + algebraMap (ZMod 2) F4 u₁ * ω := by
        intro m
        induction m with
        | zero => exact ⟨1, 0, by simp⟩
        | succ m ih =>
          obtain ⟨u₀, u₁, hu⟩ := ih
          refine ⟨u₁, u₀ + u₁, ?_⟩
          rw [pow_succ, hu, add_mul, mul_assoc, ← sq, hω_sq, map_add]
          ring
      obtain ⟨u₀, u₁, hu⟩ := hω_pow k
      refine ⟨r * u₀, r * u₁, ?_⟩
      have hmk : AdjoinRoot.mk f4Poly (Polynomial.monomial k r) =
          algebraMap (ZMod 2) F4 r * ω ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmk, hu, map_mul, map_mul]
      ring
  intro c n hn
  obtain ⟨a₀, a₁, rfl⟩ := hf4_span c
  have h1_mem : (X : Polynomial F4) ^ n ∈ Submodule.span (ZMod 2) S :=
    Submodule.subset_span ⟨n, 0, by omega, by simp [g₁]⟩
  have hω_mem : C ω * (X : Polynomial F4) ^ n ∈ Submodule.span (ZMod 2) S := by
    apply Submodule.subset_span
    refine ⟨n - 1, 1, by omega, ?_⟩
    dsimp [g₁, g₂]
    have hpow : X ^ (n - 1) * (C ω * X) = C ω * X ^ ((n - 1) + 1) := by
      rw [pow_succ]
      ring
    rw [pow_one, hpow, Nat.sub_add_cancel hn]
  have hdecomp : C (algebraMap (ZMod 2) F4 a₀ + algebraMap (ZMod 2) F4 a₁ * ω) * (X : Polynomial F4) ^ n =
      a₀ • (X : Polynomial F4) ^ n + a₁ • (C ω * (X : Polynomial F4) ^ n) := by
    rw [map_add, map_mul, add_mul, Algebra.smul_def, Algebra.smul_def]
    change (C (algebraMap (ZMod 2) F4 a₀) * X ^ n + C (algebraMap (ZMod 2) F4 a₁) * C ω * X ^ n) =
      C (algebraMap (ZMod 2) F4 a₀) * X ^ n + C (algebraMap (ZMod 2) F4 a₁) * (C ω * X ^ n)
    ring
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a₀ h1_mem) (Submodule.smul_mem _ a₁ hω_mem)

end ConcreteConductors

/-! ## Section 4: Parikh-Vector Fiber Cardinality & Non-Homogeneous Almost-Superadditivity -/

section ParikhAndAlmostSuperadditivity

/-- The finite set of all Parikh vectors `v : Fin k → ℕ` summing to `n`. -/
def parikhVectors (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter (fun v => ∑ i : Fin k, v i = n)

lemma mem_parikhVectors {k n : ℕ} {v : Fin k → ℕ} :
    v ∈ parikhVectors k n ↔ ∑ i : Fin k, v i = n := by
  simp only [parikhVectors, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : v i ≤ ∑ j : Fin k, v j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ i)
  omega

/-- Hockey-stick identity: `∑ r ∈ range (n + 1), choose (r + m) m = choose (n + m + 1) (m + 1)`. -/
private lemma sum_range_choose_add (m n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), Nat.choose (r + m) m = Nat.choose (n + m + 1) (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + 1 + m = n + m + 1 := by omega
    rw [h1, add_comm, ← Nat.choose_succ_succ (n + m + 1) m]

/-- Exact stars-and-bars cardinality of `parikhVectors (m + 1) n`. -/
private lemma parikhVectors_card_succ (m : ℕ) :
    ∀ n : ℕ, (parikhVectors (m + 1) n).card = Nat.choose (n + m) m := by
  induction m with
  | zero =>
    intro n
    have hset : parikhVectors 1 n = {fun _ : Fin 1 => n} := by
      ext v
      simp only [mem_parikhVectors, Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · intro hv
        funext i
        fin_cases i
        exact hv
      · intro hv; subst hv; rfl
    rw [hset, Finset.card_singleton]
    simp
  | succ m ih =>
    intro n
    have hbi : (parikhVectors (m + 2) n).card =
        ∑ r ∈ Finset.range (n + 1), (parikhVectors (m + 1) r).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun v _ => (⟨n - v (Fin.last (m + 1)), Fin.init v⟩ : Σ _ : ℕ, Fin (m + 1) → ℕ))
        ?_ ?_ ?_
      · intro v hv
        rw [mem_parikhVectors] at hv
        have hsplit : (∑ i : Fin (m + 1), v i.castSucc) + v (Fin.last (m + 1)) = n := by
          rw [← Fin.sum_univ_castSucc]; exact hv
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
        rw [mem_parikhVectors]
        change ∑ i : Fin (m + 1), v i.castSucc = n - v (Fin.last (m + 1))
        omega
      · intro v₁ hv₁ v₂ hv₂ hEq
        rw [mem_parikhVectors] at hv₁ hv₂
        have hinit : Fin.init v₁ = Fin.init v₂ := congrArg Sigma.snd hEq
        have hlast : v₁ (Fin.last (m + 1)) = v₂ (Fin.last (m + 1)) := by
          have hs1 : (∑ i : Fin (m + 1), v₁ i.castSucc) + v₁ (Fin.last (m + 1)) = n := by
            rw [← Fin.sum_univ_castSucc]; exact hv₁
          have hs2 : (∑ i : Fin (m + 1), v₂ i.castSucc) + v₂ (Fin.last (m + 1)) = n := by
            rw [← Fin.sum_univ_castSucc]; exact hv₂
          have hsum_eq : ∑ i : Fin (m + 1), v₁ i.castSucc = ∑ i : Fin (m + 1), v₂ i.castSucc :=
            Finset.sum_congr rfl fun i _ => congrFun hinit i
          omega
        funext i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact congrFun hinit j
        · exact hlast
      · intro ⟨r, u⟩ hru
        rw [Finset.mem_sigma, Finset.mem_range, mem_parikhVectors] at hru
        dsimp only at hru
        let v : Fin (m + 2) → ℕ := Fin.snoc u (n - r)
        refine ⟨v, ?_, ?_⟩
        · rw [mem_parikhVectors, Fin.sum_univ_castSucc]
          simp only [v, Fin.snoc_castSucc, Fin.snoc_last, hru.2]
          omega
        · refine Sigma.ext ?_ ?_
          · dsimp only [v]
            rw [Fin.snoc_last]
            omega
          · exact heq_of_eq (by
              funext i
              simp [v, Fin.init, Fin.snoc_castSucc])
    rw [hbi]
    simp_rw [ih]
    exact sum_range_choose_add m n

/-- **Parikh-Vector Fiber Cardinality**:
For every `k ≥ 1` and `n : ℕ`, the set `parikhVectors k n` of Parikh vectors
`{(n₁, ..., n_k) : Fin k → ℕ | ∑ i, n_i = n}` satisfies:
1. Exact stars-and-bars count: `(parikhVectors k n).card = Nat.choose (n + k - 1) (k - 1)`, AND
2. Polynomial upper bound: `(parikhVectors k n).card ≤ (n + 1) ^ (k - 1)`
(yielding conditioning cost at most `(k - 1) * log (n + 1) = o(n)`). -/
theorem parikh_vector_card_le (k n : ℕ) (hk : 1 ≤ k) :
    (parikhVectors k n).card = Nat.choose (n + k - 1) (k - 1) ∧
    (parikhVectors k n).card ≤ (n + 1) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  constructor
  · simpa [Nat.add_sub_cancel] using parikhVectors_card_succ m n
  · have hle : (parikhVectors (m + 1) n).card ≤
        (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).card := by
      refine Finset.card_le_card_of_injOn Fin.init ?_ ?_
      · intro v hv
        rw [Finset.mem_coe, mem_parikhVectors] at hv
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        have hle_i : v i.castSucc ≤ ∑ j : Fin (m + 1), v j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ i.castSucc)
        change v i.castSucc < n + 1
        omega
      · intro v₁ hv₁ v₂ hv₂ hinit
        rw [Finset.mem_coe, mem_parikhVectors] at hv₁ hv₂
        have hlast : v₁ (Fin.last m) = v₂ (Fin.last m) := by
          have hs1 := Fin.sum_univ_castSucc v₁
          have hs2 := Fin.sum_univ_castSucc v₂
          have hsum_eq : ∑ i : Fin m, v₁ i.castSucc = ∑ i : Fin m, v₂ i.castSucc :=
            Finset.sum_congr rfl fun i _ => congrFun hinit i
          omega
        funext i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact congrFun hinit j
        · exact hlast
    have hpi : (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).card = (n + 1) ^ m := by
      simp
    simpa [hpi] using hle

/-- Pushforward weight `(ψ_* μ)(y) = ∑_{b : ψ b = y} μ(b)` on finite discrete sets. -/
def pushforwardWeight {B B' : Type*} [Fintype B] [DecidableEq B']
    (ψ : B → B') (μ : B → ℝ) (y : B') : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b => ψ b = y), μ b

lemma pushforwardWeight_nonneg {B B' : Type*} [Fintype B] [DecidableEq B']
    (ψ : B → B') {μ : B → ℝ} (hμ : ∀ b, 0 ≤ μ b) (y : B') :
    0 ≤ pushforwardWeight ψ μ y :=
  Finset.sum_nonneg fun b _ => hμ b

lemma sum_pushforwardWeight {B B' : Type*} [Fintype B] [Fintype B'] [DecidableEq B']
    (ψ : B → B') (μ : B → ℝ) :
    ∑ y : B', pushforwardWeight ψ μ y = ∑ b : B, μ b := by
  unfold pushforwardWeight
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) μ

/-- Jensen upper bound for Shannon entropy on a finite support `s`:
`∑ b ∈ s, negMulLog (τ b) ≤ log s.card` for any probability weight `τ` on `s`. -/
private lemma sum_negMulLog_le_log_card {B : Type*} (s : Finset B) {τ : B → ℝ}
    (hτ_nonneg : ∀ b ∈ s, 0 ≤ τ b) (hτ_sum : ∑ b ∈ s, τ b = 1) (hs : s.Nonempty) :
    ∑ b ∈ s, Real.negMulLog (τ b) ≤ Real.log (s.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hw_nonneg : ∀ b ∈ s, 0 ≤ (1 : ℝ) / (s.card : ℝ) := fun _ _ =>
    div_nonneg zero_le_one (le_of_lt hcard_pos)
  have hw_sum : ∑ _b ∈ s, (1 : ℝ) / (s.card : ℝ) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard_pos)]
  have hjensen := Real.concaveOn_negMulLog.le_map_sum hw_nonneg hw_sum hτ_nonneg
  simp only [smul_eq_mul] at hjensen
  have hlhs : ∑ b ∈ s, ((1 : ℝ) / (s.card : ℝ)) * Real.negMulLog (τ b) =
      ((1 : ℝ) / (s.card : ℝ)) * ∑ b ∈ s, Real.negMulLog (τ b) := by
    rw [← Finset.mul_sum]
  have hrhs_arg : ∑ b ∈ s, ((1 : ℝ) / (s.card : ℝ)) * τ b = (1 : ℝ) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, hτ_sum, mul_one]
  rw [hlhs, hrhs_arg] at hjensen
  have hneg : Real.negMulLog ((1 : ℝ) / (s.card : ℝ)) =
      ((1 : ℝ) / (s.card : ℝ)) * Real.log (s.card : ℝ) := by
    unfold Real.negMulLog
    rw [one_div, Real.log_inv]
    ring
  rw [hneg] at hjensen
  exact le_of_mul_le_mul_left hjensen (div_pos zero_lt_one hcard_pos)

private lemma negMulLog_mul_nonneg {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Real.negMulLog (c * t) = t * Real.negMulLog c + c * Real.negMulLog t := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.negMulLog]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.negMulLog]
    · unfold Real.negMulLog
      rw [Real.log_mul (ne_of_gt hc_pos) (ne_of_gt ht_pos)]
      ring

/-- **Fiber-Cardinality Entropy Drop Bound**:
If every fiber `ψ⁻¹(y)` of `ψ : B → B'` has cardinality at most `F` (`1 ≤ F`), then
`shannonEntropy (pushforwardWeight ψ μ) ≥ shannonEntropy μ - Real.log (F : ℝ)`. -/
theorem shannonEntropy_pushforward_ge_sub_log_fiber {B B' : Type*}
    [Fintype B] [Fintype B'] [DecidableEq B']
    (ψ : B → B') {μ : B → ℝ} (hμ_nonneg : ∀ b, 0 ≤ μ b) (hμ_sum : ∑ b : B, μ b = 1)
    {F : ℕ} (hF : 1 ≤ F)
    (hfiber : ∀ y : B', (Finset.univ.filter (fun b => ψ b = y)).card ≤ F) :
    shannonEntropy μ - Real.log (F : ℝ) ≤ shannonEntropy (pushforwardWeight ψ μ) := by
  have hF_pos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hF)
  have hlogF_nonneg : 0 ≤ Real.log (F : ℝ) := Real.log_nonneg (by exact_mod_cast hF)
  have hdecomp : shannonEntropy μ ≤
      shannonEntropy (pushforwardWeight ψ μ) +
        ∑ y : B', pushforwardWeight ψ μ y * Real.log (F : ℝ) := by
    unfold shannonEntropy
    rw [← Finset.sum_fiberwise_of_maps_to (g := ψ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    set s := Finset.univ.filter (fun b : B => ψ b = y)
    set q := pushforwardWeight ψ μ y
    have hq_nonneg : 0 ≤ q := pushforwardWeight_nonneg ψ hμ_nonneg y
    rcases eq_or_lt_of_le hq_nonneg with hq0 | hq_pos
    · have hμ0 : ∀ b ∈ s, μ b = 0 := fun b hb => by
        have hle : μ b ≤ ∑ c ∈ s, μ c := Finset.single_le_sum (fun c _ => hμ_nonneg c) hb
        have hq_eq : q = ∑ c ∈ s, μ c := rfl
        linarith [hμ_nonneg b, hq0, hq_eq]
      have hzero : ∑ b ∈ s, Real.negMulLog (μ b) = 0 :=
        Finset.sum_eq_zero fun b hb => by rw [hμ0 b hb, Real.negMulLog_zero]
      rw [hzero, ← hq0, Real.negMulLog_zero, zero_mul, add_zero]
    · have hs_ne : s.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : q = 0 := by simp [q, pushforwardWeight, s, hemp]
        linarith
      let τ : B → ℝ := fun b => μ b / q
      have hτ_nonneg : ∀ b ∈ s, 0 ≤ τ b := fun b _ => div_nonneg (hμ_nonneg b) (le_of_lt hq_pos)
      have hτ_sum : ∑ b ∈ s, τ b = 1 := by
        simp only [τ, ← Finset.sum_div]
        exact div_self (ne_of_gt hq_pos)
      have hsplit : ∑ b ∈ s, Real.negMulLog (μ b) =
          Real.negMulLog q + q * ∑ b ∈ s, Real.negMulLog (τ b) := by
        have hterm : ∀ b ∈ s, Real.negMulLog (μ b) =
            τ b * Real.negMulLog q + q * Real.negMulLog (τ b) := fun b hb => by
          have hmul : μ b = q * τ b := by
            dsimp [τ]; rw [mul_div_cancel₀ _ (ne_of_gt hq_pos)]
          conv_lhs => rw [hmul]
          exact negMulLog_mul_nonneg (le_of_lt hq_pos) (hτ_nonneg b hb)
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, hτ_sum, one_mul]
      have hfib_ent : ∑ b ∈ s, Real.negMulLog (τ b) ≤ Real.log (F : ℝ) :=
        (sum_negMulLog_le_log_card s hτ_nonneg hτ_sum hs_ne).trans
          (Real.log_le_log (Nat.cast_pos.mpr hs_ne.card_pos) (Nat.cast_le.mpr (hfiber y)))
      rw [hsplit]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hfib_ent (le_of_lt hq_pos))
  have hsum_q : ∑ y : B', pushforwardWeight ψ μ y = 1 := by
    rw [sum_pushforwardWeight, hμ_sum]
  rw [← Finset.sum_mul, hsum_q, one_mul] at hdecomp
  linarith [hlogF_nonneg, hF_pos]

/-- Concavity of `shannonEntropy` under finite convex mixtures. -/
theorem shannonEntropy_convex_combo_ge {W B : Type*} [Fintype W] [Fintype B]
    (s : Finset W) {τ : W → ℝ} {ν : W → B → ℝ}
    (hτ_nonneg : ∀ ω ∈ s, 0 ≤ τ ω) (hτ_sum : ∑ ω ∈ s, τ ω = 1)
    (hν_nonneg : ∀ ω ∈ s, ∀ y : B, 0 ≤ ν ω y) :
    ∑ ω ∈ s, τ ω * shannonEntropy (ν ω) ≤
      shannonEntropy (fun y => ∑ ω ∈ s, τ ω * ν ω y) := by
  unfold shannonEntropy
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  exact Real.concaveOn_negMulLog.le_map_sum hτ_nonneg hτ_sum (fun ω hω => hν_nonneg ω hω y)

/-- **Non-Homogeneous Ultrametric Almost-Superadditivity (General Overshoot Form)**:
If a measure `μ` decomposes via a stopping-time cut-set `W` with weights `p : W → ℝ`,
coarse `D_s`-ball assignments `ball : W → A`, overshoot depths `r : W → ℕ` (`r ω < e_max`),
and fine scale-`M` branch measures `ν_ω : B → ℝ` satisfying
`H_1(ν_ω) ≥ H_1(μ_M) - r_ω * D_0` (with `D_0 ≥ 0`), then:
`H_1(μ_{s+M}) ≥ H_1(ν_s) + H_1(μ_M) - (e_max - 1) * D_0`. -/
theorem nonhom_ultrametric_almost_superadditive_general {W A B : Type*}
    [Fintype W] [Fintype A] [DecidableEq A] [Fintype B]
    {p : W → ℝ} (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : W, p ω = 1)
    (ball : W → A)
    (ν_branch : W → B → ℝ)
    (hνb_nonneg : ∀ ω y, 0 ≤ ν_branch ω y)
    (hνb_sum : ∀ ω, ∑ y : B, ν_branch ω y = 1)
    {H_M D_0 : ℝ} (hD₀ : 0 ≤ D_0)
    {e_max : ℕ} (he_max : 1 ≤ e_max)
    (r : W → ℕ) (hr : ∀ ω, r ω < e_max)
    (hbranch_ent : ∀ ω, H_M - (r ω : ℝ) * D_0 ≤ shannonEntropy (ν_branch ω)) :
    let ν_s : A → ℝ := fun a => ∑ ω ∈ Finset.univ.filter (fun ω => ball ω = a), p ω
    let μ_sM : A × B → ℝ := fun x =>
      ∑ ω ∈ Finset.univ.filter (fun ω => ball ω = x.1), p ω * ν_branch ω x.2
    shannonEntropy ν_s + H_M - ((e_max - 1 : ℕ) : ℝ) * D_0 ≤ shannonEntropy μ_sM := by
  dsimp only
  set ν_s : A → ℝ := fun a => ∑ ω ∈ Finset.univ.filter (fun ω => ball ω = a), p ω
  set μ_sM : A × B → ℝ := fun x =>
    ∑ ω ∈ Finset.univ.filter (fun ω => ball ω = x.1), p ω * ν_branch ω x.2
  have hfiber : ∀ a : A,
      Real.negMulLog (ν_s a) +
        ∑ ω ∈ Finset.univ.filter (fun ω => ball ω = a), p ω * shannonEntropy (ν_branch ω) ≤
      ∑ y : B, Real.negMulLog (μ_sM (a, y)) := by
    intro a
    set Wa := Finset.univ.filter (fun ω : W => ball ω = a)
    have hνa_nonneg : 0 ≤ ν_s a := Finset.sum_nonneg fun ω _ => hp_nonneg ω
    rcases eq_or_lt_of_le hνa_nonneg with hν0 | hνpos
    · have hp0 : ∀ ω ∈ Wa, p ω = 0 := fun ω hω => by
        have hle : p ω ≤ ∑ ω' ∈ Wa, p ω' := Finset.single_le_sum (fun ω' _ => hp_nonneg ω') hω
        linarith [hp_nonneg ω]
      have hsum1 : ∑ ω ∈ Wa, p ω * shannonEntropy (ν_branch ω) = 0 :=
        Finset.sum_eq_zero fun ω hω => by rw [hp0 ω hω, zero_mul]
      have hsum2 : ∑ y : B, Real.negMulLog (μ_sM (a, y)) = 0 :=
        Finset.sum_eq_zero fun y _ => by
          have h0 : μ_sM (a, y) = 0 :=
            Finset.sum_eq_zero fun ω hω => by rw [hp0 ω hω, zero_mul]
          rw [h0, Real.negMulLog_zero]
      rw [← hν0, Real.negMulLog_zero, hsum1, hsum2, add_zero]
    · let τ : W → ℝ := fun ω => p ω / ν_s a
      have hτ_nonneg : ∀ ω ∈ Wa, 0 ≤ τ ω := fun ω _ => div_nonneg (hp_nonneg ω) (le_of_lt hνpos)
      have hτ_sum : ∑ ω ∈ Wa, τ ω = 1 := by
        simp only [τ, ← Finset.sum_div]
        exact div_self (ne_of_gt hνpos)
      let mix : B → ℝ := fun y => ∑ ω ∈ Wa, τ ω * ν_branch ω y
      have hmix_nonneg : ∀ y : B, 0 ≤ mix y := fun y =>
        Finset.sum_nonneg fun ω hω => mul_nonneg (hτ_nonneg ω hω) (hνb_nonneg ω y)
      have hmix_sum : ∑ y : B, mix y = 1 := by
        simp only [mix]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hνb_sum, mul_one, hτ_sum]
      have hscale : ∀ y : B, μ_sM (a, y) = ν_s a * mix y := fun y => by
        simp only [μ_sM, mix, Wa, Finset.mul_sum, τ]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hνpos)]
      have hdecomp_a : ∑ y : B, Real.negMulLog (μ_sM (a, y)) =
          Real.negMulLog (ν_s a) + ν_s a * shannonEntropy mix := by
        have hterm : ∀ y : B, Real.negMulLog (μ_sM (a, y)) =
            mix y * Real.negMulLog (ν_s a) + ν_s a * Real.negMulLog (mix y) := fun y => by
          rw [hscale y, negMulLog_mul_nonneg (le_of_lt hνpos) (hmix_nonneg y)]
        rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, hmix_sum, one_mul]
        rfl
      have hconc := shannonEntropy_convex_combo_ge Wa hτ_nonneg hτ_sum (fun ω _ y => hνb_nonneg ω y)
      have hmul_conc : ∑ ω ∈ Wa, p ω * shannonEntropy (ν_branch ω) ≤ ν_s a * shannonEntropy mix := by
        have hrewrite : ∑ ω ∈ Wa, p ω * shannonEntropy (ν_branch ω) =
            ν_s a * ∑ ω ∈ Wa, τ ω * shannonEntropy (ν_branch ω) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          dsimp [τ]
          rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hνpos)]
        rw [hrewrite]
        exact mul_le_mul_of_nonneg_left hconc (le_of_lt hνpos)
      rw [hdecomp_a]
      linarith
  have hsum_all : shannonEntropy ν_s + ∑ ω : W, p ω * shannonEntropy (ν_branch ω) ≤
      shannonEntropy μ_sM := by
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hfiber a
    rw [Finset.sum_add_distrib, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)] at h1
    simpa [shannonEntropy, Fintype.sum_prod_type] using h1
  have hlower : H_M - ((e_max - 1 : ℕ) : ℝ) * D_0 ≤ ∑ ω : W, p ω * shannonEntropy (ν_branch ω) := by
    have hpt : ∀ ω : W, p ω * (H_M - ((e_max - 1 : ℕ) : ℝ) * D_0) ≤
        p ω * shannonEntropy (ν_branch ω) := by
      intro ω
      have hr_le : (r ω : ℝ) ≤ ((e_max - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show r ω ≤ e_max - 1 by have := hr ω; omega)
      have hge : H_M - ((e_max - 1 : ℕ) : ℝ) * D_0 ≤ shannonEntropy (ν_branch ω) := by
        have hmul : (r ω : ℝ) * D_0 ≤ ((e_max - 1 : ℕ) : ℝ) * D_0 :=
          mul_le_mul_of_nonneg_right hr_le hD₀
        linarith [hbranch_ent ω]
      exact mul_le_mul_of_nonneg_left hge (hp_nonneg ω)
    calc H_M - ((e_max - 1 : ℕ) : ℝ) * D_0
        = (∑ ω : W, p ω) * (H_M - ((e_max - 1 : ℕ) : ℝ) * D_0) := by rw [hp_sum, one_mul]
      _ = ∑ ω : W, p ω * (H_M - ((e_max - 1 : ℕ) : ℝ) * D_0) := Finset.sum_mul _ _ _
      _ ≤ ∑ ω : W, p ω * shannonEntropy (ν_branch ω) := Finset.sum_le_sum fun ω _ => hpt ω
  linarith [hsum_all, hlower, he_max]

/-- **Non-Homogeneous Ultrametric Almost-Superadditivity (Discrete Ball-Partition Form)**:
On finite discrete ball partitions `A` (`D_s`) and `B` (`D_M`), if a measure `μ` decomposes via
a stopping-time cut-set `W` where each `ω ∈ W` contracts by depth `s + r_ω` (`0 ≤ r_ω < e_max`,
`1 ≤ e_max`) and applies a map `ψ ω : B → B` (exact bijection on scale-`(M - r_ω)` quotient balls,
so every fiber has cardinality `≤ K₀ ^ (r ω)` with branching factor `K₀ ≥ 1` and `D₀ = log K₀`),
then:
`H(μ; D_{s+M}) ≥ H(μ; D_s) + H(μ; D_M) - (e_max - 1) * D₀`. -/
theorem nonhom_ultrametric_almost_superadditive {W A B : Type*}
    [Fintype W] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {p : W → ℝ} (hp_nonneg : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : W, p ω = 1)
    (ball : W → A)
    {μM : B → ℝ} (hμM_nonneg : ∀ b, 0 ≤ μM b) (hμM_sum : ∑ b : B, μM b = 1)
    {K₀ e_max : ℕ} (hK₀ : 1 ≤ K₀) (he_max : 1 ≤ e_max)
    (r : W → ℕ) (hr : ∀ ω, r ω < e_max)
    (ψ : W → B → B)
    (hfiber : ∀ (ω : W) (y : B), (Finset.univ.filter (fun b : B => ψ ω b = y)).card ≤ K₀ ^ (r ω)) :
    let D₀ : ℝ := Real.log (K₀ : ℝ)
    let ν_s : A → ℝ := fun a => ∑ ω ∈ Finset.univ.filter (fun ω => ball ω = a), p ω
    let μ_sM : A × B → ℝ := fun x =>
      ∑ ω ∈ Finset.univ.filter (fun ω => ball ω = x.1), p ω * pushforwardWeight (ψ ω) μM x.2
    shannonEntropy ν_s + shannonEntropy μM - ((e_max - 1 : ℕ) : ℝ) * D₀ ≤
      shannonEntropy μ_sM := by
  dsimp only
  have hD₀ : 0 ≤ Real.log (K₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hK₀)
  refine nonhom_ultrametric_almost_superadditive_general hp_nonneg hp_sum ball
    (fun ω => pushforwardWeight (ψ ω) μM)
    (fun ω y => pushforwardWeight_nonneg (ψ ω) hμM_nonneg y)
    (fun ω => by rw [sum_pushforwardWeight, hμM_sum])
    hD₀ he_max r hr (fun ω => ?_)
  have hKpow : 1 ≤ K₀ ^ r ω := Nat.one_le_pow (r ω) K₀ (lt_of_lt_of_le Nat.zero_lt_one hK₀)
  have hdrop := shannonEntropy_pushforward_ge_sub_log_fiber (ψ ω) hμM_nonneg hμM_sum hKpow (hfiber ω)
  have hlog : Real.log ((K₀ ^ r ω : ℕ) : ℝ) = (r ω : ℝ) * Real.log (K₀ : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rwa [hlog] at hdrop

end ParikhAndAlmostSuperadditivity

/-! ## Section 5: Crowning End-to-End Non-Homogeneous Finite-Scale Saturation Assembly (Theorem 1.5) -/

section NonHomogeneousSaturationAssembly

/-- Discrete measurable space on any quotient `V ⧸ K` of a discrete group `V`. -/
local instance instDiscreteMeasurableSpaceQuotientS5 {V : Type*} [AddCommGroup V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (K : AddSubgroup V) :
    DiscreteMeasurableSpace (V ⧸ K) :=
  ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩

/-- **Bridge Lemma — Subgroup KL Deficit to Graded-Slice KL Sum on `TruncModule p m M`**:
Connects `subgroupKLDeficit id H_tilde μ_target.toMeasure` (produced by Engine 1's backward
conditional-entropy pullback + KVM monomial sum) directly to the sum of graded-slice KL deficits
over `blockFilt p m M K N_blk` via `theorem1_1_iv_graded_filtration_decomposition`. -/
theorem graded_slice_kl_sum_le_subgroupKLDeficit
    {p m M K N_blk : ℕ} [NeZero p] (hM : M = N_blk * K)
    [MeasurableSpace (TruncModule p m M)] [DiscreteMeasurableSpace (TruncModule p m M)]
    (H_tilde : AddSubgroup (TruncModule p m M))
    (μ_target : PMF (TruncModule p m M)) :
    let V_filt := blockFilt p m M K N_blk
    ∑ j : Fin N_blk,
      (Real.log (Nat.card (gradedSlice V_filt H_tilde j) : ℝ) -
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ id |
          ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j.castSucc ⊔ V_filt j.succ) ∘ id,
            QuotientAddGroup.mk' (V_filt j.castSucc) ∘ id⟩ ; μ_target.toMeasure]) ≤
      subgroupKLDeficit id H_tilde μ_target.toMeasure := by
  dsimp only
  exact theorem1_1_iv_graded_filtration_decomposition (μ := μ_target.toMeasure)
    (blockFilt p m M K N_blk)
    (blockFilt_zero p m M K N_blk)
    (blockFilt_last p m M K N_blk hM)
    (blockFilt_antitone p m M K N_blk)
    H_tilde measurable_id

/-- **Engine 1 Combined Bound — Backward Pullback + KVM Sum + Graded-Filtration KL Decomposition**:
Combines `backward_condEntropy_pullback_mixture_proj`, `backward_pullback_kvm_sum`, and
`graded_slice_kl_sum_le_subgroupKLDeficit` on `H_tilde := Finset.univ.sup (fun c => (G_raw c).map (proj_c c))`. -/
theorem backward_pullback_kvm_graded_kl_sum
    {p m M K N_blk : ℕ} [NeZero p] (hM : M = N_blk * K)
    [MeasurableSpace (TruncModule p m M)] [DiscreteMeasurableSpace (TruncModule p m M)]
    {V W_mix ι : Type*}
    [AddCommGroup V] [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Fintype W_mix] [DecidableEq W_mix]
    [Fintype ι]
    {V_comp : W_mix → Type*}
    [∀ w, AddCommGroup (V_comp w)] [∀ w, Fintype (V_comp w)] [∀ w, DecidableEq (V_comp w)]
    [∀ w, MeasurableSpace (V_comp w)] [∀ w, DiscreteMeasurableSpace (V_comp w)]
    (p_mix : W_mix → ℝ≥0∞) (hp_mix : ∑ w : W_mix, p_mix w = 1)
    (μ_comp : ∀ w : W_mix, PMF (V_comp w))
    (b_mix : W_mix → V) (φ_mix : ∀ w : W_mix, V_comp w →+ V)
    (H : AddSubgroup V) {kl_H : ℝ}
    (hkl_H : subgroupKLDeficit id H
      (((PMF.ofFintype p_mix hp_mix).bind
        (fun w => (μ_comp w).map (fun y => b_mix w + φ_mix w y))).toMeasure) ≤ kl_H)
    (η_idx : ι → W_mix)
    (hη_pos : ∀ c : ι, 0 < (p_mix (η_idx c)).toReal)
    (hφ_inj : ∀ c : ι, Function.Injective (φ_mix (η_idx c)))
    (G_raw : ∀ c : ι, AddSubgroup (V_comp (η_idx c)))
    (hG_raw : ∀ c : ι, (G_raw c).map (φ_mix (η_idx c)) = H ⊓ (φ_mix (η_idx c)).range)
    (proj_c : ∀ c : ι, V_comp (η_idx c) →+ TruncModule p m M)
    (μ_target : PMF (TruncModule p m M))
    (hμ_target : ∀ c : ι, (μ_comp (η_idx c)).map (proj_c c) = μ_target) :
    let V_filt := blockFilt p m M K N_blk
    let H_tilde : AddSubgroup (TruncModule p m M) :=
      Finset.univ.sup (fun c : ι => (G_raw c).map (proj_c c))
    subgroupKLDeficit id H_tilde μ_target.toMeasure ≤
      ∑ c : ι, (kl_H + pmfShannonH (PMF.ofFintype p_mix hp_mix)) / (p_mix (η_idx c)).toReal ∧
    ∑ j : Fin N_blk,
      (Real.log (Nat.card (gradedSlice V_filt H_tilde j) : ℝ) -
        H[QuotientAddGroup.mk' (V_filt j.succ) ∘ id |
          ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j.castSucc ⊔ V_filt j.succ) ∘ id,
            QuotientAddGroup.mk' (V_filt j.castSucc) ∘ id⟩ ; μ_target.toMeasure]) ≤
      ∑ c : ι, (kl_H + pmfShannonH (PMF.ofFintype p_mix hp_mix)) / (p_mix (η_idx c)).toReal := by
  dsimp only
  let H_tilde : AddSubgroup (TruncModule p m M) :=
    Finset.univ.sup (fun c : ι => (G_raw c).map (proj_c c))
  have hkvm : subgroupKLDeficit id H_tilde μ_target.toMeasure ≤
      ∑ c : ι, (kl_H + pmfShannonH (PMF.ofFintype p_mix hp_mix)) / (p_mix (η_idx c)).toReal := by
    refine backward_pullback_kvm_sum μ_target (fun c : ι => (G_raw c).map (proj_c c))
      kl_H (pmfShannonH (PMF.ofFintype p_mix hp_mix)) (fun c : ι => (p_mix (η_idx c)).toReal) ?_
    intro c
    have hpull := backward_condEntropy_pullback_mixture_proj p_mix hp_mix μ_comp b_mix φ_mix H
      (η_idx c) (hη_pos c) (hφ_inj c) (G_raw c) (hG_raw c) (proj_c c)
    rw [hμ_target c] at hpull
    have hmono :
        (subgroupKLDeficit id H
          (((PMF.ofFintype p_mix hp_mix).bind
            (fun w => (μ_comp w).map (fun y => b_mix w + φ_mix w y))).toMeasure) +
          pmfShannonH (PMF.ofFintype p_mix hp_mix)) / (p_mix (η_idx c)).toReal ≤
        (kl_H + pmfShannonH (PMF.ofFintype p_mix hp_mix)) / (p_mix (η_idx c)).toReal :=
      div_le_div_of_nonneg_right (add_le_add hkl_H le_rfl) (le_of_lt (hη_pos c))
    exact hpull.trans hmono
  exact ⟨hkvm, (graded_slice_kl_sum_le_subgroupKLDeficit hM H_tilde μ_target).trans hkvm⟩

open Classical in
/-- **Theorem 1.5 — Crowning End-to-End Non-Homogeneous Finite-Scale Saturation Assembly**:
Wires all three core non-homogeneous engines end-to-end on `TruncModule p m M`
(matching `paper/main.tex` Theorem 1.5 / Lemma 4.3, prime-field residue case `f_L = 1`):

1. **Engine 1 (Backward Pullback + KVM Monomial Sum + Graded-Filtration KL Decomposition)**:
   Calls `backward_condEntropy_pullback_mixture_proj`, `backward_pullback_kvm_sum`, and
   `theorem1_1_iv_graded_filtration_decomposition` on the finite mixture `μ`, PFR subgroup `H`,
   and finite word/monomial family `ι` to bound the graded-slice KL sum of
   `H_tilde := Finset.univ.sup (fun c => (G_raw c).map (proj_c c))` on `μ_target`.
2. **Engine 2 (Corrected Shifted-Block `𝒪_L`-Line Fill, `j' = j - q₀ + 2`)**:
   Calls `shifted_block_OL_line_fill_corrected` on every interior block `j ∈ S_int` to construct
   a genuine rank-`K` `𝒪_L`-line subgroup `W(j')` at each shifted block `j' = j - q₀ + 2`
   (injective image `J_shift` of `S_int`, preserving density `≥ c_int`).
3. **Engine 3 (`N(K₀)`-Free Direct Block Averaging)**:
   Combines `condEntropy_subgroup_chain_rule`, `block_kl_deficit_mono_subslice`,
   `sup_quotient_card_eq_gradedSlice_card`, `condEntropy_filtration_sum_eq`, and
   `lemmaE_direct_averaging_three_eps` to extract an explicit shifted block `j_star` and
   `𝒪_L`-line subgroup `W_star` satisfying `(m : ℝ) * α ≥ projRate j_star W_star + 1 - 3 * ε`
   with ZERO projective covering loss `N(K₀)`. -/
theorem theorem1_5_nonhom_finite_scale_saturation_assembly
    {p m M K N_blk s₀ S₀ C₀ q₀ : ℕ} [Fact p.Prime]
    [MeasurableSpace (TruncModule p m M)] [DiscreteMeasurableSpace (TruncModule p m M)]
    (hK : 1 ≤ K) (hN_blk : 1 ≤ N_blk) (hM : M = N_blk * K)
    (hs₀ : s₀ < K) (hSC : C₀ ≤ S₀) (hdiv : S₀ - C₀ + s₀ = q₀ * K)
    {V W_mix ι : Type*}
    [AddCommGroup V] [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Fintype W_mix] [DecidableEq W_mix]
    [Fintype ι]
    {V_comp : W_mix → Type*}
    [∀ w, AddCommGroup (V_comp w)] [∀ w, Fintype (V_comp w)] [∀ w, DecidableEq (V_comp w)]
    [∀ w, MeasurableSpace (V_comp w)] [∀ w, DiscreteMeasurableSpace (V_comp w)]
    (p_mix : W_mix → ℝ≥0∞) (hp_mix : ∑ w : W_mix, p_mix w = 1)
    (μ_comp : ∀ w : W_mix, PMF (V_comp w))
    (b_mix : W_mix → V) (φ_mix : ∀ w : W_mix, V_comp w →+ V)
    (H : AddSubgroup V) {kl_H : ℝ}
    (hkl_H : subgroupKLDeficit id H
      (((PMF.ofFintype p_mix hp_mix).bind
        (fun w => (μ_comp w).map (fun y => b_mix w + φ_mix w y))).toMeasure) ≤ kl_H)
    (η_idx : ι → W_mix)
    (hη_pos : ∀ c : ι, 0 < (p_mix (η_idx c)).toReal)
    (hφ_inj : ∀ c : ι, Function.Injective (φ_mix (η_idx c)))
    (G_raw : ∀ c : ι, AddSubgroup (V_comp (η_idx c)))
    (hG_raw : ∀ c : ι, (G_raw c).map (φ_mix (η_idx c)) = H ⊓ (φ_mix (η_idx c)).range)
    (proj_c : ∀ c : ι, V_comp (η_idx c) →+ TruncModule p m M)
    (μ_target : PMF (TruncModule p m M))
    (hμ_target : ∀ c : ι, (μ_comp (η_idx c)).map (proj_c c) = μ_target)
    (S_int : Finset (Fin N_blk)) {c_int : ℝ} (hc_int : 0 < c_int)
    (hS_int_dens : c_int ≤ (S_int.card : ℝ) / (N_blk : ℝ))
    (hS_int_lo : ∀ j ∈ S_int, q₀ ≤ j.val)
    (hS_int_hi : ∀ j ∈ S_int, j.val - q₀ + 2 < N_blk)
    (hwitness : ∀ j ∈ S_int,
      ∃ (r_j : ℕ) (_ : r_j < K) (i₀_j : Fin m) (w₀_j : TruncModule p m M)
        (hd₀ : (j.val * K + r_j) - (S₀ - C₀) < M),
        w₀_j i₀_j ⟨(j.val * K + r_j) - (S₀ - C₀), hd₀⟩ ≠ 0 ∧
        (∀ (i : Fin m) (t : Fin M), t.val < (j.val * K + r_j) - (S₀ - C₀) → w₀_j i t = 0) ∧
        (∀ l : ℕ, l < 3 * K →
          homPow (lambdaShift p m M) l w₀_j ∈
            Finset.univ.sup (fun c : ι => (G_raw c).map (proj_c c))))
    (projRate : Fin N_blk → AddSubgroup (TruncModule p m M) → ℝ)
    (hproj : ∀ (j' : Fin N_blk) (W : AddSubgroup (TruncModule p m M)),
      IsBlockOLLine p m M K N_blk j' W →
      blockFilt p m M K N_blk j'.succ ≤ W →
      W ≤ blockFilt p m M K N_blk j'.castSucc →
      Nat.card (W ⧸ (blockFilt p m M K N_blk j'.succ).addSubgroupOf W) = p ^ K →
      projRate j' W * ((K : ℝ) * Real.log (p : ℝ)) ≤
        H[QuotientAddGroup.mk' W ∘ id |
          QuotientAddGroup.mk' (blockFilt p m M K N_blk j'.castSucc) ∘ id ; μ_target.toMeasure])
    {α epsM epsConv ε : ℝ} (hε : 0 ≤ ε)
    (hμ_upper : H[id ; μ_target.toMeasure] ≤
      ((m : ℝ) * α + epsM) * ((M : ℝ) * Real.log (p : ℝ)))
    (hsuperadd : ∀ j : Fin N_blk,
      ((m : ℝ) * α - epsConv) * ((K : ℝ) * Real.log (p : ℝ)) ≤
        H[QuotientAddGroup.mk' (blockFilt p m M K N_blk j.succ) ∘ id |
          QuotientAddGroup.mk' (blockFilt p m M K N_blk j.castSucc) ∘ id ; μ_target.toMeasure])
    (hkl_budget :
      (∑ c : ι, (kl_H + pmfShannonH (PMF.ofFintype p_mix hp_mix)) / (p_mix (η_idx c)).toReal) /
        ((M : ℝ) * Real.log (p : ℝ)) ≤ c_int * ε)
    (hepsM_le : epsM ≤ c_int * ε)
    (hepsConv_le : epsConv ≤ c_int * ε) :
    ∃ (j_star : Fin N_blk) (W_star : AddSubgroup (TruncModule p m M)),
      (∃ j ∈ S_int, j_star.val = j.val - q₀ + 2) ∧
      IsBlockOLLine p m M K N_blk j_star W_star ∧
      blockFilt p m M K N_blk j_star.succ ≤ W_star ∧
      W_star ≤ blockFilt p m M K N_blk j_star.castSucc ∧
      Nat.card (W_star ⧸ (blockFilt p m M K N_blk j_star.succ).addSubgroupOf W_star) = p ^ K ∧
      (m : ℝ) * α ≥ projRate j_star W_star + 1 - 3 * ε := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set V_filt := blockFilt p m M K N_blk
  set H_tilde : AddSubgroup (TruncModule p m M) :=
    Finset.univ.sup (fun c : ι => (G_raw c).map (proj_c c))
  set Klogp : ℝ := (K : ℝ) * Real.log (p : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hN_pos : (0 : ℝ) < (N_blk : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN_blk)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hKlogp_pos : 0 < Klogp := mul_pos hK_pos hlogp_pos
  have hM_real : (M : ℝ) = (N_blk : ℝ) * (K : ℝ) := by exact_mod_cast hM
  have hMlogp_eq : (M : ℝ) * Real.log (p : ℝ) = (N_blk : ℝ) * Klogp := by
    dsimp [Klogp]
    rw [hM_real]
    ring
  have hMlogp_pos : 0 < (M : ℝ) * Real.log (p : ℝ) := by
    rw [hMlogp_eq]
    exact mul_pos hN_pos hKlogp_pos
  -- Engine 1: Backward Conditional-Entropy Pullback + KVM Monomial Sum + Graded-Filtration KL Sum
  have hkl_sum :=
    (backward_pullback_kvm_graded_kl_sum hM p_mix hp_mix μ_comp b_mix φ_mix
      H hkl_H η_idx hη_pos hφ_inj G_raw hG_raw proj_c μ_target hμ_target).2
  -- Engine 2: Corrected Shifted-Block `𝒪_L`-Line Fill on `J_shift = { j - q₀ + 2 | j ∈ S_int }`
  let J_shift : Finset ℕ := S_int.image (fun j : Fin N_blk => j.val - q₀ + 2)
  have hJ_sub : J_shift ⊆ Finset.range N_blk := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hS_int_hi j hj)
  have hJ_card : J_shift.card = S_int.card := by
    refine Finset.card_image_of_injOn ?_
    intro j₁ hj₁ j₂ hj₂ hEq
    dsimp only at hEq
    have h1 : q₀ ≤ j₁.val := hS_int_lo j₁ hj₁
    have h2 : q₀ ≤ j₂.val := hS_int_lo j₂ hj₂
    exact Fin.ext (by omega)
  have hJ_dens : c_int ≤ (J_shift.card : ℝ) / (N_blk : ℝ) := by
    rw [hJ_card]
    exact hS_int_dens
  have hex_W : ∀ k (hk : k ∈ J_shift),
      let j' : Fin N_blk := ⟨k, Finset.mem_range.mp (hJ_sub hk)⟩
      ∃ W : AddSubgroup (TruncModule p m M),
        IsBlockOLLine p m M K N_blk j' W ∧
        V_filt j'.succ ≤ W ∧
        W ≤ filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ ∧
        Nat.card (W ⧸ (V_filt j'.succ).addSubgroupOf W) = p ^ K := by
    intro k hk
    dsimp only
    obtain ⟨j, hjS, hjk⟩ := Finset.mem_image.mp hk
    obtain ⟨r_j, hr_j, i₀_j, w₀_j, hd₀, hw₀_ne, hw₀_zero, hshifts⟩ := hwitness j hjS
    have hj_lo : q₀ ≤ j.val := hS_int_lo j hjS
    have hj_hi : j.val - q₀ + 2 < N_blk := hS_int_hi j hjS
    obtain ⟨W, hW_line, hW_lo, hW_hi, hW_card, _⟩ :=
      shifted_block_OL_line_fill_corrected hM hK hr_j hs₀ hSC hdiv hj_lo hj_hi
        H_tilde w₀_j i₀_j hd₀ hw₀_ne hw₀_zero hshifts
    have hj'_eq : (⟨j.val - q₀ + 2, hj_hi⟩ : Fin N_blk) =
        ⟨k, Finset.mem_range.mp (hJ_sub hk)⟩ := Fin.ext hjk
    rw [← hj'_eq]
    exact ⟨W, hW_line, hW_lo, hW_hi, hW_card⟩
  let W_of : ℕ → AddSubgroup (TruncModule p m M) := fun k =>
    if hk : k ∈ J_shift then Classical.choose (hex_W k hk) else ⊥
  have hW_spec : ∀ k (hk : k ∈ J_shift),
      let j' : Fin N_blk := ⟨k, Finset.mem_range.mp (hJ_sub hk)⟩
      IsBlockOLLine p m M K N_blk j' (W_of k) ∧
      V_filt j'.succ ≤ W_of k ∧
      W_of k ≤ filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ ∧
      Nat.card (W_of k ⧸ (V_filt j'.succ).addSubgroupOf (W_of k)) = p ^ K := by
    intro k hk
    have hWeq : W_of k = Classical.choose (hex_W k hk) := by simp [W_of, hk]
    dsimp only
    rw [hWeq]
    exact Classical.choose_spec (hex_W k hk)
  -- Engine 3: `N(K₀)`-Free Direct Block Averaging via `lemmaE_direct_averaging_three_eps`
  let H_blk : Fin N_blk → ℝ := fun j =>
    H[QuotientAddGroup.mk' (V_filt j.succ) ∘ id |
      QuotientAddGroup.mk' (V_filt j.castSucc) ∘ id ; μ_target.toMeasure]
  let kl_blk : Fin N_blk → ℝ := fun j =>
    Real.log (Nat.card (gradedSlice V_filt H_tilde j) : ℝ) -
      H[QuotientAddGroup.mk' (V_filt j.succ) ∘ id |
        ⟨QuotientAddGroup.mk' (filtInter V_filt H_tilde j.castSucc ⊔ V_filt j.succ) ∘ id,
          QuotientAddGroup.mk' (V_filt j.castSucc) ∘ id⟩ ; μ_target.toMeasure]
  let b_nat : ℕ → ℝ := fun k =>
    if hk : k < N_blk then H_blk ⟨k, hk⟩ / Klogp else 0
  let kl_nat : ℕ → ℝ := fun k =>
    if hk : k < N_blk then kl_blk ⟨k, hk⟩ / Klogp else 0
  let projRate_nat : ℕ → ℝ := fun k =>
    if hk : k < N_blk then projRate ⟨k, hk⟩ (W_of k) else 0
  have hsum_b : ∑ k ∈ Finset.range N_blk, b_nat k = H[id ; μ_target.toMeasure] / Klogp := by
    have hfin : ∑ k ∈ Finset.range N_blk, b_nat k = ∑ j : Fin N_blk, H_blk j / Klogp := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [b_nat, j.isLt]
    rw [hfin, ← Finset.sum_div]
    congr 1
    exact condEntropy_filtration_sum_eq V_filt (blockFilt_zero p m M K N_blk)
      (blockFilt_last p m M K N_blk hM) (blockFilt_antitone p m M K N_blk) measurable_id
  have havg : (∑ k ∈ Finset.range N_blk, b_nat k) / (N_blk : ℝ) ≤ (m : ℝ) * α + epsM := by
    rw [hsum_b, div_div, mul_comm Klogp (N_blk : ℝ), ← hMlogp_eq, div_le_iff₀ hMlogp_pos]
    exact hμ_upper
  have hcompl : ∀ k ∈ Finset.range N_blk \ J_shift, (m : ℝ) * α - epsConv ≤ b_nat k := by
    intro k hk
    have hk_lt : k < N_blk := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
    simp only [b_nat, hk_lt, ↓reduceDIte]
    exact (le_div_iff₀ hKlogp_pos).mpr (hsuperadd ⟨k, hk_lt⟩)
  have hgood : ∀ k ∈ J_shift, projRate_nat k + 1 - kl_nat k ≤ b_nat k := by
    intro k hk
    have hk_lt : k < N_blk := Finset.mem_range.mp (hJ_sub hk)
    let j' : Fin N_blk := ⟨k, hk_lt⟩
    obtain ⟨hW_line, hW_lo, hW_hi, hW_card⟩ := hW_spec k hk
    have hG_le : filtInter V_filt H_tilde j'.castSucc ⊔ V_filt j'.succ ≤ V_filt j'.castSucc :=
      sup_le inf_le_right (blockFilt_antitone p m M K N_blk (Fin.castSucc_le_succ j'))
    have hW_le_curr : W_of k ≤ V_filt j'.castSucc := hW_hi.trans hG_le
    have hproj_k := hproj j' (W_of k) hW_line hW_lo hW_le_curr hW_card
    have hchain_k := condEntropy_subgroup_chain_rule (μ := μ_target.toMeasure)
      (V_curr := V_filt j'.castSucc) hW_lo measurable_id
    have hmono_k := block_kl_deficit_mono_subslice (μ := μ_target.toMeasure)
      hW_lo hW_hi hG_le measurable_id
    rw [hW_card, Nat.cast_pow, Real.log_pow,
      sup_quotient_card_eq_gradedSlice_card V_filt H_tilde j'] at hmono_k
    have hmul_le : (projRate j' (W_of k) + 1) * Klogp - kl_blk j' ≤ H_blk j' := by
      dsimp only [H_blk, kl_blk, Klogp]
      linarith only [hproj_k, hchain_k, hmono_k]
    simp only [projRate_nat, kl_nat, b_nat, hk_lt, ↓reduceDIte]
    have hdiv_le : ((projRate j' (W_of k) + 1) * Klogp - kl_blk j') / Klogp ≤
        H_blk j' / Klogp :=
      div_le_div_of_nonneg_right hmul_le hKlogp_pos.le
    have hrew : ((projRate j' (W_of k) + 1) * Klogp - kl_blk j') / Klogp =
        projRate j' (W_of k) + 1 - kl_blk j' / Klogp := by
      rw [sub_div, mul_div_cancel_right₀ _ hKlogp_pos.ne']
    rwa [hrew] at hdiv_le
  have hkl_nonneg : ∀ k ∈ Finset.range N_blk, 0 ≤ kl_nat k := by
    intro k hk
    have hk_lt : k < N_blk := Finset.mem_range.mp hk
    simp only [kl_nat, hk_lt, ↓reduceDIte]
    exact div_nonneg
      (sub_nonneg.mpr (gradedSlice_condEntropy_le_log_card V_filt H_tilde ⟨k, hk_lt⟩ measurable_id))
      hKlogp_pos.le
  have hkl :
      (∑ k ∈ J_shift, kl_nat k) / (N_blk : ℝ) ≤
        (∑ c : ι, (kl_H + pmfShannonH (PMF.ofFintype p_mix hp_mix)) / (p_mix (η_idx c)).toReal) /
          ((M : ℝ) * Real.log (p : ℝ)) := by
    have hsub : ∑ k ∈ J_shift, kl_nat k ≤ ∑ k ∈ Finset.range N_blk, kl_nat k :=
      Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun k hk _ => hkl_nonneg k hk
    have hsum_kl : ∑ k ∈ Finset.range N_blk, kl_nat k = (∑ j : Fin N_blk, kl_blk j) / Klogp := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [kl_nat, j.isLt]
    calc
      (∑ k ∈ J_shift, kl_nat k) / (N_blk : ℝ)
          ≤ (∑ k ∈ Finset.range N_blk, kl_nat k) / (N_blk : ℝ) :=
            div_le_div_of_nonneg_right hsub hN_pos.le
      _ = (∑ j : Fin N_blk, kl_blk j) / ((M : ℝ) * Real.log (p : ℝ)) := by
            rw [hsum_kl, div_div, mul_comm Klogp (N_blk : ℝ), ← hMlogp_eq]
      _ ≤ (∑ c : ι, (kl_H + pmfShannonH (PMF.ofFintype p_mix hp_mix)) / (p_mix (η_idx c)).toReal) /
            ((M : ℝ) * Real.log (p : ℝ)) :=
            div_le_div_of_nonneg_right hkl_sum hMlogp_pos.le
  obtain ⟨k_star, hk_star_mem, hmα⟩ :=
    lemmaE_direct_averaging_three_eps hN_blk hJ_sub hc_int hε hJ_dens
      havg hcompl hgood hkl hepsM_le hepsConv_le hkl_budget
  have hk_star_lt : k_star < N_blk := Finset.mem_range.mp (hJ_sub hk_star_mem)
  let j_star : Fin N_blk := ⟨k_star, hk_star_lt⟩
  obtain ⟨j₀, hj₀S, hj₀_eq⟩ := Finset.mem_image.mp hk_star_mem
  obtain ⟨hW_line, hW_lo, hW_hi, hW_card⟩ := hW_spec k_star hk_star_mem
  have hG_le : filtInter V_filt H_tilde j_star.castSucc ⊔ V_filt j_star.succ ≤ V_filt j_star.castSucc :=
    sup_le inf_le_right (blockFilt_antitone p m M K N_blk (Fin.castSucc_le_succ j_star))
  have hW_le_curr : W_of k_star ≤ V_filt j_star.castSucc := hW_hi.trans hG_le
  simp only [projRate_nat, hk_star_lt, ↓reduceDIte] at hmα
  exact ⟨j_star, W_of k_star, ⟨j₀, hj₀S, hj₀_eq.symm⟩, hW_line, hW_lo, hW_le_curr, hW_card, hmα⟩

end NonHomogeneousSaturationAssembly

end CharpEntropyInverse
