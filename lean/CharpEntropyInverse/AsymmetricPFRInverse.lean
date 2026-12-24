module

public import PFR.TorsionEndgame
public import PFR.EntropyPFR
public import PFR.MoreRuzsaDist

/-!
# Asymmetric Entropic PFR Inverse Theorem (Theorem 1.1(i)-(iii))

Unconditional formalization of Theorem 1.1(i)-(iii) directly on `teorth/pfr`:
- `kvm_submodularity_finset` & `kvm_submodularity_iter` (Helper 1)
- `doubling_telescope_exists` (Helper 2)
- `rdist_self_le_two_rdist_neg` & `rdist_neg_eq_entropy_add_sub` (Helper 3)
- `entropy_add_uniform_eq`, `entropy_add_uniform_sub_eq_condEntropy`, &
  `entropy_add_uniform_sub_eq_kl` (Helper 4)
- `quotient_entropy_le_two_rdist_uniform` & `abs_entropy_sub_log_card_le_two_rdist_uniform` (Helper 5)
- `entropy_add_uniform_le_of_sum` (Helper 6)
- `theorem1_1_asymmetric_entropic_pfr_all_primes` using `dist_of_X_U_H_le` (`C_p = 64 p^3`) for all `p ≥ 2`
- `theorem1_1_asymmetric_entropic_pfr_char2` using `entropic_PFR_conjecture` (`C_2 = 6`) for `p = 2`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Pointwise

namespace CharpEntropyInverse

universe uΩ uG

/-- Discrete Kullback-Leibler divergence `KL[X ; μ # Y ; μ']`. -/
noncomputable def klDiv {Ω Ω' G : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace G] (X : Ω → G) (Y : Ω' → G) (μ : Measure Ω := by volume_tac)
    (μ' : Measure Ω' := by volume_tac) : ℝ :=
  ∑' x, (μ.map X).real {x} * log ((μ.map X).real {x} / ((μ'.map Y).real {x}))

section Helpers123

/-- **Helper 1a (KVM submodularity on an arbitrary finset of i.i.d. summands)**:
For jointly independent `X = Z i₀` and `{Z i}_{i ∈ s}` (`i₀ ∉ s`) where each `Z i` (`i ∈ s`)
has the same distribution as `Y₀` and `X` has the same distribution as `X₀` (with `X₀, Y₀`
independent), `H[Z i₀ + ∑ i ∈ s, Z i] - H[Z i₀] ≤ s.card * (H[X₀ + Y₀] - H[X₀])`. -/
lemma kvm_submodularity_finset {I Ω Ω₀ G : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {μ : Measure Ω} {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    [AddCommGroup G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {i₀ : I} {s : Finset I} (hs : i₀ ∉ s)
    {Z : I → Ω → G} {X₀ Y₀ : Ω₀ → G}
    [∀ i, FiniteRange (Z i)] [FiniteRange X₀] [FiniteRange Y₀]
    (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z μ) (hind₀ : IndepFun X₀ Y₀ μ₀)
    (hidX : IdentDistrib (Z i₀) X₀ μ μ₀)
    (hidY : ∀ i ∈ s, IdentDistrib (Z i) Y₀ μ μ₀) :
    H[Z i₀ + ∑ i ∈ s, Z i ; μ] - H[Z i₀ ; μ] ≤ (s.card : ℝ) * (H[X₀ + Y₀ ; μ₀] - H[X₀ ; μ₀]) := by
  have hkvm := kvm_ineq_I hs hZ hind
  have hterm : ∀ i ∈ s, H[Z i₀ + Z i ; μ] - H[Z i₀ ; μ] = H[X₀ + Y₀ ; μ₀] - H[X₀ ; μ₀] := by
    intro i hi
    have hne : i₀ ≠ i := fun h ↦ hs (h ▸ hi)
    have hind_i : IndepFun (Z i₀) (Z i) μ := hind.indepFun hne
    have hsum_id : IdentDistrib (Z i₀ + Z i) (X₀ + Y₀) μ μ₀ :=
      hidX.add (hidY i hi) hind_i hind₀
    rw [hsum_id.entropy_congr, hidX.entropy_congr]
  calc
    H[Z i₀ + ∑ i ∈ s, Z i ; μ] - H[Z i₀ ; μ]
      ≤ ∑ i ∈ s, (H[Z i₀ + Z i ; μ] - H[Z i₀ ; μ]) := hkvm
    _ = ∑ _i ∈ s, (H[X₀ + Y₀ ; μ₀] - H[X₀ ; μ₀]) := Finset.sum_congr rfl hterm
    _ = (s.card : ℝ) * (H[X₀ + Y₀ ; μ₀] - H[X₀ ; μ₀]) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Helper 1b (KVM submodularity iterated over `k` i.i.d. summands)**:
For jointly independent `X` and `Y : Fin k → Ω → G` with `Y i ∼ Y₀` and `X ∼ X₀` (`X₀ ⟂ Y₀`),
`H[X + ∑ i : Fin k, Y i] - H[X] ≤ k * (H[X₀ + Y₀] - H[X₀])`. -/
lemma kvm_submodularity_iter {Ω Ω₀ G : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {μ : Measure Ω} {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    [AddCommGroup G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {k : ℕ} {X : Ω → G} {Y : Fin k → Ω → G} {X₀ Y₀ : Ω₀ → G}
    [FiniteRange X] [∀ i, FiniteRange (Y i)] [FiniteRange X₀] [FiniteRange Y₀]
    (hX : Measurable X) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (Option.elim' X Y) μ) (hind₀ : IndepFun X₀ Y₀ μ₀)
    (hidX : IdentDistrib X X₀ μ μ₀) (hidY : ∀ i, IdentDistrib (Y i) Y₀ μ μ₀) :
    H[X + ∑ i : Fin k, Y i ; μ] - H[X ; μ] ≤ (k : ℝ) * (H[X₀ + Y₀ ; μ₀] - H[X₀ ; μ₀]) := by
  let Z : Option (Fin k) → Ω → G := Option.elim' X Y
  have hZ_fin : ∀ i, FiniteRange (Z i) := fun i ↦ by cases i <;> dsimp [Z] <;> infer_instance
  have hZ : ∀ i, Measurable (Z i) := fun i ↦ by
    cases i with
    | none => exact hX
    | some j => exact hY j
  let s : Finset (Option (Fin k)) := Finset.univ.map ⟨Option.some, Option.some_injective _⟩
  have hs : (none : Option (Fin k)) ∉ s := by simp [s]
  have hsum : ∑ i ∈ s, Z i = ∑ i : Fin k, Y i := by
    simp [s, Z]
  have hcard : s.card = k := by simp [s]
  have hbound := kvm_submodularity_finset (Z := Z) hs hZ hind hind₀ hidX
    (by
      intro i hi
      simp only [s, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hi
      obtain ⟨j, rfl⟩ := hi
      exact hidY j)
  simpa [Z, hsum, hcard] using hbound

/-- **Helper 2 (Dyadic doubling telescope)**: If a real sequence `h : ℕ → ℝ` satisfies
`h R - h 0 ≤ M` for `R ≥ 1`, then there exists `r < R` with `h (r + 1) - h r ≤ M / R`. -/
lemma doubling_telescope_exists {h : ℕ → ℝ} {R : ℕ} {M : ℝ} (hR : 1 ≤ R)
    (hdiff : h R - h 0 ≤ M) :
    ∃ r < R, h (r + 1) - h r ≤ M / R := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  by_contra! hlt
  have hsum_gt : ∑ r ∈ Finset.range R, (M / R) < ∑ r ∈ Finset.range R, (h (r + 1) - h r) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
    intro r hr
    exact hlt r (Finset.mem_range.mp hr)
  rw [Finset.sum_range_sub h R, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ M hR_pos.ne'] at hsum_gt
  linarith

/-- **Helper 3**: Self Ruzsa distance is bounded by twice the distance to the negation:
`d[Z # Z] ≤ 2 * d[Z # -Z]`. -/
lemma rdist_self_le_two_rdist_neg {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [AddCommGroup G] [Countable G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {Z : Ω → G} [FiniteRange Z] (hZ : Measurable Z) :
    d[Z ; μ # Z ; μ] ≤ 2 * d[Z ; μ # -Z ; μ] := by
  have htri : d[Z ; μ # Z ; μ] ≤ d[Z ; μ # -Z ; μ] + d[-Z ; μ # Z ; μ] :=
    rdist_triangle hZ hZ.neg hZ
  have hsym : d[-Z ; μ # Z ; μ] = d[Z ; μ # -Z ; μ] := rdist_symm
  linarith

/-- For independent identically distributed `Z, Z'`, `d[Z # -Z] = H[Z + Z'] - H[Z]`. -/
lemma rdist_neg_eq_entropy_add_sub {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [AddCommGroup G] [Countable G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {Z Z' : Ω → G} [FiniteRange Z] [FiniteRange Z']
    (hZ : Measurable Z) (hZ' : Measurable Z') (hind : IndepFun Z Z' μ)
    (hid : IdentDistrib Z Z' μ μ) :
    d[Z ; μ # -Z ; μ] = H[Z + Z' ; μ] - H[Z ; μ] := by
  have hid_neg : IdentDistrib (-Z) (-Z') μ μ := hid.comp measurable_neg
  have hind_neg : IndepFun Z (-Z') μ := hind.comp measurable_id measurable_neg
  rw [IdentDistrib.rdist_congr_right hZ.aemeasurable hid_neg,
    hind_neg.rdist_eq hZ hZ'.neg, sub_neg_eq_add, entropy_neg hZ', ← hid.entropy_congr]
  ring

end Helpers123

section Helpers456

/-- Negation preserves uniformity on an additive subgroup. -/
lemma isUniform_neg_subgroup {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup G] {H : AddSubgroup G} {U : Ω → G}
    (hU : IsUniform (H : Set G) U μ) : IsUniform (H : Set G) (-U) μ where
  eq_of_mem x hx y hy := by
    have hpre : ∀ z : G, (-U) ⁻¹' {z} = U ⁻¹' {-z} := fun z ↦ by
      ext ω; simp only [Set.mem_preimage, Pi.neg_apply, Set.mem_singleton_iff, neg_eq_iff_eq_neg]
    rw [hpre x, hpre y]
    exact hU.eq_of_mem (H.neg_mem hx) (H.neg_mem hy)
  measure_preimage_compl := by
    have hpre : (-U) ⁻¹' (H : Set G)ᶜ = U ⁻¹' (H : Set G)ᶜ := by
      ext ω; simp
    rw [hpre]
    exact hU.measure_preimage_compl

/-- Exact convolution formula for `X + U_H` when `X` and `U_H` are independent and `U_H` is uniform
on a finite subgroup `H ≤ G`: for every `x : G`,
`ℙ(X + U_H = x) = ℙ(π_H(X) = π_H(x)) / |H|`. -/
lemma real_map_add_uniform_singleton {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [AddCommGroup G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {H : AddSubgroup G} {X U : Ω → G}
    (hX : Measurable X) (hU : Measurable U) (hind : IndepFun X U μ)
    (hUnif : IsUniform (H : Set G) U μ) (x : G) :
    (μ.map (X + U)).real {x} =
      (μ.map ((QuotientAddGroup.mk' H) ∘ X)).real {QuotientAddGroup.mk' H x} / (Nat.card H : ℝ) := by
  classical
  cases nonempty_fintype G
  let q := QuotientAddGroup.mk' H
  have hpre : (X + U) ⁻¹' {x} = ⋃ h : G, X ⁻¹' {x - h} ∩ U ⁻¹' {h} := by
    ext ω
    simp only [Set.mem_preimage, Pi.add_apply, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_inter_iff]
    constructor
    · intro hω
      exact ⟨U ω, by rw [← hω, add_sub_cancel_right], rfl⟩
    · rintro ⟨h, h1, h2⟩
      rw [h1, h2, sub_add_cancel]
  have hdisj : Pairwise (Function.onFun Disjoint fun h : G ↦ X ⁻¹' {x - h} ∩ U ⁻¹' {h}) := by
    intro h₁ h₂ hne
    refine Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ hne ?_
    exact hω₁.2.symm.trans hω₂.2
  have hmeas : μ ((X + U) ⁻¹' {x}) = ∑ h : G, μ (X ⁻¹' {x - h}) * μ (U ⁻¹' {h}) := by
    rw [hpre, measure_iUnion hdisj (fun h ↦ (hX (.singleton _)).inter (hU (.singleton _))),
      tsum_fintype]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    exact hind.measure_inter_preimage_eq_mul {x - h} {h} (.singleton _) (.singleton _)
  have hreal : (μ.map (X + U)).real {x} =
      ∑ h : G, μ.real (X ⁻¹' {x - h}) * μ.real (U ⁻¹' {h}) := by
    rw [map_measureReal_apply (hX.add hU) (.singleton x), measureReal_def, hmeas,
      ENNReal.toReal_sum (fun _ _ ↦ by finiteness)]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
  let Hf : Finset G := (H : Set G).toFinite.toFinset
  have hHf_coe : (Hf : Set G) = (H : Set G) := (Set.toFinite _).coe_toFinset
  have hHf_card : (Hf.card : ℝ) = (Nat.card H : ℝ) := by
    have : Hf.card = Nat.card H := by
      rw [← Set.ncard_coe_finset, hHf_coe, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
    exact_mod_cast this
  have hUnif_f : IsUniform Hf U μ := by simpa [hHf_coe] using hUnif
  have hsum_H : (μ.map (X + U)).real {x} =
      (∑ h ∈ Hf, μ.real (X ⁻¹' {x - h})) / (Nat.card H : ℝ) := by
    rw [hreal, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ Hf)]
    · refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [hUnif_f.measureReal_preimage_of_mem hU hh, one_div, hHf_card]
    · intro h _ hh
      have hnot : h ∉ (H : Set G) := by simpa [Hf] using hh
      rw [hUnif.measureReal_preimage_of_nmem hnot, mul_zero]
  rw [hsum_H]
  congr 1
  let F : Finset G := Finset.univ.filter (fun y : G ↦ q y = q x)
  have hbij : ∑ h ∈ Hf, μ.real (X ⁻¹' {x - h}) = ∑ y ∈ F, μ.real (X ⁻¹' {y}) := by
    refine Finset.sum_bij (fun h _ ↦ x - h) ?_ ?_ ?_ ?_
    · intro h hh
      have hhH : h ∈ H := by simpa [Hf] using hh
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, q, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq]
      have : -(x - h) + x = h := by abel
      rwa [this]
    · intro h₁ _ h₂ _ hEq
      exact sub_right_injective hEq
    · intro y hy
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, q, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq] at hy
      refine ⟨x - y, ?_, by abel⟩
      have hxy : x - y ∈ H := by
        have : x - y = -y + x := by abel
        rwa [this]
      simpa [Hf] using hxy
    · intro _ _; rfl
  rw [hbij]
  have hpre_q : (q ∘ X) ⁻¹' {q x} = ⋃ y ∈ F, X ⁻¹' {y} := by
    ext ω
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Set.mem_iUnion,
      exists_prop, F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨X ω, h, rfl⟩, fun ⟨_, h1, h2⟩ ↦ h2 ▸ h1⟩
  have hq_meas : Measurable (q ∘ X) := .comp .of_discrete hX
  have hdisjF : Set.PairwiseDisjoint (F : Set G) (fun y ↦ X ⁻¹' {y}) := by
    intro y₁ _ y₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [map_measureReal_apply hq_meas (.singleton _), measureReal_def, hpre_q,
    measure_biUnion_finset hdisjF (fun y _ ↦ hX (.singleton y)),
    ENNReal.toReal_sum (fun _ _ ↦ by finiteness)]
  rfl

/-- **Helper 4a**: For independent `X` and `U_H` (uniform on a finite subgroup `H ≤ G`),
`H[X + U_H] = H[π_H ∘ X] + log |H|`. -/
lemma entropy_add_uniform_eq {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [AddCommGroup G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {H : AddSubgroup G} {X U : Ω → G}
    (hX : Measurable X) (hU : Measurable U) (hind : IndepFun X U μ)
    (hUnif : IsUniform (H : Set G) U μ) :
    H[X + U ; μ] = H[(QuotientAddGroup.mk' H) ∘ X ; μ] + log (Nat.card H) := by
  classical
  cases nonempty_fintype G
  let q := QuotientAddGroup.mk' H
  let : Fintype (G ⧸ H) := Quotient.fintype _
  have : MeasurableSingletonClass (G ⧸ H) :=
    ⟨fun _ ↦ measurableSet_quotient.mpr .of_discrete⟩
  have hH_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hH_ne : (Nat.card H : ℝ) ≠ 0 := hH_pos.ne'
  rw [entropy_eq_sum, entropy_eq_sum, tsum_fintype, tsum_fintype]
  have hfib : ∑ x : G, negMulLog ((μ.map (X + U)).real {x}) =
      ∑ c : G ⧸ H, ∑ x ∈ Finset.univ.filter (fun g : G ↦ q g = c),
        negMulLog ((μ.map (X + U)).real {x}) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hfib]
  have hcoset_card : ∀ c : G ⧸ H,
      ((Finset.univ.filter (fun g : G ↦ q g = c)).card : ℝ) = (Nat.card H : ℝ) := by
    intro c
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk'_surjective H c
    let Hf : Finset G := (H : Set G).toFinite.toFinset
    have hcard_eq : (Finset.univ.filter (fun g : G ↦ q g = q x₀)).card = Hf.card := by
      refine Finset.card_bij (fun g _ ↦ g - x₀) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq] at hg
        have hmem : g - x₀ ∈ H := by
          have : g - x₀ = -(-g + x₀) := by abel
          rw [this]
          exact H.neg_mem hg
        simpa [Hf] using hmem
      · intro g₁ _ g₂ _ hEq
        exact sub_left_injective hEq
      · intro h hh
        have hhH : h ∈ H := by simpa [Hf] using hh
        refine ⟨h + x₀, ?_, add_sub_cancel_right h x₀⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq]
        have : -(h + x₀) + x₀ = -h := by abel
        rw [this]
        exact H.neg_mem hhH
    rw [hcard_eq]
    have hHf_coe : (Hf : Set G) = (H : Set G) := (Set.toFinite _).coe_toFinset
    have : Hf.card = Nat.card H := by
      rw [← Set.ncard_coe_finset, hHf_coe, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
    exact_mod_cast this
  have hinner : ∀ c : G ⧸ H,
      ∑ x ∈ Finset.univ.filter (fun g : G ↦ q g = c), negMulLog ((μ.map (X + U)).real {x}) =
        negMulLog ((μ.map (q ∘ X)).real {c}) + (μ.map (q ∘ X)).real {c} * log (Nat.card H) := by
    intro c
    have hconst : ∀ x ∈ Finset.univ.filter (fun g : G ↦ q g = c),
        negMulLog ((μ.map (X + U)).real {x}) =
          negMulLog ((μ.map (q ∘ X)).real {c} / (Nat.card H : ℝ)) := by
      intro x hx
      have hqx : q x = c := (Finset.mem_filter.mp hx).2
      rw [real_map_add_uniform_singleton hX hU hind hUnif x, hqx]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcoset_card c]
    set p := (μ.map (q ∘ X)).real {c}
    rcases eq_or_ne p 0 with hp | hp
    · simp [hp, negMulLog]
    · simp only [negMulLog]
      rw [Real.log_div hp hH_ne]
      field_simp [hH_ne]
      ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum_one : ∑ c : G ⧸ H, (μ.map (q ∘ X)).real {c} = 1 := by
    have hq_meas : Measurable (q ∘ X) := .comp .of_discrete hX
    have : IsProbabilityMeasure (μ.map (q ∘ X)) :=
      ⟨by simp [Measure.map_apply hq_meas MeasurableSet.univ]⟩
    simp
  rw [hsum_one, one_mul]

/-- **Helper 4b**: `H[X + U_H] - H[X] = log |H| - H[X | π_H ∘ X]`. -/
lemma entropy_add_uniform_sub_eq_condEntropy {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [AddCommGroup G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {H : AddSubgroup G} {X U : Ω → G}
    (hX : Measurable X) (hU : Measurable U) (hind : IndepFun X U μ)
    (hUnif : IsUniform (H : Set G) U μ) :
    H[X + U ; μ] - H[X ; μ] = log (Nat.card H) - H[X | (QuotientAddGroup.mk' H) ∘ X ; μ] := by
  have : MeasurableSingletonClass (G ⧸ H) :=
    ⟨fun _ ↦ measurableSet_quotient.mpr .of_discrete⟩
  have hcond : H[X | (QuotientAddGroup.mk' H) ∘ X ; μ] =
      H[X ; μ] - H[(QuotientAddGroup.mk' H) ∘ X ; μ] :=
    condEntropy_comp_self hX .of_discrete
  rw [entropy_add_uniform_eq hX hU hind hUnif, hcond]
  ring

/-- **Helper 4c**: `H[X + U_H] - H[X] = klDiv X (X + U_H) μ μ`. -/
lemma entropy_add_uniform_sub_eq_kl {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [AddCommGroup G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {H : AddSubgroup G} {X U : Ω → G}
    (hX : Measurable X) (hU : Measurable U) (hind : IndepFun X U μ)
    (hUnif : IsUniform (H : Set G) U μ) :
    H[X + U ; μ] - H[X ; μ] = klDiv X (X + U) μ μ := by
  classical
  cases nonempty_fintype G
  let q := QuotientAddGroup.mk' H
  let : Fintype (G ⧸ H) := Quotient.fintype _
  have : MeasurableSingletonClass (G ⧸ H) :=
    ⟨fun _ ↦ measurableSet_quotient.mpr .of_discrete⟩
  have hH_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hH_ne : (Nat.card H : ℝ) ≠ 0 := hH_pos.ne'
  rw [entropy_add_uniform_eq hX hU hind hUnif, klDiv, tsum_fintype]
  have hterm : ∀ x : G,
      (μ.map X).real {x} * log ((μ.map X).real {x} / (μ.map (X + U)).real {x}) =
        -negMulLog ((μ.map X).real {x})
          - (μ.map X).real {x} * log ((μ.map (q ∘ X)).real {q x})
          + (μ.map X).real {x} * log (Nat.card H) := by
    intro x
    set px := (μ.map X).real {x}
    set pc := (μ.map (q ∘ X)).real {q x}
    rcases eq_or_ne px 0 with hpx | hpx
    · simp [hpx, negMulLog]
    · have hpc_ge : px ≤ pc := by
        dsimp only [px, pc]
        have hq_meas : Measurable (q ∘ X) := .comp .of_discrete hX
        rw [map_measureReal_apply hX (.singleton x), map_measureReal_apply hq_meas (.singleton (q x))]
        apply measureReal_mono
        · intro ω hω
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
          simp [hω]
        · exact measure_ne_top _ _
      have hpx_pos : 0 < px := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx)
      have hpc_ne : pc ≠ 0 := (lt_of_lt_of_le hpx_pos hpc_ge).ne'
      have hq_eq : (μ.map (X + U)).real {x} = pc / (Nat.card H : ℝ) :=
        real_map_add_uniform_singleton hX hU hind hUnif x
      have hq_ne : (μ.map (X + U)).real {x} ≠ 0 := by
        rw [hq_eq]; exact div_ne_zero hpc_ne hH_ne
      rw [Real.log_div hpx hq_ne, hq_eq, Real.log_div hpc_ne hH_ne]
      simp only [negMulLog]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul]
  have hsumX : ∑ x : G, (μ.map X).real {x} = 1 := by
    have : IsProbabilityMeasure (μ.map X) := ⟨by simp [Measure.map_apply hX MeasurableSet.univ]⟩
    simp
  have hentX : ∑ x : G, negMulLog ((μ.map X).real {x}) = H[X ; μ] := by
    rw [entropy_eq_sum, tsum_fintype]
  have hfib : ∑ x : G, (μ.map X).real {x} * log ((μ.map (q ∘ X)).real {q x}) =
      -H[q ∘ X ; μ] := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : G ↦ q x) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hinner : ∀ c : G ⧸ H,
        ∑ x ∈ Finset.univ.filter (fun g : G ↦ q g = c),
          (μ.map X).real {x} * log ((μ.map (q ∘ X)).real {q x}) =
            -negMulLog ((μ.map (q ∘ X)).real {c}) := by
      intro c
      have hcongr : ∀ x ∈ Finset.univ.filter (fun g : G ↦ q g = c),
          (μ.map X).real {x} * log ((μ.map (q ∘ X)).real {q x}) =
            (μ.map X).real {x} * log ((μ.map (q ∘ X)).real {c}) := by
        intro x hx; rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
      have hsum_c : ∑ x ∈ Finset.univ.filter (fun g : G ↦ q g = c), (μ.map X).real {x} =
          (μ.map (q ∘ X)).real {c} := by
        have hq_meas : Measurable (q ∘ X) := .comp .of_discrete hX
        let F : Finset G := Finset.univ.filter (fun g : G ↦ q g = c)
        have hpre : (q ∘ X) ⁻¹' {c} = ⋃ y ∈ F, X ⁻¹' {y} := by
          ext ω
          simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Set.mem_iUnion,
            exists_prop, F, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨X ω, h, rfl⟩, fun ⟨_, h1, h2⟩ ↦ h2 ▸ h1⟩
        have hdisj : Set.PairwiseDisjoint (F : Set G) (fun y ↦ X ⁻¹' {y}) := by
          intro y₁ _ y₂ _ hne
          exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
        rw [map_measureReal_apply hq_meas (.singleton c), measureReal_def, hpre,
          measure_biUnion_finset hdisj (fun y _ ↦ hX (.singleton y)),
          ENNReal.toReal_sum (fun _ _ ↦ by finiteness)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [map_measureReal_apply hX (.singleton y), measureReal_def]
      rw [hsum_c, negMulLog]
      ring
    simp_rw [hinner, Finset.sum_neg_distrib]
    rw [entropy_eq_sum, tsum_fintype]
  rw [hsumX, one_mul, hentX, hfib]
  ring

/-- **Helper 5a**: `H[π_H ∘ Z] ≤ 2 * d[Z # U_H]`. -/
lemma quotient_entropy_le_two_rdist_uniform {Ω Ω' G : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {H : AddSubgroup G} {Z : Ω → G} {U : Ω' → G}
    (hZ : Measurable Z) (hU : Measurable U) (hUnif : IsUniform (H : Set G) U μ') :
    H[(QuotientAddGroup.mk' H) ∘ Z ; μ] ≤ 2 * d[Z ; μ # U ; μ'] :=
  ent_of_proj_le hZ hU (Set.toFinite _) hUnif

/-- **Helper 5b**: `|H[Z] - log |H|| ≤ 2 * d[Z # U_H]`. -/
lemma abs_entropy_sub_log_card_le_two_rdist_uniform {Ω Ω' G : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {H : AddSubgroup G} {Z : Ω → G} {U : Ω' → G}
    (hZ : Measurable Z) (hU : Measurable U) (hUnif : IsUniform (H : Set G) U μ') :
    |H[Z ; μ] - log (Nat.card H)| ≤ 2 * d[Z ; μ # U ; μ'] := by
  have hU_ent : H[U ; μ'] = log (Nat.card H) := by
    rw [hUnif.entropy_eq' (Set.toFinite _) hU, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
  rw [← hU_ent]
  exact diff_ent_le_rdist hZ hU

/-- **Helper 6**: For jointly independent `X, Z, U_H` with `U_H` uniform on a finite subgroup
`H ≤ G`, `H[X + U_H] - H[X] ≤ (H[X + Z] - H[X]) + 2 * d[Z # U_H]`. -/
lemma entropy_add_uniform_le_of_sum {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [AddCommGroup G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {H : AddSubgroup G} {X Z U : Ω → G}
    (hX : Measurable X) (hZ : Measurable Z) (hU : Measurable U)
    (hind : iIndepFun ![X, Z, U] μ) (hUnif : IsUniform (H : Set G) U μ) :
    H[X + U ; μ] - H[X ; μ] ≤ (H[X + Z ; μ] - H[X ; μ]) + 2 * d[Z ; μ # U ; μ] := by
  have hm : ∀ i : Fin 3, Measurable (![X, Z, U] i) := fun i ↦ by
    fin_cases i <;> assumption
  have hind_XU_Z : IndepFun (X + U) Z μ := by
    simpa using hind.indepFun_add_left hm 0 2 1 (by decide) (by decide)
  have hmono : H[X + U ; μ] ≤ H[X + Z + U ; μ] := by
    have h1 : H[X + U ; μ] ≤ H[(X + U) + Z ; μ] :=
      (le_max_left _ _).trans (max_entropy_le_entropy_add (hX.add hU) hZ hind_XU_Z)
    have hcomm : (X + U) + Z = X + Z + U := by ext ω; simp; abel
    rwa [hcomm] at h1
  have hkvm : H[X + Z + U ; μ] - H[X + Z ; μ] ≤ H[Z + U ; μ] - H[Z ; μ] :=
    kaimanovich_vershik hind hX hZ hU
  have hZU : H[Z + U ; μ] - H[Z ; μ] ≤ 2 * d[Z ; μ # U ; μ] := by
    have hneg_unif : IsUniform (H : Set G) (-U) μ := isUniform_neg_subgroup hUnif
    have hid_neg : IdentDistrib (-U) U μ μ := IdentDistrib.of_isUniform hU.neg hU hneg_unif hUnif
    have hind_ZU : IndepFun Z U μ := hind.indepFun (show (1 : Fin 3) ≠ 2 by decide)
    have hind_ZnegU : IndepFun Z (-U) μ := hind_ZU.comp measurable_id measurable_neg
    have hstep : H[Z - (-U) ; μ] - H[Z ; μ] ≤ 2 * d[Z ; μ # -U ; μ] :=
      diff_ent_le_rdist' hZ hU.neg hind_ZnegU
    rw [sub_neg_eq_add, IdentDistrib.rdist_congr_right hZ.aemeasurable hid_neg] at hstep
    exact hstep
  linarith

end Helpers456

section MainTheorems

/-- Coordinate projections on a product probability space are independent. -/
lemma indepFun_comp_fst_snd {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : Ω₁ → α} {Y : Ω₂ → β} :
    IndepFun (X ∘ (Prod.fst : Ω₁ × Ω₂ → Ω₁)) (Y ∘ (Prod.snd : Ω₁ × Ω₂ → Ω₂)) (μ₁.prod μ₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have h1 : (X ∘ (Prod.fst : Ω₁ × Ω₂ → Ω₁)) ⁻¹' s = (X ⁻¹' s) ×ˢ (Set.univ : Set Ω₂) := by
    ext ⟨a, b⟩; simp
  have h2 : (Y ∘ (Prod.snd : Ω₁ × Ω₂ → Ω₂)) ⁻¹' t = (Set.univ : Set Ω₁) ×ˢ (Y ⁻¹' t) := by
    ext ⟨a, b⟩; simp
  have h12 : (X ∘ (Prod.fst : Ω₁ × Ω₂ → Ω₁)) ⁻¹' s ∩ (Y ∘ (Prod.snd : Ω₁ × Ω₂ → Ω₂)) ⁻¹' t =
      (X ⁻¹' s) ×ˢ (Y ⁻¹' t) := by
    ext ⟨a, b⟩; simp
  rw [h12, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

/-- The first coordinate projection on a product probability space is identically distributed to the
original random variable. -/
lemma identDistrib_comp_fst {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {X : Ω₁ → α} (hX : Measurable X) :
    IdentDistrib (X ∘ (Prod.fst : Ω₁ × Ω₂ → Ω₁)) X (μ₁.prod μ₂) μ₁ := by
  refine ⟨(hX.comp measurable_fst).aemeasurable, hX.aemeasurable, ?_⟩
  rw [← Measure.map_map hX measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- The second coordinate projection on a product probability space is identically distributed to the
original random variable. -/
lemma identDistrib_comp_snd {Ω₁ Ω₂ β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace β] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Y : Ω₂ → β} (hY : Measurable Y) :
    IdentDistrib (Y ∘ (Prod.snd : Ω₁ × Ω₂ → Ω₂)) Y (μ₁.prod μ₂) μ₂ := by
  refine ⟨(hY.comp measurable_snd).aemeasurable, hY.aemeasurable, ?_⟩
  rw [← Measure.map_map hY measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

private lemma entropy_quot_le_entropy_sum {A Ω I G : Type*} [DecidableEq I]
    [MeasurableSpace A] [MeasurableSpace Ω] {μA : Measure A} {μ : Measure Ω}
    [IsProbabilityMeasure μA] [AddCommGroup G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    {s : Finset I} {j₀ : I} (hj₀ : j₀ ∈ s)
    {Y' : I → A → G} {Y : Ω → G}
    (hY'_meas : ∀ j, Measurable (Y' j)) (hY'_ind : iIndepFun Y' μA)
    (hY'_id : IdentDistrib (Y' j₀) Y μA μ) (H : AddSubgroup G) :
    H[(QuotientAddGroup.mk' H) ∘ Y ; μ] ≤ H[(QuotientAddGroup.mk' H) ∘ (∑ j ∈ s, Y' j) ; μA] := by
  let q := QuotientAddGroup.mk' H
  have : Finite (G ⧸ H) := Quotient.finite _
  have : Countable (G ⧸ H) := Quotient.countable
  have : MeasurableSingletonClass (G ⧸ H) :=
    ⟨fun _ ↦ measurableSet_quotient.mpr .of_discrete⟩
  let rest : A → G := ∑ j ∈ s.erase j₀, Y' j
  have hrest_meas : Measurable rest := by
    have hEq : rest = fun a ↦ ∑ j ∈ s.erase j₀, Y' j a := by ext a; simp [rest]
    rw [hEq]
    exact Finset.measurable_sum _ (fun j _ ↦ hY'_meas j)
  have hsplit : ∑ j ∈ s, Y' j = Y' j₀ + rest :=
    (Finset.add_sum_erase s Y' hj₀).symm
  have hcomp : q ∘ (∑ j ∈ s, Y' j) = (q ∘ Y' j₀) + (q ∘ rest) := by
    rw [hsplit]
    ext a
    simp [q]
  have hind_pair : IndepFun (Y' j₀) rest μA :=
    (hY'_ind.indepFun_finsetSum_of_notMem hY'_meas (Finset.notMem_erase j₀ s)).symm
  have hq_ind : IndepFun (q ∘ Y' j₀) (q ∘ rest) μA :=
    hind_pair.comp .of_discrete .of_discrete
  have hq_id : IdentDistrib (q ∘ Y' j₀) (q ∘ Y) μA μ := hY'_id.comp .of_discrete
  rw [← hq_id.entropy_congr, hcomp]
  exact (le_max_left _ _).trans
    (max_entropy_le_entropy_add (.comp .of_discrete (hY'_meas j₀))
      (.comp .of_discrete hrest_meas) hq_ind)

private lemma identDistrib_fin_sum_of_iid {A Ω I G : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω] {μA : Measure A} {μ : Measure Ω}
    [IsProbabilityMeasure μA] [AddCommGroup G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    {m : ℕ} {Y' : I → A → G} {Y : Ω → G}
    (hY'_meas : ∀ j, Measurable (Y' j)) (hY'_ind : iIndepFun Y' μA)
    (hY'_id : ∀ j, IdentDistrib (Y' j) Y μA μ)
    {f₁ f₂ : Fin m → I} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    IdentDistrib (fun a ↦ ∑ k : Fin m, Y' (f₁ k) a) (fun a ↦ ∑ k : Fin m, Y' (f₂ k) a) μA μA := by
  change IdentDistrib ((fun v : Fin m → G ↦ ∑ k, v k) ∘ (fun a k ↦ Y' (f₁ k) a))
    ((fun v : Fin m → G ↦ ∑ k, v k) ∘ (fun a k ↦ Y' (f₂ k) a)) μA μA
  refine IdentDistrib.comp ?_ .of_discrete
  have hm₁ : Measurable (fun a (k : Fin m) ↦ Y' (f₁ k) a) :=
    measurable_pi_iff.mpr (fun k ↦ hY'_meas (f₁ k))
  have hm₂ : Measurable (fun a (k : Fin m) ↦ Y' (f₂ k) a) :=
    measurable_pi_iff.mpr (fun k ↦ hY'_meas (f₂ k))
  refine ⟨hm₁.aemeasurable, hm₂.aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hY'_meas (f₁ k)).aemeasurable)).mp
        (hY'_ind.precomp hf₁),
      (iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hY'_meas (f₂ k)).aemeasurable)).mp
        (hY'_ind.precomp hf₂)]
  congr 1
  ext1 k
  exact ((hY'_id (f₁ k)).trans (hY'_id (f₂ k)).symm).map_eq

/-- **Dyadic doubling selection**: Given independent `X, Y : Ω → G` and `R ≥ 1`, there exists
a probability space `(A, μA)` carrying independent `X', Z : A → G` with `X' ∼ X` such that
`Z` is a dyadic i.i.d. sum of `2^r` copies of `Y` (`r < R`) satisfying:
- small doubling `d[Z # -Z] ≤ log |G| / R`,
- KVM additive-entropy bound `H[X' + Z] - H[X'] ≤ 2^R * (H[X + Y] - H[X])`,
- entropy monotonicity `H[Y] ≤ H[Z]` and `H[π_H ∘ Y] ≤ H[π_H ∘ Z]` for every `H ≤ G`. -/
lemma exists_dyadic_sum_small_doubling {Ω : Type uΩ} {G : Type uG}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {X Y : Ω → G} (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {R : ℕ} (hR : 1 ≤ R) :
    ∃ (A : Type uΩ) (_ : MeasurableSpace A) (μA : Measure A) (X' Z : A → G),
      IsProbabilityMeasure μA ∧ Measurable X' ∧ Measurable Z ∧ IndepFun X' Z μA ∧
      IdentDistrib X' X μA μ ∧
      d[Z ; μA # -Z ; μA] ≤ log (Nat.card G) / R ∧
      H[X' + Z ; μA] - H[X' ; μA] ≤ ((2 ^ R : ℕ) : ℝ) * (H[X + Y ; μ] - H[X ; μ]) ∧
      H[Y ; μ] ≤ H[Z ; μA] ∧
      ∀ H : AddSubgroup G,
        H[(QuotientAddGroup.mk' H) ∘ Y ; μ] ≤ H[(QuotientAddGroup.mk' H) ∘ Z ; μA] := by
  classical
  cases nonempty_fintype G
  let N : ℕ := 2 ^ R
  have hN_pos : 0 < N := Nat.two_pow_pos R
  let fam : Option (Fin N) → Ω → G := Option.elim' X (fun _ ↦ Y)
  have hfam_meas : ∀ i : Option (Fin N), Measurable (fam i) := fun i ↦ by
    cases i with
    | none => exact hX
    | some _ => exact hY
  obtain ⟨A, mA, μA, W, hμA, hW_ind, hW_prop⟩ :=
    independent_copies'_finiteRange fam hfam_meas (fun _ ↦ μ)
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦ (hW_prop i).1
  have hW_id : ∀ i, IdentDistrib (W i) (fam i) μA μ := fun i ↦ (hW_prop i).2.1
  let X' : A → G := W none
  let Y' : Fin N → A → G := fun j ↦ W (some j)
  have hX'_meas : Measurable X' := hW_meas none
  have hY'_meas : ∀ j, Measurable (Y' j) := fun j ↦ hW_meas (some j)
  have hY'_id : ∀ j, IdentDistrib (Y' j) Y μA μ := fun j ↦ hW_id (some j)
  have hY'_ind : iIndepFun Y' μA := hW_ind.precomp (Option.some_injective (Fin N))
  let Aset (r : ℕ) : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.val < 2 ^ r)
  let Bset (r : ℕ) : Finset (Fin N) :=
    Finset.univ.filter (fun j : Fin N ↦ 2 ^ r ≤ j.val ∧ j.val < 2 ^ (r + 1))
  let S (r : ℕ) : A → G := ∑ j ∈ Aset r, Y' j
  let S' (r : ℕ) : A → G := ∑ j ∈ Bset r, Y' j
  have hS_meas : ∀ r, Measurable (S r) := fun r ↦ by
    have hEq : S r = fun a ↦ ∑ j ∈ Aset r, Y' j a := by ext a; simp [S]
    rw [hEq]
    exact Finset.measurable_sum _ (fun j _ ↦ hY'_meas j)
  have hS'_meas : ∀ r, Measurable (S' r) := fun r ↦ by
    have hEq : S' r = fun a ↦ ∑ j ∈ Bset r, Y' j a := by ext a; simp [S']
    rw [hEq]
    exact Finset.measurable_sum _ (fun j _ ↦ hY'_meas j)
  have hdiff : H[S R ; μA] - H[S 0 ; μA] ≤ log (Nat.card G) := by
    have hupper : H[S R ; μA] ≤ log (Nat.card G) := by
      rw [Nat.card_eq_fintype_card]
      exact entropy_le_log_card (S R) μA
    linarith [entropy_nonneg (S 0) μA]
  obtain ⟨r, hrR, hstep⟩ := doubling_telescope_exists (h := fun r ↦ H[S r ; μA]) hR hdiff
  have hr_pow : 2 ^ (r + 1) ≤ N := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hrR)
  have hdisj_AB : Disjoint (Aset r) (Bset r) := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    simp only [Aset, Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hjA hjB
    omega
  have hunion_AB : Aset r ∪ Bset r = Aset (r + 1) := by
    ext j
    simp only [Finset.mem_union, Aset, Bset, Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
    omega
  have hS_add : S (r + 1) = S r + S' r := by
    change ∑ j ∈ Aset (r + 1), Y' j = ∑ j ∈ Aset r, Y' j + ∑ j ∈ Bset r, Y' j
    rw [← hunion_AB, Finset.sum_union hdisj_AB]
  have hInd_SS' : IndepFun (S r) (S' r) μA := by
    let φ₁ : (Aset r → G) → G := fun f ↦ ∑ j : Aset r, f j
    let φ₂ : (Bset r → G) → G := fun f ↦ ∑ j : Bset r, f j
    have h1 : S r = φ₁ ∘ (fun a (j : Aset r) ↦ Y' j.1 a) := by
      ext a
      simp only [S, Finset.sum_apply, Function.comp_apply, φ₁, Finset.univ_eq_attach]
      exact ((Aset r).sum_attach (fun c ↦ Y' c a)).symm
    have h2 : S' r = φ₂ ∘ (fun a (j : Bset r) ↦ Y' j.1 a) := by
      ext a
      simp only [S', Finset.sum_apply, Function.comp_apply, φ₂, Finset.univ_eq_attach]
      exact ((Bset r).sum_attach (fun c ↦ Y' c a)).symm
    rw [h1, h2]
    exact hY'_ind.finsets_comp' hdisj_AB hY'_meas .of_discrete .of_discrete
  have hId_SS' : IdentDistrib (S r) (S' r) μA μA := by
    let f₁ : Fin (2 ^ r) → Fin N := fun k ↦
      ⟨k.val, lt_of_lt_of_le k.isLt (le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)) hr_pow)⟩
    let f₂ : Fin (2 ^ r) → Fin N := fun k ↦
      ⟨2 ^ r + k.val, lt_of_lt_of_le (by have := k.isLt; rw [pow_succ, mul_two]; omega) hr_pow⟩
    have hf₁_inj : Function.Injective f₁ := fun a b h ↦ Fin.ext (by simpa [f₁] using congrArg Fin.val h)
    have hf₂_inj : Function.Injective f₂ := fun a b h ↦ by
      have hv : 2 ^ r + a.val = 2 ^ r + b.val := by simpa [f₂] using congrArg Fin.val h
      exact Fin.ext (by omega)
    have hSr_eq : S r = fun a ↦ ∑ k : Fin (2 ^ r), Y' (f₁ k) a := by
      ext a
      simp only [S, Finset.sum_apply]
      symm
      refine Finset.sum_bij (fun k _ ↦ f₁ k) ?_ ?_ ?_ ?_
      · intro k _; simp [Aset, f₁, k.isLt]
      · intro _ _ _ _ h; exact hf₁_inj h
      · intro j hj
        simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    have hS'r_eq : S' r = fun a ↦ ∑ k : Fin (2 ^ r), Y' (f₂ k) a := by
      ext a
      simp only [S', Finset.sum_apply]
      symm
      refine Finset.sum_bij (fun k _ ↦ f₂ k) ?_ ?_ ?_ ?_
      · intro k _
        simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, f₂]
        have := k.isLt
        rw [pow_succ, mul_two]
        omega
      · intro _ _ _ _ h; exact hf₂_inj h
      · intro j hj
        simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt : j.val - 2 ^ r < 2 ^ r := by rw [pow_succ, mul_two] at hj; omega
        refine ⟨⟨j.val - 2 ^ r, hlt⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp [f₂]; omega
      · intro _ _; rfl
    rw [hSr_eq, hS'r_eq]
    exact identDistrib_fin_sum_of_iid hY'_meas hY'_ind hY'_id hf₁_inj hf₂_inj
  have hrdist_neg : d[S r ; μA # -(S r) ; μA] ≤ log (Nat.card G) / R := by
    rw [rdist_neg_eq_entropy_add_sub (hS_meas r) (hS'_meas r) hInd_SS' hId_SS', ← hS_add]
    exact hstep
  let s_opt : Finset (Option (Fin N)) := (Aset r).map ⟨Option.some, Option.some_injective _⟩
  have hs_opt : (none : Option (Fin N)) ∉ s_opt := by simp [s_opt]
  have hsum_opt : ∑ i ∈ s_opt, W i = S r := by
    simp [s_opt, S, Y']
  have hInd_XS : IndepFun X' (S r) μA := by
    rw [← hsum_opt]
    exact (hW_ind.indepFun_finsetSum_of_notMem hW_meas hs_opt).symm
  have hKVM : H[X' + S r ; μA] - H[X' ; μA] ≤ ((2 ^ R : ℕ) : ℝ) * (H[X + Y ; μ] - H[X ; μ]) := by
    have hkvm0 := kvm_submodularity_finset (Z := W) hs_opt hW_meas hW_ind hind (hW_id none)
      (by
        intro i hi
        simp only [s_opt, Finset.mem_map, Function.Embedding.coeFn_mk] at hi
        obtain ⟨j, _, rfl⟩ := hi
        exact hW_id (some j))
    rw [hsum_opt] at hkvm0
    have hcard_le : (s_opt.card : ℝ) ≤ ((2 ^ R : ℕ) : ℝ) := by
      have h1 : s_opt.card ≤ Fintype.card (Fin N) := by
        rw [Finset.card_map]
        exact Finset.card_le_univ (Aset r)
      have h2 : Fintype.card (Fin N) = 2 ^ R := Fintype.card_fin N
      exact_mod_cast (h1.trans_eq h2)
    have hdiff_nonneg : 0 ≤ H[X + Y ; μ] - H[X ; μ] := by
      have := (le_max_left H[X ; μ] H[Y ; μ]).trans (max_entropy_le_entropy_add hX hY hind)
      linarith
    exact hkvm0.trans (mul_le_mul_of_nonneg_right hcard_le hdiff_nonneg)
  let j0 : Fin N := ⟨0, hN_pos⟩
  have hj0 : j0 ∈ Aset r := by simp [Aset, j0]
  have hHY_le : H[Y ; μ] ≤ H[S r ; μA] := by
    rw [← (hY'_id j0).entropy_congr]
    exact max_entropy_le_entropy_sum hj0 hY'_meas hY'_ind
  have hHproj_le : ∀ H : AddSubgroup G,
      H[(QuotientAddGroup.mk' H) ∘ Y ; μ] ≤ H[(QuotientAddGroup.mk' H) ∘ S r ; μA] := fun H ↦
    entropy_quot_le_entropy_sum hj0 hY'_meas hY'_ind (hY'_id j0) H
  exact ⟨A, mA, μA, X', S r, hμA, hX'_meas, hS_meas r, hInd_XS, hW_id none,
    hrdist_neg, hKVM, hHY_le, hHproj_le⟩

/-- **Unified Asymmetric Entropic PFR Engine**: Given any entropic PFR constant `C ≥ 0` on a finite
abelian group `G` (meaning every `G`-valued random variable `Z` has `d[Z # U_H] ≤ C * d[Z # Z]` for
some subgroup `H ≤ G`), proves Theorem 1.1(i)-(iii) with `R = ⌈2 / η⌉` and `δ = η · 2^(-R)`. -/
theorem asymmetric_entropic_pfr_of_pfr_bound {Ω : Type uΩ} {G : Type uG}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {X Y : Ω → G} (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {η C : ℝ} (hη0 : 0 < η) (hC : 0 ≤ C)
    (hadd : H[X + Y ; μ] - H[X ; μ] ≤
      η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) * log (Nat.card G))
    (hPFR : ∀ (μZ : Measure G) [IsProbabilityMeasure μZ],
      ∃ (H : AddSubgroup G) (ΩU : Type uG) (_ : MeasurableSpace ΩU) (μU : Measure ΩU) (U : ΩU → G),
        IsProbabilityMeasure μU ∧ Measurable U ∧ IsUniform (H : Set G) U μU ∧
        d[(id : G → G) ; μZ # U ; μU] ≤ C * d[(id : G → G) ; μZ # (id : G → G) ; μZ]) :
    ∃ (H : AddSubgroup G) (ΩU : Type uG) (_ : MeasurableSpace ΩU) (μU : Measure ΩU) (U : ΩU → G),
      IsProbabilityMeasure μU ∧ Measurable U ∧ IsUniform (H : Set G) U μU ∧
      H[(QuotientAddGroup.mk' H) ∘ Y ; μ] ≤ 2 * C * η * log (Nat.card G) ∧
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] ≤
        (1 + 2 * C) * η * log (Nat.card G) ∧
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] =
        log (Nat.card H) - H[X | (QuotientAddGroup.mk' H) ∘ X ; μ] ∧
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] =
        klDiv (X ∘ Prod.fst) (X ∘ Prod.fst + U ∘ Prod.snd) (μ.prod μU) (μ.prod μU) ∧
      H[Y ; μ] - 2 * C * η * log (Nat.card G) ≤ log (Nat.card H) ∧
      log (Nat.card H) ≤ H[X ; μ] + (1 + 2 * C) * η * log (Nat.card G) := by
  let R : ℕ := Nat.ceil (2 / η)
  have hR_pos : 0 < R := Nat.ceil_pos.mpr (by positivity)
  have hR : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr hR_pos.ne'
  have hR_real_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
  have h2_le : 2 / η ≤ (R : ℝ) := Nat.le_ceil (2 / η)
  have hinv_R : (R : ℝ)⁻¹ ≤ η / 2 := by
    rw [inv_le_comm₀ hR_real_pos (by positivity)]
    have hinv_eq : (η / 2)⁻¹ = 2 / η := by field_simp
    linarith
  have hlogG_nonneg : 0 ≤ log (Nat.card G) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨A, mA, μA, X', Z, hμA, hX'_meas, hZ_meas, hInd_XZ, hId_X'X,
    hrdist_neg, hKVM, hHY_le, hHproj_le⟩ :=
    exists_dyadic_sum_small_doubling hX hY hind hR
  have hd_self : d[Z ; μA # Z ; μA] ≤ η * log (Nat.card G) := by
    have h1 : d[Z ; μA # Z ; μA] ≤ 2 * d[Z ; μA # -Z ; μA] := rdist_self_le_two_rdist_neg hZ_meas
    have h2 : log (Nat.card G) / R ≤ (η / 2) * log (Nat.card G) := by
      rw [div_eq_mul_inv, mul_comm (log (Nat.card G)) (R : ℝ)⁻¹]
      exact mul_le_mul_of_nonneg_right hinv_R hlogG_nonneg
    linarith
  have hKVM_eta : H[X' + Z ; μA] - H[X' ; μA] ≤ η * log (Nat.card G) := by
    have hpow_cancel : ((2 ^ R : ℕ) : ℝ) * (2 : ℝ) ^ (-(R : ℤ)) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    calc
      H[X' + Z ; μA] - H[X' ; μA]
        ≤ ((2 ^ R : ℕ) : ℝ) * (H[X + Y ; μ] - H[X ; μ]) := hKVM
      _ ≤ ((2 ^ R : ℕ) : ℝ) * (η * (2 : ℝ) ^ (-(R : ℤ)) * log (Nat.card G)) := by
          gcongr
      _ = η * (((2 ^ R : ℕ) : ℝ) * (2 : ℝ) ^ (-(R : ℤ))) * log (Nat.card G) := by ring
      _ = η * log (Nat.card G) := by rw [hpow_cancel, mul_one]
  let μZ : Measure G := μA.map Z
  have hμZ_prob : IsProbabilityMeasure μZ :=
    ⟨by simp [μZ, Measure.map_apply hZ_meas MeasurableSet.univ]⟩
  obtain ⟨H, ΩU, mΩU, μU, U, hμU, hU_meas, hUnif, hd_id_U⟩ := hPFR μZ
  have hId_idZ : IdentDistrib (id : G → G) Z μZ μA :=
    ⟨measurable_id.aemeasurable, hZ_meas.aemeasurable, Measure.map_id⟩
  have hd_ZU : d[Z ; μA # U ; μU] ≤ C * η * log (Nat.card G) := by
    rw [← hId_idZ.rdist_congr_left hU_meas.aemeasurable]
    calc
      d[(id : G → G) ; μZ # U ; μU]
        ≤ C * d[(id : G → G) ; μZ # (id : G → G) ; μZ] := hd_id_U
      _ = C * d[Z ; μA # Z ; μA] := by rw [hId_idZ.rdist_congr hId_idZ]
      _ ≤ C * (η * log (Nat.card G)) := mul_le_mul_of_nonneg_left hd_self hC
      _ = C * η * log (Nat.card G) := by ring
  -- (i) Quotient entropy bound for Y
  have hpart_i : H[(QuotientAddGroup.mk' H) ∘ Y ; μ] ≤ 2 * C * η * log (Nat.card G) := by
    calc
      H[(QuotientAddGroup.mk' H) ∘ Y ; μ]
        ≤ H[(QuotientAddGroup.mk' H) ∘ Z ; μA] := hHproj_le H
      _ ≤ 2 * d[Z ; μA # U ; μU] := quotient_entropy_le_two_rdist_uniform hZ_meas hU_meas hUnif
      _ ≤ 2 * (C * η * log (Nat.card G)) := by linarith
      _ = 2 * C * η * log (Nat.card G) := by ring
  -- Product space setup for X + U_H
  have hX_fst_meas : Measurable (X ∘ (Prod.fst : Ω × ΩU → Ω)) := hX.comp measurable_fst
  have hU_snd_meas : Measurable (U ∘ (Prod.snd : Ω × ΩU → ΩU)) := hU_meas.comp measurable_snd
  have hInd_XU_prod : IndepFun (X ∘ Prod.fst) (U ∘ Prod.snd) (μ.prod μU) :=
    indepFun_comp_fst_snd
  have hId_X_fst : IdentDistrib (X ∘ (Prod.fst : Ω × ΩU → Ω)) X (μ.prod μU) μ :=
    identDistrib_comp_fst hX
  have hId_U_snd : IdentDistrib (U ∘ (Prod.snd : Ω × ΩU → ΩU)) U (μ.prod μU) μU :=
    identDistrib_comp_snd hU_meas
  have hUnif_snd : IsUniform (H : Set G) (U ∘ (Prod.snd : Ω × ΩU → ΩU)) (μ.prod μU) :=
    hUnif.of_identDistrib hId_U_snd.symm .of_discrete
  -- (ii) Upper bound via independent copies (X'', Z'', U'') and KVM
  have hpart_ii_le :
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] ≤
        (1 + 2 * C) * η * log (Nat.card G) := by
    obtain ⟨Ω₃, mΩ₃, μ₃, X'', Z'', U'', hμ₃, h3ind, hX''_m, hZ''_m, hU''_m,
      hidX'', hidZ'', hidU'', _, _, _⟩ :=
      independent_copies3_nondep_finiteRange hX'_meas hZ_meas hU_meas μA μA μU
    have hUnif'' : IsUniform (H : Set G) U'' μ₃ :=
      hUnif.of_identDistrib hidU''.symm .of_discrete
    have hInd_X''Z'' : IndepFun X'' Z'' μ₃ := h3ind.indepFun (show (0 : Fin 3) ≠ 1 by decide)
    have hInd_X''U'' : IndepFun X'' U'' μ₃ := h3ind.indepFun (show (0 : Fin 3) ≠ 2 by decide)
    have hid_XZ : IdentDistrib (X'' + Z'') (X' + Z) μ₃ μA :=
      hidX''.add hidZ'' hInd_X''Z'' hInd_XZ
    have hid_X''_fst : IdentDistrib X'' (X ∘ (Prod.fst : Ω × ΩU → Ω)) μ₃ (μ.prod μU) :=
      (hidX''.trans hId_X'X).trans hId_X_fst.symm
    have hid_U''_snd : IdentDistrib U'' (U ∘ (Prod.snd : Ω × ΩU → ΩU)) μ₃ (μ.prod μU) :=
      hidU''.trans hId_U_snd.symm
    have hid_XU : IdentDistrib (X'' + U'') (X ∘ Prod.fst + U ∘ Prod.snd) μ₃ (μ.prod μU) :=
      hid_X''_fst.add hid_U''_snd hInd_X''U'' hInd_XU_prod
    have hstep_kvm := entropy_add_uniform_le_of_sum hX''_m hZ''_m hU''_m h3ind hUnif''
    rw [hid_XU.entropy_congr, (hidX''.trans hId_X'X).entropy_congr, hid_XZ.entropy_congr,
      hidZ''.rdist_congr hidU''] at hstep_kvm
    rw [← hId_X'X.entropy_congr] at hstep_kvm
    rw [hId_X'X.entropy_congr] at hstep_kvm hKVM_eta
    linarith
  -- (ii) Exact identities (conditional entropy and KL divergence)
  have hpart_ii_cond :
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] =
        log (Nat.card H) - H[X | (QuotientAddGroup.mk' H) ∘ X ; μ] := by
    have : MeasurableSingletonClass (G ⧸ H) :=
      ⟨fun _ ↦ measurableSet_quotient.mpr .of_discrete⟩
    have h1 := entropy_add_uniform_sub_eq_condEntropy hX_fst_meas hU_snd_meas hInd_XU_prod hUnif_snd
    rw [hId_X_fst.entropy_congr] at h1
    rw [h1]
    congr 1
    let q := QuotientAddGroup.mk' H
    have hpair_id : IdentDistrib (⟨X ∘ (Prod.fst : Ω × ΩU → Ω), q ∘ (X ∘ Prod.fst)⟩)
        (⟨X, q ∘ X⟩) (μ.prod μU) μ := by
      change IdentDistrib ((fun x ↦ (x, q x)) ∘ (X ∘ Prod.fst)) ((fun x ↦ (x, q x)) ∘ X)
        (μ.prod μU) μ
      exact hId_X_fst.comp .of_discrete
    exact hpair_id.condEntropy_eq hX_fst_meas (.comp .of_discrete hX_fst_meas)
      hX (.comp .of_discrete hX)
  have hpart_ii_kl :
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] =
        klDiv (X ∘ Prod.fst) (X ∘ Prod.fst + U ∘ Prod.snd) (μ.prod μU) (μ.prod μU) := by
    have h1 := entropy_add_uniform_sub_eq_kl hX_fst_meas hU_snd_meas hInd_XU_prod hUnif_snd
    rwa [hId_X_fst.entropy_congr] at h1
  -- (iii) Lower and upper bounds on log |H|
  have hpart_iii_lo : H[Y ; μ] - 2 * C * η * log (Nat.card G) ≤ log (Nat.card H) := by
    have habs := abs_entropy_sub_log_card_le_two_rdist_uniform (μ := μA) hZ_meas hU_meas hUnif
    have hle := (le_abs_self (H[Z ; μA] - log (Nat.card H))).trans habs
    linarith
  have hpart_iii_hi : log (Nat.card H) ≤ H[X ; μ] + (1 + 2 * C) * η * log (Nat.card G) := by
    have heq := entropy_add_uniform_eq hX_fst_meas hU_snd_meas hInd_XU_prod hUnif_snd
    have hnonneg : 0 ≤ H[(QuotientAddGroup.mk' H) ∘ (X ∘ (Prod.fst : Ω × ΩU → Ω)) ; μ.prod μU] :=
      entropy_nonneg _ _
    linarith
  exact ⟨H, ΩU, mΩU, μU, U, hμU, hU_meas, hUnif,
    hpart_i, hpart_ii_le, hpart_ii_cond, hpart_ii_kl, hpart_iii_lo, hpart_iii_hi⟩

/-- **Theorem 1.1(i)-(iii) for all `p ≥ 2` (Unconditional via `PFR.TorsionEndgame.dist_of_X_U_H_le`)**:
In any finite `p`-torsion abelian group `G` (`p ≥ 2`), for independent `X, Y`, `η > 0`,
`R = ⌈2 / η⌉`, `δ = η · 2^(-R)`, if `H[X + Y] - H[X] ≤ δ log |G|`, then there exists a finite
subgroup `H ≤ G` and uniform `U_H` on `H` satisfying (i)-(iii) with `C_p = 64 p^3`. -/
theorem theorem1_1_asymmetric_entropic_pfr_all_primes {Ω : Type uΩ} {G : Type uG}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {p : ℕ} (hp : 2 ≤ p) (htorsion : ∀ x : G, p • x = 0)
    {X Y : Ω → G} (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {η : ℝ} (hη0 : 0 < η)
    (hadd : H[X + Y ; μ] - H[X ; μ] ≤
      η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) * log (Nat.card G)) :
    ∃ (H : AddSubgroup G) (ΩU : Type uG) (_ : MeasurableSpace ΩU) (μU : Measure ΩU) (U : ΩU → G),
      IsProbabilityMeasure μU ∧ Measurable U ∧ IsUniform (H : Set G) U μU ∧
      H[(QuotientAddGroup.mk' H) ∘ Y ; μ] ≤ 2 * (64 * (p : ℝ) ^ 3) * η * log (Nat.card G) ∧
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] ≤
        (1 + 2 * (64 * (p : ℝ) ^ 3)) * η * log (Nat.card G) ∧
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] =
        log (Nat.card H) - H[X | (QuotientAddGroup.mk' H) ∘ X ; μ] ∧
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] =
        klDiv (X ∘ Prod.fst) (X ∘ Prod.fst + U ∘ Prod.snd) (μ.prod μU) (μ.prod μU) ∧
      H[Y ; μ] - 2 * (64 * (p : ℝ) ^ 3) * η * log (Nat.card G) ≤ log (Nat.card H) ∧
      log (Nat.card H) ≤ H[X ; μ] + (1 + 2 * (64 * (p : ℝ) ^ 3)) * η * log (Nat.card G) := by
  refine asymmetric_entropic_pfr_of_pfr_bound hX hY hind hη0 (by positivity) hadd ?_
  intro μZ hμZ
  let : MeasureSpace G := ⟨μZ⟩
  obtain ⟨H, ΩU, mΩU, hμU, U, hUnif, hU_meas, hdist⟩ :=
    dist_of_X_U_H_le (G := G) hp htorsion (Ω := G) (X := id) measurable_id
  exact ⟨H, ΩU, mΩU.toMeasurableSpace, mΩU.volume, U, hμU, hU_meas, hUnif, hdist⟩

/-- **Theorem 1.1(i)-(iii) for `p = 2` (Unconditional via `PFR.EntropyPFR.entropic_PFR_conjecture`)**:
In any finite `𝔽₂`-vector space `G`, for independent `X, Y`, `η > 0`, `R = ⌈2 / η⌉`,
`δ = η · 2^(-R)`, if `H[X + Y] - H[X] ≤ δ log |G|`, then there exists a finite subgroup `H ≤ G`
and uniform `U_H` on `H` satisfying (i)-(iii) with `C_2 = 6`. -/
theorem theorem1_1_asymmetric_entropic_pfr_char2 {Ω : Type uΩ} {G : Type uG}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [AddCommGroup G] [Module (ZMod 2) G] [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G]
    {X Y : Ω → G} (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {η : ℝ} (hη0 : 0 < η)
    (hadd : H[X + Y ; μ] - H[X ; μ] ≤
      η * (2 : ℝ) ^ (-(Nat.ceil (2 / η) : ℤ)) * log (Nat.card G)) :
    ∃ (H : AddSubgroup G) (ΩU : Type uG) (_ : MeasurableSpace ΩU) (μU : Measure ΩU) (U : ΩU → G),
      IsProbabilityMeasure μU ∧ Measurable U ∧ IsUniform (H : Set G) U μU ∧
      H[(QuotientAddGroup.mk' H) ∘ Y ; μ] ≤ 2 * 6 * η * log (Nat.card G) ∧
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] ≤
        (1 + 2 * 6) * η * log (Nat.card G) ∧
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] =
        log (Nat.card H) - H[X | (QuotientAddGroup.mk' H) ∘ X ; μ] ∧
      H[X ∘ Prod.fst + U ∘ Prod.snd ; μ.prod μU] - H[X ; μ] =
        klDiv (X ∘ Prod.fst) (X ∘ Prod.fst + U ∘ Prod.snd) (μ.prod μU) (μ.prod μU) ∧
      H[Y ; μ] - 2 * 6 * η * log (Nat.card G) ≤ log (Nat.card H) ∧
      log (Nat.card H) ≤ H[X ; μ] + (1 + 2 * 6) * η * log (Nat.card G) := by
  refine asymmetric_entropic_pfr_of_pfr_bound hX hY hind hη0 (by positivity) hadd ?_
  intro μZ hμZ
  let : MeasureSpace G := ⟨μZ⟩
  let pkg : refPackage G G G := {
    X₀₁ := id
    X₀₂ := id
    hmeas1 := measurable_id
    hmeas2 := measurable_id
    η := 1 / 9
    hη := by norm_num
    hη' := by norm_num
  }
  obtain ⟨H, ΩU, mΩU, U, hμU, hU_meas, hUnif, _, hdist, _⟩ :=
    entropic_PFR_conjecture pkg rfl
  exact ⟨H.toAddSubgroup, ΩU, mΩU.toMeasurableSpace, mΩU.volume, U, hμU, hU_meas, hUnif, hdist⟩

end MainTheorems

end CharpEntropyInverse
