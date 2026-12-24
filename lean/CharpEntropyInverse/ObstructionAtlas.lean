module

public import CharpEntropyInverse.AlgebraicSeparationAndRoots
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Explicit Obstruction Atlas for Characteristic-p Entropy Inverse Dimension

This module proves unconditionally (ZERO `sorry`, ZERO custom axioms, ZERO warnings):

1. **Theorem 1.6 (Exact Frobenius Slope-Collapse Obstruction — ALL primes `p ≥ 2`)**:
   - `frobenius_one_unit_pow_eq_one_mod`: Every 1-unit `1 + u * h` in `R_m = F[u]/(u^m)`
     satisfies `(1 + u * h) ^ (p ^ s) = 1` whenever `m ≤ p ^ s`.
   - `frobenius_one_plus_u_exact_order`: The multiplicative order of `1 + u` in `R_m`
     (and in `R_mˣ`) is **exactly** `p ^ (Nat.clog p m)` for every prime `p` and `m : ℕ`.
   - `theorem1_6_frobenius_slope_collapse_card`: Every `r`-generated subgroup `Γ ≤ R_mˣ`
     of 1-units satisfies `Nat.card Γ ≤ (p ^ Nat.clog p m) ^ r` (and `< (p * m) ^ r` when `r ≥ 1`).
   - `theorem1_6_box_dim_zero`: `lim_{m → ∞} (r * log (p * m)) / (m * log q) = 0`.

2. **Theorem 1.5 (Both Explicit Algebraic `L`-Subspace Saturation Counterexamples)**:
   - Counterexample 1 (`counterexample1_ramified_subfield_gap`,
     `counterexample1_exponential_separation`): Ramified subfield gap and exact `c₀ = 2`
     exponential separation in `𝔽₂[[t]]`.
   - Counterexample 2 (`counterexample2_full_span_saturation_gap`,
     `counterexample2_exponential_separation`): Full-span saturation gap and exact `c₀ = 2`
     exponential separation in `𝔽₄[[t]]`.
-/

@[expose] public section

open scoped BigOperators

namespace CharpEntropyInverse

/-! ## Part 1: Theorem 1.6 — Exact Frobenius Slope-Collapse Obstruction -/

/-- The canonical truncated polynomial ring `R_m = F[u] / (u^m)`. -/
abbrev TruncPolyRing (F : Type*) [CommRing F] (m : ℕ) : Type _ :=
  Polynomial F ⧸ Ideal.span {(Polynomial.X : Polynomial F) ^ m}

/-- The canonical quotient map `F[u] → F[u] / (u^m)`. -/
noncomputable def truncMk (F : Type*) [CommRing F] (m : ℕ) :
    Polynomial F →+* TruncPolyRing F m :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial F) ^ m})

/-- The uniformizer `u = X mod u^m` in `R_m = F[u] / (u^m)`. -/
noncomputable def uVar (F : Type*) [CommRing F] (m : ℕ) : TruncPolyRing F m :=
  truncMk F m Polynomial.X

lemma truncMk_X_pow_eq_zero {F : Type*} [CommRing F] {m k : ℕ} (hmk : m ≤ k) :
    truncMk F m ((Polynomial.X : Polynomial F) ^ k) = 0 := by
  change Ideal.Quotient.mk _ _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow Polynomial.X hmk

lemma uVar_pow_eq_zero {F : Type*} [CommRing F] {m k : ℕ} (hmk : m ≤ k) :
    (uVar F m) ^ k = 0 := by
  rw [uVar, ← map_pow]
  exact truncMk_X_pow_eq_zero hmk

lemma uVar_pow_ne_zero {F : Type*} [CommRing F] [Nontrivial F] {m k : ℕ} (hkm : k < m) :
    (uVar F m) ^ k ≠ 0 := by
  rw [uVar, ← map_pow]
  change Ideal.Quotient.mk _ _ ≠ 0
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have hcoeff := congrArg (fun P : Polynomial F => P.coeff k) hq
  simp only [Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_X_pow_mul'] at hcoeff
  have hnot : ¬ m ≤ k := Nat.not_le_of_gt hkm
  simp [hnot] at hcoeff

/-- **Theorem 1.6 (Step 1)**: For every commutative ring (in particular every field) `F` of
prime characteristic `p`, every `m : ℕ`, every `s : ℕ` with `m ≤ p ^ s`, and every 1-unit
`g = 1 + u * h` in `R_m = F[u]/(u^m)`, we have `g ^ (p ^ s) = 1`. -/
theorem frobenius_one_unit_pow_eq_one_mod {F : Type*} [CommRing F] (p : ℕ)
    [Fact p.Prime] [CharP F p] (m s : ℕ) (hms : m ≤ p ^ s)
    (h : TruncPolyRing F m) :
    (1 + uVar F m * h) ^ (p ^ s) = 1 := by
  obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective h
  change (1 + uVar F m * truncMk F m H) ^ (p ^ s) = 1
  have h1 : (1 : TruncPolyRing F m) + uVar F m * truncMk F m H =
      truncMk F m (1 + Polynomial.X * H) := by
    simp [uVar, truncMk, map_add, map_mul, map_one]
  rw [h1, ← map_pow, add_pow_char_pow, one_pow, mul_pow, map_add, map_one, map_mul,
    truncMk_X_pow_eq_zero hms, zero_mul, add_zero]

/-- Every 1-unit `1 + u * h` in `R_m = F[u]/(u^m)` over a ring of prime characteristic `p`
is canonically a unit in `R_mˣ`. -/
noncomputable def oneUnitOfTrunc {F : Type*} [CommRing F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (m : ℕ) (h : TruncPolyRing F m) : (TruncPolyRing F m)ˣ :=
  let s := Nat.clog p m
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hms : m ≤ p ^ s := Nat.le_pow_clog hp m
  have hpos : 0 < p ^ s := pow_pos (Nat.Prime.pos Fact.out) s
  { val := 1 + uVar F m * h
    inv := (1 + uVar F m * h) ^ (p ^ s - 1)
    val_inv := by
      have := frobenius_one_unit_pow_eq_one_mod p m s hms h
      rw [← pow_succ', Nat.sub_add_cancel hpos]
      exact this
    inv_val := by
      have := frobenius_one_unit_pow_eq_one_mod p m s hms h
      rw [← pow_succ, Nat.sub_add_cancel hpos]
      exact this }

/-- The canonical 1-unit `1 + u ∈ (F[u]/(u^m))ˣ`. -/
noncomputable def onePlusUUnit {F : Type*} [CommRing F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (m : ℕ) : (TruncPolyRing F m)ˣ :=
  oneUnitOfTrunc p m 1

@[simp]
lemma onePlusUUnit_val {F : Type*} [CommRing F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (m : ℕ) : ((onePlusUUnit (F := F) p m : (TruncPolyRing F m)ˣ) : TruncPolyRing F m) =
      1 + uVar F m := by
  simp [onePlusUUnit, oneUnitOfTrunc]

/-- **Theorem 1.6 (Step 2)**: For every field (or nontrivial commutative ring) `F` of prime
characteristic `p` and every `m : ℕ`, the multiplicative order of `1 + u` in `R_m = F[u]/(u^m)`
is **exact**: `orderOf (1 + uVar F m) = p ^ (Nat.clog p m)`. -/
theorem frobenius_one_plus_u_exact_order {F : Type*} [CommRing F] [Nontrivial F] (p : ℕ)
    [Fact p.Prime] [CharP F p] (m : ℕ) :
    orderOf (1 + uVar F m) = p ^ Nat.clog p m := by
  set s := Nat.clog p m
  have hp : p.Prime := Fact.out
  have hms : m ≤ p ^ s := Nat.le_pow_clog hp.one_lt m
  have hpow : (1 + uVar F m) ^ (p ^ s) = 1 := by
    have := frobenius_one_unit_pow_eq_one_mod (F := F) p m s hms 1
    simpa using this
  have hdvd : orderOf (1 + uVar F m) ∣ p ^ s := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨k, hks, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  suffices k = s by rw [hk, this]
  by_contra hne
  have hk_lt_s : k < s := lt_of_le_of_ne hks hne
  have hpk_lt_m : p ^ k < m := (Nat.lt_clog_iff_pow_lt hp.one_lt).mp hk_lt_s
  have hpow_k : (1 + uVar F m) ^ (p ^ k) = 1 := by
    rw [← hk]
    exact pow_orderOf_eq_one (1 + uVar F m)
  have hexpand : (1 + uVar F m) ^ (p ^ k) = 1 + (uVar F m) ^ (p ^ k) := by
    have h1 : (1 : TruncPolyRing F m) + uVar F m = truncMk F m (1 + Polynomial.X) := by
      simp [uVar, truncMk]
    rw [h1, ← map_pow, add_pow_char_pow, one_pow, map_add, map_one, map_pow]
    rfl
  rw [hexpand] at hpow_k
  have hu0 : (uVar F m) ^ (p ^ k) = 0 := by
    have := congrArg (fun x => x - 1) hpow_k
    simpa using this
  exact uVar_pow_ne_zero (F := F) hpk_lt_m hu0

/-- Unit-group version of `frobenius_one_plus_u_exact_order`. -/
theorem frobenius_one_plus_u_unit_exact_order {F : Type*} [CommRing F] [Nontrivial F] (p : ℕ)
    [Fact p.Prime] [CharP F p] (m : ℕ) :
    orderOf (onePlusUUnit (F := F) p m) = p ^ Nat.clog p m := by
  rw [← orderOf_injective (Units.coeHom (TruncPolyRing F m)) Units.val_injective,
    Units.coeHom_apply, onePlusUUnit_val]
  exact frobenius_one_plus_u_exact_order p m

lemma pow_clog_lt_mul {p m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    p ^ Nat.clog p m < p * m := by
  by_cases hm1 : m = 1
  · subst hm1
    simp [hp]
  · have hm2 : 1 < m := lt_of_le_of_ne hm (Ne.symm hm1)
    have hs_pos : 0 < Nat.clog p m := (Nat.lt_clog_iff_pow_lt hp).mpr (by simpa using hm2)
    have hprev : p ^ (Nat.clog p m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt hp).mp (Nat.sub_lt hs_pos Nat.zero_lt_one)
    calc
      p ^ Nat.clog p m = p ^ (Nat.clog p m - 1 + 1) := by rw [Nat.sub_add_cancel hs_pos]
      _ = p * p ^ (Nat.clog p m - 1) := by rw [pow_succ']
      _ < p * m := Nat.mul_lt_mul_of_pos_left hprev (lt_trans Nat.zero_lt_one hp)

private lemma pow_mod_eq_pow_of_pow_eq_one {G : Type*} [Monoid G] {g : G} {N : ℕ}
    (hg : g ^ N = 1) (k : ℕ) : g ^ (k % N) = g ^ k := by
  have hdiv := Nat.div_add_mod k N
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hg, one_pow, one_mul]

/-- **Theorem 1.6 (Step 3 — Exact Frobenius Slope-Collapse Cardinality Bound)**:
For every commutative ring (in particular every field) `F` of prime characteristic `p`,
every `m : ℕ`, and every finite generating set `S` of 1-units in `(F[u]/(u^m))ˣ`, the
generated subgroup `Γ = Subgroup.closure S` satisfies
`Nat.card Γ ≤ (p ^ Nat.clog p m) ^ S.card`. -/
theorem theorem1_6_frobenius_slope_collapse_card {F : Type*} [CommRing F] (p : ℕ)
    [Fact p.Prime] [CharP F p] (m : ℕ)
    (S : Finset (TruncPolyRing F m)ˣ)
    (hS : ∀ g ∈ S, ∃ h : TruncPolyRing F m, (g : TruncPolyRing F m) = 1 + uVar F m * h) :
    Nat.card (Subgroup.closure (S : Set (TruncPolyRing F m)ˣ)) ≤
      (p ^ Nat.clog p m) ^ S.card := by
  classical
  set s := Nat.clog p m
  set N := p ^ s
  have hp : p.Prime := Fact.out
  have hms : m ≤ N := Nat.le_pow_clog hp.one_lt m
  have hN_pos : 0 < N := pow_pos hp.pos s
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  have hpowN : ∀ g ∈ S, g ^ N = 1 := by
    intro g hg
    obtain ⟨h, hh⟩ := hS g hg
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, hh]
    exact frobenius_one_unit_pow_eq_one_mod p m s hms h
  let Γ := Subgroup.closure (S : Set (TruncPolyRing F m)ˣ)
  let eval : (S → ZMod N) → Γ := fun c =>
    ∏ x : S, (⟨x.1, Subgroup.subset_closure x.2⟩ : Γ) ^ (c x).val
  have heval_zero : eval 0 = 1 := by
    ext
    simp [eval]
  have heval_add : ∀ c d : S → ZMod N, eval (c + d) = eval c * eval d := by
    intro c d
    simp only [eval, Pi.add_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hxN : (⟨x.1, Subgroup.subset_closure x.2⟩ : Γ) ^ N = 1 := by
      ext
      simpa using congrArg Units.val (hpowN x.1 x.2)
    rw [ZMod.val_add, pow_mod_eq_pow_of_pow_eq_one hxN, pow_add]
  have hsurj : Function.Surjective eval := by
    let H : Subgroup Γ :=
      { carrier := Set.range eval
        one_mem' := ⟨0, heval_zero⟩
        mul_mem' := by
          rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
          exact ⟨c + d, heval_add c d⟩
        inv_mem' := by
          rintro _ ⟨c, rfl⟩
          refine ⟨-c, ?_⟩
          have h0 : eval (-c) * eval c = 1 := by
            rw [← heval_add, neg_add_cancel, heval_zero]
          exact eq_inv_of_mul_eq_one_left h0 }
    have hH_top : H = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : y.1 ∈ Subgroup.closure (S : Set (TruncPolyRing F m)ˣ) := y.2
      let H' : Subgroup (TruncPolyRing F m)ˣ := Subgroup.map Γ.subtype H
      suffices y.1 ∈ H' by
        rcases this with ⟨z, hz, hzy⟩
        have : z = y := Subtype.ext hzy
        rwa [← this]
      have hle : Γ ≤ H' := by
        rw [Subgroup.closure_le]
        intro g hg
        refine ⟨⟨g, Subgroup.subset_closure hg⟩, ?_, rfl⟩
        refine ⟨Pi.single ⟨g, hg⟩ (1 : ZMod N), ?_⟩
        have hgN : (⟨g, Subgroup.subset_closure hg⟩ : Γ) ^ N = 1 := by
          ext
          simpa using congrArg Units.val (hpowN g hg)
        simp only [eval]
        rw [Finset.prod_eq_single ⟨g, hg⟩]
        · simp only [Pi.single_eq_same]
          by_cases hN1 : N = 1
          · have hg1 : (⟨g, Subgroup.subset_closure hg⟩ : Γ) = 1 := by
              rw [hN1, pow_one] at hgN
              exact hgN
            rw [hg1, one_pow]
          · have : Fact (1 < N) := ⟨by omega⟩
            rw [ZMod.val_one, pow_one]
        · intro x _ hx
          simp [Pi.single_eq_of_ne hx]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      exact hle hy
    intro y
    have : y ∈ H := hH_top ▸ Subgroup.mem_top y
    exact this
  calc
    Nat.card Γ ≤ Nat.card (S → ZMod N) := Nat.card_le_card_of_surjective eval hsurj
    _ = N ^ S.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_coe]

/-- Strict upper bound `Nat.card Γ < (p * m) ^ S.card` for `r ≥ 1`, `m ≥ 1`. -/
theorem theorem1_6_frobenius_slope_collapse_card_lt {F : Type*} [CommRing F] (p : ℕ)
    [Fact p.Prime] [CharP F p] (m : ℕ) (hm : 1 ≤ m)
    (S : Finset (TruncPolyRing F m)ˣ) (hS_pos : 0 < S.card)
    (hS : ∀ g ∈ S, ∃ h : TruncPolyRing F m, (g : TruncPolyRing F m) = 1 + uVar F m * h) :
    Nat.card (Subgroup.closure (S : Set (TruncPolyRing F m)ˣ)) < (p * m) ^ S.card := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  exact lt_of_le_of_lt (theorem1_6_frobenius_slope_collapse_card p m S hS)
    (Nat.pow_lt_pow_left (pow_clog_lt_mul hp hm) (Nat.ne_of_gt hS_pos))

/-- **Theorem 1.6 (Step 4 — Zero Upper Box Dimension Asymptotic)**:
For every `r : ℕ`, `p ≥ 1`, and `q ≥ 2`,
`lim_{m → ∞} (r * log (p * m)) / (m * log q) = 0`. -/
theorem theorem1_6_box_dim_zero (r p q : ℕ) (hp : 0 < p) (hq : 2 ≤ q) :
    Filter.Tendsto
      (fun m : ℕ => ((r : ℝ) * Real.log ((p : ℝ) * (m : ℝ))) / ((m : ℝ) * Real.log (q : ℝ)))
      Filter.atTop (nhds 0) := by
  have _hq_log_pos : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hq))
  have hlogm : Filter.Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun m : ℕ => Real.log (p : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Filter.Tendsto
      (fun m : ℕ => ((r : ℝ) / Real.log (q : ℝ)) *
        (Real.log (p : ℝ) / (m : ℝ) + Real.log (m : ℝ) / (m : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 := (hinv.add hlogm).const_mul ((r : ℝ) / Real.log (q : ℝ))
    simpa using h0
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with m hm
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Real.log_mul hp_pos.ne' hm_pos.ne']
  ring

/-! ## Part 2a: Theorem 1.5 — Counterexample 1 (Ramified Subfield Gap in `𝔽₂[[t]]`) -/

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

/-- Squaring a formal power series over `𝔽₂` doubles exponents:
`coeff n (f^2) = coeff (n/2) f` if `n` is even, and `0` if `n` is odd. -/
lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) =
      if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal n) (fun p => p.1 = p.2)]
  have hoff :
      ∑ p ∈ (Finset.antidiagonal n).filter (fun p => ¬ p.1 = p.2),
        PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = 0 := by
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p _
      rw [mul_comm (PowerSeries.coeff p.2 f)]
      exact zmod2_add_self _
    · intro p hp _
      simp only [Finset.mem_filter] at hp
      intro heq
      exact hp.2 (congrArg Prod.fst heq).symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
      exact ⟨by omega, Ne.symm hp.2⟩
    · intro p _
      rfl
  rw [hoff, add_zero]
  split_ifs with heven
  · have hfilt :
        (Finset.antidiagonal n).filter (fun p => p.1 = p.2) = {(n / 2, n / 2)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, rfl⟩
        omega
      · rintro ⟨rfl, rfl⟩
        omega
    rw [hfilt, Finset.sum_singleton]
    exact zmod2_mul_self _
  · have hfilt : (Finset.antidiagonal n).filter (fun p => p.1 = p.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ⟨a, b⟩ hab heq
      simp only [Finset.mem_antidiagonal] at hab
      dsimp only at heq
      omega
    rw [hfilt, Finset.sum_empty]

lemma coeff_mul_X_pow_zmod2 (f : PowerSeries (ZMod 2)) (n r : ℕ) :
    PowerSeries.coeff n (f * (PowerSeries.X : PowerSeries (ZMod 2)) ^ r) =
      if r ≤ n then PowerSeries.coeff (n - r) f else 0 := by
  rw [PowerSeries.coeff_mul]
  split_ifs with hrn
  · rw [Finset.sum_eq_single (n - r, r)]
    · rw [PowerSeries.coeff_X_pow_self, mul_one]
    · intro ⟨a, b⟩ hab hne
      simp only [Finset.mem_antidiagonal] at hab
      have hb : b ≠ r := by
        intro hbr
        apply hne
        ext <;> omega
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h => absurd h hb), mul_zero]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_antidiagonal]
      omega
  · refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
    simp only [Finset.mem_antidiagonal] at hab
    have hb : b ≠ r := by omega
    rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h => absurd h hb), mul_zero]

/-- Indicator coefficients for the Artin–Schreier power series `c(t) = ∑_{k=0}^∞ t^{2^k}`. -/
noncomputable def artinSchreierCoeff (n : ℕ) : ZMod 2 :=
  by classical exact if ∃ k : ℕ, n = 2 ^ k then 1 else 0

/-- The Artin–Schreier root `c(t) = ∑_{k=0}^∞ t^{2^k} ∈ 𝔽₂[[t]]` solving `c^2 + c = t`. -/
noncomputable def cArtin : PowerSeries (ZMod 2) :=
  PowerSeries.mk artinSchreierCoeff

lemma cArtin_sq_add_self : cArtin ^ 2 + cArtin = (PowerSeries.X : PowerSeries (ZMod 2)) := by
  classical
  ext n
  rw [map_add, coeff_sq_zmod2, PowerSeries.coeff_X]
  simp only [cArtin, PowerSeries.coeff_mk, artinSchreierCoeff]
  by_cases hn0 : n = 0
  · subst hn0
    have hno : ¬ ∃ k : ℕ, (0 : ℕ) = 2 ^ k := by
      rintro ⟨k, hk⟩
      exact absurd hk.symm (pow_ne_zero k (by decide))
    simp [hno]
  · by_cases hn1 : n = 1
    · subst hn1
      have hyes : ∃ k : ℕ, (1 : ℕ) = 2 ^ k := ⟨0, rfl⟩
      simp [hyes]
    · by_cases heven : n % 2 = 0
      · have hiff : (∃ k : ℕ, n / 2 = 2 ^ k) ↔ (∃ k : ℕ, n = 2 ^ k) := by
          constructor
          · rintro ⟨k, hk⟩
            exact ⟨k + 1, by rw [pow_succ']; omega⟩
          · rintro ⟨k, hk⟩
            cases k with
            | zero => simp at hk; exact absurd hk hn1
            | succ j => exact ⟨j, by rw [pow_succ'] at hk; omega⟩
        simp only [heven, ↓reduceIte, hn1, hiff]
        split_ifs <;> decide
      · have hno : ¬ ∃ k : ℕ, n = 2 ^ k := by
          rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; exact hn1 hk
          | succ j => rw [pow_succ'] at hk; omega
        simp [heven, hn1, hno]

/-- Indicator coefficients for `c(t^2) = ∑_{k=0}^∞ t^{2^{k+1}} ∈ 𝔽₂[[t^2]]`. -/
noncomputable def artinSchreierEvenCoeff (n : ℕ) : ZMod 2 :=
  by classical exact if ∃ k : ℕ, n = 2 ^ (k + 1) then 1 else 0

/-- The even Artin–Schreier root `c(t^2) = ∑_{k=0}^∞ t^{2^{k+1}} ∈ 𝔽₂[[t^2]]`. -/
noncomputable def cEven : PowerSeries (ZMod 2) :=
  PowerSeries.mk artinSchreierEvenCoeff

lemma cEven_sq_add_self : cEven ^ 2 + cEven = (PowerSeries.X : PowerSeries (ZMod 2)) ^ 2 := by
  classical
  ext n
  rw [map_add, coeff_sq_zmod2, PowerSeries.coeff_X_pow]
  simp only [cEven, PowerSeries.coeff_mk, artinSchreierEvenCoeff]
  by_cases hn2 : n = 2
  · subst hn2
    have hno1 : ¬ ∃ k : ℕ, (1 : ℕ) = 2 ^ (k + 1) := by
      rintro ⟨k, hk⟩
      have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 2
      omega
    have hyes2 : ∃ k : ℕ, (2 : ℕ) = 2 ^ (k + 1) := ⟨0, rfl⟩
    simp [hno1, hyes2]
  · by_cases heven : n % 2 = 0
    · have hiff : (∃ k : ℕ, n / 2 = 2 ^ (k + 1)) ↔ (∃ k : ℕ, n = 2 ^ (k + 1)) := by
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [pow_succ']; omega⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; exact absurd hk hn2
          | succ j => exact ⟨j, by rw [pow_succ'] at hk; omega⟩
      simp only [heven, ↓reduceIte, hn2, hiff]
      split_ifs <;> decide
    · have hno : ¬ ∃ k : ℕ, n = 2 ^ (k + 1) := by
        rintro ⟨k, hk⟩
        rw [pow_succ'] at hk
        omega
      simp [heven, hn2, hno]

lemma cEven_odd_coeff_zero (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) cEven = 0 := by
  classical
  simp only [cEven, PowerSeries.coeff_mk, artinSchreierEvenCoeff]
  have hno : ¬ ∃ j : ℕ, 2 * k + 1 = 2 ^ (j + 1) := by
    rintro ⟨j, hj⟩
    rw [pow_succ'] at hj
    omega
  simp [hno]

/-- The 3 digits `D = {0, 1, c(t^2)} ⊂ 𝔽₂[[t^2]]` of Counterexample 1. -/
noncomputable def digit1 : Fin 3 → PowerSeries (ZMod 2)
  | 0 => 0
  | 1 => 1
  | 2 => cEven

lemma digit1_odd_coeff_zero (i : Fin 3) (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) (digit1 i) = 0 := by
  fin_cases i
  · simp [digit1]
  · simp [digit1, PowerSeries.coeff_one]
  · exact cEven_odd_coeff_zero k

lemma digit1_injective : Function.Injective digit1 := by
  classical
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exfalso
  · have h0 := congrArg (PowerSeries.coeff 0) hab
    simp [digit1, PowerSeries.coeff_one] at h0
  · have h2 := congrArg (PowerSeries.coeff 2) hab
    have hyes : ∃ k : ℕ, (2 : ℕ) = 2 ^ (k + 1) := ⟨0, rfl⟩
    simp [digit1, cEven, PowerSeries.coeff_mk, artinSchreierEvenCoeff, hyes] at h2
  · have h0 := congrArg (PowerSeries.coeff 0) hab
    simp [digit1, PowerSeries.coeff_one] at h0
  · have h0 := congrArg (PowerSeries.coeff 0) hab
    have hno : ¬ ∃ k : ℕ, (0 : ℕ) = 2 ^ (k + 1) := by
      rintro ⟨k, hk⟩
      exact absurd hk.symm (pow_ne_zero _ (by decide))
    simp [digit1, PowerSeries.coeff_one, cEven, PowerSeries.coeff_mk, artinSchreierEvenCoeff,
      hno] at h0
  · have h2 := congrArg (PowerSeries.coeff 2) hab
    have hyes : ∃ k : ℕ, (2 : ℕ) = 2 ^ (k + 1) := ⟨0, rfl⟩
    simp [digit1, cEven, PowerSeries.coeff_mk, artinSchreierEvenCoeff, hyes] at h2
  · have h0 := congrArg (PowerSeries.coeff 0) hab
    have hno : ¬ ∃ k : ℕ, (0 : ℕ) = 2 ^ (k + 1) := by
      rintro ⟨k, hk⟩
      exact absurd hk.symm (pow_ne_zero _ (by decide))
    simp [digit1, PowerSeries.coeff_one, cEven, PowerSeries.coeff_mk, artinSchreierEvenCoeff,
      hno] at h0

/-- Word evaluation `x_w = ∑_{j=0}^{n-1} d_{w_j} t^{2j} ∈ 𝔽₂[[t]]` for Counterexample 1. -/
noncomputable def wordVal1 {n : ℕ} (w : Fin n → Fin 3) : PowerSeries (ZMod 2) :=
  ∑ j : Fin n, digit1 (w j) * (PowerSeries.X : PowerSeries (ZMod 2)) ^ (2 * j.val)

/-- Every Counterexample-1 word lies strictly inside the even subring `𝔽₂[[t^2]]`
(all odd-index coefficients vanish identically). -/
lemma wordVal1_odd_coeff_zero {n : ℕ} (w : Fin n → Fin 3) (k : ℕ) :
    PowerSeries.coeff (2 * k + 1) (wordVal1 w) = 0 := by
  rw [wordVal1, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_mul_X_pow_zmod2]
  split_ifs with hle
  · have hodd : 2 * k + 1 - 2 * j.val = 2 * (k - j.val) + 1 := by omega
    rw [hodd]
    exact digit1_odd_coeff_zero (w j) (k - j.val)
  · rfl

/-- Scale-`M` truncation `f mod t^M`, viewed as its coefficient vector in `𝔽₂^M`. -/
noncomputable def truncPS (M : ℕ) (f : PowerSeries (ZMod 2)) : Fin M → ZMod 2 :=
  fun i => PowerSeries.coeff i.val f

/-- Image of all length-`n` words of Counterexample 1 modulo `t^{2m}`. -/
noncomputable def wordImage1 (n m : ℕ) : Finset (Fin (2 * m) → ZMod 2) :=
  by classical exact Finset.univ.image (fun w : Fin n → Fin 3 => truncPS (2 * m) (wordVal1 w))

/-- The even-coordinate subspace `{v ∈ 𝔽₂^{2m} | v_{2k+1} = 0}` of `𝔽₂^{2m}`. -/
def evenTruncSet (m : ℕ) : Finset (Fin (2 * m) → ZMod 2) :=
  Finset.univ.filter (fun v => ∀ i : Fin (2 * m), i.val % 2 = 1 → v i = 0)

lemma evenTruncSet_card (m : ℕ) : (evenTruncSet m).card = 2 ^ m := by
  have hbij : (evenTruncSet m).card = Fintype.card (Fin m → ZMod 2) := by
    refine Finset.card_bij
      (fun (v : Fin (2 * m) → ZMod 2) _ => fun j : Fin m => v ⟨2 * j.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [evenTruncSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      funext i
      by_cases hodd : i.val % 2 = 1
      · rw [hv₁ i hodd, hv₂ i hodd]
      · have hi : 2 * (i.val / 2) = i.val := by omega
        have hval := congrFun heq ⟨i.val / 2, by omega⟩
        dsimp only at hval
        convert hval using 2 <;> exact Fin.ext hi.symm
    · intro u _
      refine ⟨fun i => if h : i.val % 2 = 0 then u ⟨i.val / 2, by omega⟩ else 0, ?_, ?_⟩
      · simp only [evenTruncSet, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hodd
        have : ¬ i.val % 2 = 0 := by omega
        simp [this]
      · funext j
        have hev : (2 * j.val) % 2 = 0 := by omega
        have hdiv : (2 * j.val) / 2 = j.val := by omega
        simp only [hev, ↓reduceDIte]
        exact congrArg u (Fin.ext hdiv)
  rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma wordImage1_card_le (n m : ℕ) : (wordImage1 n m).card ≤ 2 ^ m := by
  classical
  rw [← evenTruncSet_card m]
  refine Finset.card_le_card ?_
  intro v hv
  simp only [wordImage1, Finset.mem_image, Finset.mem_univ, true_and] at hv
  rcases hv with ⟨w, rfl⟩
  simp only [evenTruncSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i hodd
  have hi : i.val = 2 * (i.val / 2) + 1 := by omega
  change PowerSeries.coeff i.val (wordVal1 w) = 0
  rw [hi]
  exact wordVal1_odd_coeff_zero w (i.val / 2)

/-- **Theorem 1.5 — Counterexample 1 (Ramified Subfield Saturation Gap in `𝔽₂[[t]]`)**:
For `λ = t^2` and `D = {0, 1, c(t^2)}` with `c(t^2)^2 + c(t^2) = t^2`:
1. `cEven ^ 2 + cEven = X ^ 2` and the 3 digits are distinct (`Function.Injective digit1`);
2. Every word `x_w` lies in the even subring `𝔽₂[[t^2]]` (all odd coefficients vanish);
3. Modulo `t^{2m}`, all length-`n` words hit at most `2^m` residues (vs `2^{2m}` ambient),
   forcing the normalized finite-scale upper box/entropy ceiling `≤ 1/2`;
4. Strictly below similarity dimension: `1/2 < log 3 / (2 * log 2)`. -/
theorem counterexample1_ramified_subfield_gap :
    (cEven ^ 2 + cEven = (PowerSeries.X : PowerSeries (ZMod 2)) ^ 2) ∧
    Function.Injective digit1 ∧
    (∀ (n : ℕ) (w : Fin n → Fin 3) (k : ℕ),
      PowerSeries.coeff (2 * k + 1) (wordVal1 w) = 0) ∧
    (∀ n m : ℕ, (wordImage1 n m).card ≤ 2 ^ m) ∧
    (∀ n m : ℕ, 1 ≤ m →
      Real.log ((wordImage1 n m).card : ℝ) / ((2 * (m : ℝ)) * Real.log 2) ≤ 1 / 2) ∧
    ((1 : ℝ) / 2 < Real.log 3 / (2 * Real.log 2)) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨cEven_sq_add_self, digit1_injective, fun n w k => wordVal1_odd_coeff_zero w k,
    wordImage1_card_le, ?_, ?_⟩
  · intro n m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hden_pos : (0 : ℝ) < (2 * (m : ℝ)) * Real.log 2 := by positivity
    rw [div_le_iff₀ hden_pos]
    have hcard_pos : (0 : ℝ) < ((wordImage1 n m).card : ℝ) := by
      have hne : (wordImage1 n m).Nonempty := by
        classical
        refine ⟨truncPS (2 * m) (wordVal1 (fun _ : Fin n => (0 : Fin 3))), ?_⟩
        exact Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, rfl⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hcard_le : ((wordImage1 n m).card : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast wordImage1_card_le n m
    calc
      Real.log ((wordImage1 n m).card : ℝ) ≤ Real.log ((2 : ℝ) ^ m) :=
        Real.log_le_log hcard_pos hcard_le
      _ = (m : ℝ) * Real.log 2 := Real.log_pow 2 m
      _ = 1 / 2 * (2 * (m : ℝ) * Real.log 2) := by ring
  · have h23 : Real.log (2 : ℝ) < Real.log (3 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < 2 * Real.log 2)]
    linarith

/-! ## Part 2b: Theorem 1.5 — Counterexample 2 (Full-Span Saturation Gap in `𝔽₄[[t]]`) -/

/-- Alias for `𝔽₂[[t]]`. -/
abbrev F2PS : Type := PowerSeries (ZMod 2)

/-- The 4 digits `D = {(0,0), (1,0), (c,0), (0,1)} ⊂ 𝔽₂[[t]] × 𝔽₂[[t]] ≅ 𝔽₄[[t]]`
where `c = cArtin` solves `c^2 + c = t`. -/
noncomputable def digit2 : Fin 4 → F2PS × F2PS
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (cArtin, 0)
  | 3 => (0, 1)

lemma digit2_injective : Function.Injective digit2 := by
  classical
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exfalso
  · have h0 := congrArg (fun z : F2PS × F2PS => PowerSeries.coeff 0 z.1) hab
    simp [digit2, PowerSeries.coeff_one] at h0
  · have h1 := congrArg (fun z : F2PS × F2PS => PowerSeries.coeff 1 z.1) hab
    have hyes : ∃ k : ℕ, (1 : ℕ) = 2 ^ k := ⟨0, rfl⟩
    simp [digit2, cArtin, PowerSeries.coeff_mk, artinSchreierCoeff, hyes] at h1
  · have h0 := congrArg (fun z : F2PS × F2PS => PowerSeries.coeff 0 z.2) hab
    simp [digit2, PowerSeries.coeff_one] at h0
  · have h0 := congrArg (fun z : F2PS × F2PS => PowerSeries.coeff 0 z.1) hab
    simp [digit2, PowerSeries.coeff_one] at h0
  · have h0 := congrArg (fun z : F2PS × F2PS => PowerSeries.coeff 0 z.1) hab
    have hno : ¬ ∃ k : ℕ, (0 : ℕ) = 2 ^ k := by
      rintro ⟨k, hk⟩
      exact absurd hk.symm (pow_ne_zero _ (by decide))
    simp [digit2, PowerSeries.coeff_one, cArtin, PowerSeries.coeff_mk, artinSchreierCoeff,
      hno] at h0
  · have h0 := congrArg (fun z : F2PS × F2PS => PowerSeries.coeff 0 z.2) hab
    simp [digit2, PowerSeries.coeff_one] at h0
  · have h1 := congrArg (fun z : F2PS × F2PS => PowerSeries.coeff 1 z.1) hab
    have hyes : ∃ k : ℕ, (1 : ℕ) = 2 ^ k := ⟨0, rfl⟩
    simp [digit2, cArtin, PowerSeries.coeff_mk, artinSchreierCoeff, hyes] at h1
  · have h0 := congrArg (fun z : F2PS × F2PS => PowerSeries.coeff 0 z.1) hab
    have hno : ¬ ∃ k : ℕ, (0 : ℕ) = 2 ^ k := by
      rintro ⟨k, hk⟩
      exact absurd hk.symm (pow_ne_zero _ (by decide))
    simp [digit2, PowerSeries.coeff_one, cArtin, PowerSeries.coeff_mk, artinSchreierCoeff,
      hno] at h0
  · have h0 := congrArg (fun z : F2PS × F2PS => PowerSeries.coeff 0 z.2) hab
    simp [digit2, PowerSeries.coeff_one] at h0
  · have h0 := congrArg (fun z : F2PS × F2PS => PowerSeries.coeff 0 z.2) hab
    simp [digit2, PowerSeries.coeff_one] at h0
  · have h0 := congrArg (fun z : F2PS × F2PS => PowerSeries.coeff 0 z.2) hab
    simp [digit2, PowerSeries.coeff_one] at h0
  · have h0 := congrArg (fun z : F2PS × F2PS => PowerSeries.coeff 0 z.2) hab
    simp [digit2, PowerSeries.coeff_one] at h0

/-- **Counterexample 2 (i) — Full `𝔽₂[[t]]`-span**:
`span_{𝔽₂[[t]]}(D) = 𝔽₂[[t]] × 𝔽₂[[t]]` because `(1,0), (0,1) ∈ D`. -/
theorem digit2_full_span :
    Submodule.span F2PS (Set.range digit2) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ _
  have h1 : ((1 : F2PS), (0 : F2PS)) ∈ Submodule.span F2PS (Set.range digit2) :=
    Submodule.subset_span ⟨1, rfl⟩
  have h2 : ((0 : F2PS), (1 : F2PS)) ∈ Submodule.span F2PS (Set.range digit2) :=
    Submodule.subset_span ⟨3, rfl⟩
  have hcomb := Submodule.add_mem _ (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h2)
  simpa using hcomb

/-- Probability weights `w = (333/1000, 333/1000, 333/1000, 1/1000)` for Counterexample 2. -/
noncomputable def weight2 : Fin 4 → ℝ
  | 0 => 333 / 1000
  | 1 => 333 / 1000
  | 2 => 333 / 1000
  | 3 => 1 / 1000

lemma weight2_nonneg (i : Fin 4) : 0 ≤ weight2 i := by
  fin_cases i <;> norm_num [weight2]

lemma weight2_pos (i : Fin 4) : 0 < weight2 i := by
  fin_cases i <;> norm_num [weight2]

lemma weight2_sum_one : ∑ i : Fin 4, weight2 i = 1 := by
  rw [Fin.sum_univ_four]
  norm_num [weight2]

/-- Shannon entropy (in nats) of a real-valued weight vector on a finite type. -/
noncomputable def shannonH {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a : α, Real.negMulLog (p a)

/-- Base-2 Shannon entropy (in bits) of a real-valued weight vector on a finite type. -/
noncomputable def shannonH2 {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  shannonH p / Real.log 2

/-- Binary Bernoulli weight vector on `𝔽₂` with parameter `q` on `1` and `1 - q` on `0`. -/
def bernoulliWeight (q : ℝ) : ZMod 2 → ℝ :=
  fun b => if b = 1 then q else 1 - q

/-- Binary entropy in nats: `H(q) = -(1 - q) log (1 - q) - q log q`. -/
noncomputable def bernoulliH (q : ℝ) : ℝ :=
  Real.negMulLog (1 - q) + Real.negMulLog q

/-- Binary entropy in bits: `H₂(q) = H(q) / log 2`. -/
noncomputable def bernoulliH2 (q : ℝ) : ℝ :=
  bernoulliH q / Real.log 2

lemma shannonH_bernoulliWeight (q : ℝ) :
    shannonH (bernoulliWeight q) = bernoulliH q := by
  unfold shannonH bernoulliH bernoulliWeight
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [h01]

lemma bernoulliWeight_sum_one (q : ℝ) :
    ∑ b : ZMod 2, bernoulliWeight q b = 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [bernoulliWeight, h01]

private lemma negMulLog_mul_eq (u v : ℝ) :
    Real.negMulLog (u * v) = u * Real.negMulLog v + v * Real.negMulLog u := by
  by_cases hu : u = 0
  · simp [hu, Real.negMulLog]
  · by_cases hv : v = 0
    · simp [hv, Real.negMulLog]
    · simp only [Real.negMulLog, Real.log_mul hu hv]
      ring

/-- Gibbs' inequality: every finite probability distribution `p` on `α` satisfies
`shannonH p ≤ Real.log (Fintype.card α)`. -/
lemma shannonH_le_log_card {α : Type*} [Fintype α] [Nonempty α] (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    shannonH p ≤ Real.log (Fintype.card α : ℝ) := by
  set N : ℝ := (Fintype.card α : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : shannonH p - Real.log N =
      ∑ a : α, (Real.negMulLog (p a) - p a * Real.log N) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    rfl
  have hterm : ∀ a : α, Real.negMulLog (p a) - p a * Real.log N ≤ 1 / N - p a := by
    intro a
    rcases eq_or_lt_of_le (hp a) with h0 | hpos
    · rw [← h0]
      simp only [Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hlog : Real.negMulLog (p a) - p a * Real.log N =
          p a * Real.log (1 / (N * p a)) := by
        rw [Real.negMulLog, one_div, Real.log_inv, Real.log_mul hN_pos.ne' hpos.ne']
        ring
      rw [hlog]
      have hle := Real.log_le_sub_one_of_pos (show 0 < 1 / (N * p a) by positivity)
      calc
        p a * Real.log (1 / (N * p a)) ≤ p a * (1 / (N * p a) - 1) :=
          mul_le_mul_of_nonneg_left hle hpos.le
        _ = 1 / N - p a := by
          field_simp [hN_pos.ne', hpos.ne']
  have hle_sum : shannonH p - Real.log N ≤ ∑ a : α, (1 / N - p a) := by
    rw [hsub]
    exact Finset.sum_le_sum fun a _ => hterm a
  have hrhs : ∑ a : α, (1 / N - p a) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
    field_simp [hN_pos.ne']
    ring
  linarith

/-- Chain-rule / fiber-cardinality entropy bound: for any finite probability distribution `μ` on
`X × Y` with `Y`-marginal `ν y = ∑ x, μ (x, y)`, we have
`shannonH μ ≤ shannonH ν + Real.log (Fintype.card X)`. -/
lemma shannonH_le_marginal_add_log_card {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (μ : X × Y → ℝ) (hμ : ∀ z, 0 ≤ μ z) (hsum : ∑ z, μ z = 1) :
    shannonH μ ≤ shannonH (fun y : Y => ∑ x : X, μ (x, y)) + Real.log (Fintype.card X : ℝ) := by
  let ν : Y → ℝ := fun y => ∑ x : X, μ (x, y)
  have hν_sum : ∑ y : Y, ν y = 1 := by
    simpa [ν, Fintype.sum_prod_type_right] using hsum
  have hμ_eq : shannonH μ = ∑ y : Y, ∑ x : X, Real.negMulLog (μ (x, y)) := by
    unfold shannonH
    exact Fintype.sum_prod_type_right _
  have hrhs_eq : shannonH ν + Real.log (Fintype.card X : ℝ) =
      ∑ y : Y, (Real.negMulLog (ν y) + ν y * Real.log (Fintype.card X : ℝ)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hν_sum, one_mul]
    rfl
  rw [hμ_eq, hrhs_eq]
  refine Finset.sum_le_sum fun y _ => ?_
  have hν_nonneg : 0 ≤ ν y := Finset.sum_nonneg fun x _ => hμ (x, y)
  rcases eq_or_lt_of_le hν_nonneg with hν0 | hνpos
  · have hzero : ∀ x : X, μ (x, y) = 0 := by
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hμ (x', y)).mp hν0.symm x
        (Finset.mem_univ x)
    simp [← hν0, hzero]
  · let q : X → ℝ := fun x => μ (x, y) / ν y
    have hq_nonneg : ∀ x, 0 ≤ q x := fun x => div_nonneg (hμ (x, y)) hνpos.le
    have hq_sum : ∑ x : X, q x = 1 := by
      simp only [q, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hνpos.ne'
    have hfib_eq : ∑ x : X, Real.negMulLog (μ (x, y)) =
        ν y * shannonH q + Real.negMulLog (ν y) := by
      have hstep : ∀ x : X, Real.negMulLog (μ (x, y)) =
          ν y * Real.negMulLog (q x) + q x * Real.negMulLog (ν y) := by
        intro x
        have hmul : μ (x, y) = ν y * q x := by
          dsimp only [q]
          field_simp [hνpos.ne']
        rw [hmul, negMulLog_mul_eq]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq_sum, one_mul]
      rfl
    rw [hfib_eq, add_comm]
    have hgibbs := shannonH_le_log_card q hq_nonneg hq_sum
    linarith [mul_le_mul_of_nonneg_left hgibbs hνpos.le]

/-- Product-measure entropy additivity on `α × β`. -/
lemma shannonH_prod {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ b, q b = 1) :
    shannonH (fun z : α × β => p z.1 * q z.2) = shannonH p + shannonH q := by
  unfold shannonH
  rw [Fintype.sum_prod_type]
  simp_rw [negMulLog_mul_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq,
    one_mul]
  rw [hp, one_mul, add_comm]

/-- `m`-fold i.i.d. product distribution on `Fin m → α`. -/
def prodDist {α : Type*} (m : ℕ) (q : α → ℝ) (y : Fin m → α) : ℝ :=
  ∏ k : Fin m, q (y k)

lemma prodDist_sum_one {α : Type*} [Fintype α] (m : ℕ) (q : α → ℝ) (hq : ∑ a, q a = 1) :
    ∑ y : Fin m → α, prodDist m q y = 1 := by
  unfold prodDist
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : α) => q a)]
  simp [hq]

/-- Exact additivity of Shannon entropy for `m`-fold i.i.d. product distributions. -/
lemma shannonH_prodDist {α : Type*} [Fintype α] (m : ℕ) (q : α → ℝ) (hq : ∑ a, q a = 1) :
    shannonH (prodDist m q) = (m : ℝ) * shannonH q := by
  induction m with
  | zero =>
    unfold shannonH prodDist
    simp
  | succ m ih =>
    let e : (Fin (m + 1) → α) ≃ α × (Fin m → α) :=
      { toFun := fun y => (y 0, fun j => y j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun y => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, y'⟩ => by
          ext
          · simp
          · simp }
    have hrew : shannonH (prodDist (m + 1) q) =
        shannonH (fun z : α × (Fin m → α) => q z.1 * prodDist m q z.2) := by
      unfold shannonH
      refine Fintype.sum_equiv e _ _ fun y => ?_
      congr 1
      simp only [prodDist, e, Equiv.coe_fn_mk, Fin.prod_univ_succ]
    rw [hrew, shannonH_prod q (prodDist m q) hq (prodDist_sum_one m q hq), ih]
    push_cast
    ring

/-- Product probability of a length-`m` word `w : Fin m → Fin 4` under `weight2`. -/
noncomputable def wordProb2 (m : ℕ) (w : Fin m → Fin 4) : ℝ :=
  ∏ j : Fin m, weight2 (w j)

/-- Scale-`m` partial sum for Counterexample 2 in `𝔽₂[[t]] × 𝔽₂[[t]]`. -/
noncomputable def wordVal2 {m : ℕ} (w : Fin m → Fin 4) : F2PS × F2PS :=
  (∑ j : Fin m, (digit2 (w j)).1 * (PowerSeries.X : F2PS) ^ j.val,
   ∑ j : Fin m, (digit2 (w j)).2 * (PowerSeries.X : F2PS) ^ j.val)

/-- Scale-`m` truncation of Counterexample 2 words into `𝔽₂^m × 𝔽₂^m`. -/
noncomputable def truncWord2 (m : ℕ) (w : Fin m → Fin 4) :
    (Fin m → ZMod 2) × (Fin m → ZMod 2) :=
  (truncPS m (wordVal2 w).1, truncPS m (wordVal2 w).2)

/-- Scale-`m` pushforward measure `μ_m` on `𝔽₂^m × 𝔽₂^m` for Counterexample 2. -/
noncomputable def mu2 (m : ℕ) (z : (Fin m → ZMod 2) × (Fin m → ZMod 2)) : ℝ :=
  by classical exact ∑ w : Fin m → Fin 4, if truncWord2 m w = z then wordProb2 m w else 0

/-- Projection `π_W (μ_m)` onto the second coordinate `𝔽₂^m` (quotient by `W = 𝔽₂[[t]] × {0}`). -/
noncomputable def piW_mu2 (m : ℕ) (y : Fin m → ZMod 2) : ℝ :=
  ∑ x : Fin m → ZMod 2, mu2 m (x, y)

lemma digit2_snd_eq (i : Fin 4) :
    (digit2 i).2 = if i = 3 then (1 : F2PS) else 0 := by
  fin_cases i <;> rfl

lemma truncWord2_snd (m : ℕ) (w : Fin m → Fin 4) :
    (truncWord2 m w).2 = fun k : Fin m => if w k = 3 then (1 : ZMod 2) else 0 := by
  funext k
  change PowerSeries.coeff k.val (∑ j : Fin m, (digit2 (w j)).2 * (PowerSeries.X : F2PS) ^ j.val) = _
  rw [map_sum, Finset.sum_eq_single k]
  · rw [digit2_snd_eq]
    split_ifs <;> simp
  · intro j _ hjk
    rw [digit2_snd_eq]
    have hval : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
    split_ifs <;> simp [PowerSeries.coeff_X_pow, hval]
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

lemma mu2_nonneg (m : ℕ) (z : (Fin m → ZMod 2) × (Fin m → ZMod 2)) : 0 ≤ mu2 m z := by
  classical
  unfold mu2
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun j _ => weight2_nonneg (w j)
  · exact le_rfl

lemma mu2_sum_one (m : ℕ) :
    ∑ z : (Fin m → ZMod 2) × (Fin m → ZMod 2), mu2 m z = 1 := by
  classical
  unfold mu2
  rw [Finset.sum_comm]
  have hinner : ∀ w : Fin m → Fin 4,
      (∑ z : (Fin m → ZMod 2) × (Fin m → ZMod 2),
        if truncWord2 m w = z then wordProb2 m w else 0) = wordProb2 m w := by
    intro w
    simp
  simp_rw [hinner]
  exact prodDist_sum_one m weight2 weight2_sum_one

/-- **Counterexample 2 (ii-a) — Exact Projected Measure**:
The pushforward `π_W(μ_m)` onto `𝔽₂^m` is **identically** the `m`-fold i.i.d. Bernoulli
`(999/1000, 1/1000)` product measure. -/
theorem piW_mu2_eq_bernoulli_prod (m : ℕ) :
    piW_mu2 m = prodDist m (bernoulliWeight (1 / 1000)) := by
  classical
  funext y
  unfold piW_mu2 mu2
  rw [Finset.sum_comm]
  have hinner : ∀ w : Fin m → Fin 4,
      (∑ x : Fin m → ZMod 2, if truncWord2 m w = (x, y) then wordProb2 m w else 0) =
        if (truncWord2 m w).2 = y then wordProb2 m w else 0 := by
    intro w
    by_cases hy : (truncWord2 m w).2 = y
    · simp only [hy, ↓reduceIte]
      rw [Finset.sum_eq_single (truncWord2 m w).1]
      · have _heq : truncWord2 m w = ((truncWord2 m w).1, y) := Prod.ext rfl hy
        split_ifs
        rfl
      · intro x _ hx
        have hne : truncWord2 m w ≠ (x, y) := fun h => hx (congrArg Prod.fst h).symm
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : truncWord2 m w ≠ (x, y) := fun h => hy (congrArg Prod.snd h)
      simp [hne]
  simp_rw [hinner, truncWord2_snd]
  have hprod_ite : ∀ w : Fin m → Fin 4,
      (if (fun k : Fin m => if w k = 3 then (1 : ZMod 2) else 0) = y then wordProb2 m w else 0) =
        ∏ k : Fin m, (if (if w k = 3 then (1 : ZMod 2) else 0) = y k then weight2 (w k) else 0) := by
    intro w
    by_cases hwy : (fun k : Fin m => if w k = 3 then (1 : ZMod 2) else 0) = y
    · simp only [hwy, ↓reduceIte]
      unfold wordProb2
      refine Finset.prod_congr rfl fun k _ => ?_
      have hk := congrFun hwy k
      simp [hk]
    · simp only [hwy, ↓reduceIte]
      have hex : ∃ k : Fin m, (if w k = 3 then (1 : ZMod 2) else 0) ≠ y k := by
        by_contra hall
        push Not at hall
        exact hwy (funext hall)
      rcases hex with ⟨k, hk⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  simp_rw [hprod_ite]
  rw [← Fintype.prod_sum (fun (k : Fin m) (i : Fin 4) =>
    if (if i = 3 then (1 : ZMod 2) else 0) = y k then weight2 i else 0)]
  unfold prodDist
  refine Finset.prod_congr rfl fun k _ => ?_
  have hcoord : ∀ b : ZMod 2,
      (∑ i : Fin 4, if (if i = 3 then (1 : ZMod 2) else 0) = b then weight2 i else 0) =
        bernoulliWeight (1 / 1000) b := by
    intro b
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl) with
      rfl | rfl
    · rw [Fin.sum_univ_four]
      simp [weight2, bernoulliWeight, h01, h10]
      norm_num
    · rw [Fin.sum_univ_four]
      simp [weight2, bernoulliWeight, h01]
  exact hcoord (y k)

/-- **Counterexample 2 (ii-b) — Exact Projected Entropy & Finite-Scale Ceiling**:
At every scale `m ≥ 1`:
- `shannonH2 (piW_mu2 m) = m * bernoulliH2 (1 / 1000)`,
- `shannonH (mu2 m) / (m * Real.log 4) ≤ 1 / 2 + (1 / 2) * bernoulliH2 (1 / 1000)`. -/
theorem counterexample2_finite_scale_ceiling (m : ℕ) (hm : 1 ≤ m) :
    shannonH2 (piW_mu2 m) = (m : ℝ) * bernoulliH2 (1 / 1000) ∧
    shannonH (mu2 m) / ((m : ℝ) * Real.log 4) ≤ 1 / 2 + (1 / 2) * bernoulliH2 (1 / 1000) := by
  have hprojH : shannonH (piW_mu2 m) = (m : ℝ) * bernoulliH (1 / 1000) := by
    rw [piW_mu2_eq_bernoulli_prod,
      shannonH_prodDist m (bernoulliWeight (1 / 1000)) (bernoulliWeight_sum_one _),
      shannonH_bernoulliWeight]
  refine ⟨?_, ?_⟩
  · unfold shannonH2 bernoulliH2
    rw [hprojH]
    ring
  · have hchain := shannonH_le_marginal_add_log_card (mu2 m) (mu2_nonneg m) (mu2_sum_one m)
    change shannonH (mu2 m) ≤ shannonH (piW_mu2 m) + Real.log (Fintype.card (Fin m → ZMod 2) : ℝ) at hchain
    have hcard : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      norm_cast
    rw [hprojH, hcard, Real.log_pow] at hchain
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      norm_num
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hden_pos : (0 : ℝ) < (m : ℝ) * Real.log 4 := by
      rw [hlog4]; positivity
    rw [div_le_iff₀ hden_pos, hlog4]
    unfold bernoulliH2
    have hmul : (1 / 2 + 1 / 2 * (bernoulliH (1 / 1000) / Real.log 2)) *
        ((m : ℝ) * (2 * Real.log 2)) =
        (m : ℝ) * bernoulliH (1 / 1000) + (m : ℝ) * Real.log 2 := by
      field_simp [hlog2_pos.ne']
      ring
    linarith

/-- **Counterexample 2 (iii) — Exact Strict Gap Below Similarity Dimension (and `s_sim < 1`)**:
`1 / 2 + (1 / 2) * H₂(1/1000) < H₂(333/1000, 333/1000, 333/1000, 1/1000) / 2 < 1`. -/
theorem counterexample2_strict_gap :
    1 / 2 + (1 / 2) * bernoulliH2 (1 / 1000) < shannonH2 weight2 / 2 ∧
    shannonH2 weight2 / 2 < 1 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · -- Exact cancellation of the `(1/1000) log (1/1000)` term leaves `2 ^ 1000 < 3 ^ 999`.
    have hdiff : shannonH weight2 - bernoulliH (1 / 1000) = (999 / 1000 : ℝ) * Real.log 3 := by
      unfold shannonH bernoulliH
      rw [Fin.sum_univ_four]
      simp only [weight2, Real.negMulLog]
      have hdiv : Real.log (999 / 1000 : ℝ) - Real.log (333 / 1000 : ℝ) = Real.log 3 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        congr 1
        norm_num
      have h1 : (1 : ℝ) - 1 / 1000 = 999 / 1000 := by norm_num
      rw [h1]
      linarith
    have hpow : (2 : ℝ) ^ (1000 : ℕ) < (3 : ℝ) ^ (999 : ℕ) := by
      calc
        (2 : ℝ) ^ (1000 : ℕ) = ((2 : ℝ) ^ (10 : ℕ)) ^ (100 : ℕ) := by rw [← pow_mul]
        _ < ((3 : ℝ) ^ (7 : ℕ)) ^ (100 : ℕ) :=
          pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)
        _ = (3 : ℝ) ^ (700 : ℕ) := by rw [← pow_mul]
        _ < (3 : ℝ) ^ (999 : ℕ) := pow_lt_pow_right₀ (by norm_num) (by decide)
    have hlog_ineq : (1000 : ℝ) * Real.log 2 < (999 : ℝ) * Real.log 3 := by
      have hlt := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1000 : ℕ)) hpow
      rw [Real.log_pow, Real.log_pow] at hlt
      exact_mod_cast hlt
    have hnats : Real.log 2 + bernoulliH (1 / 1000) < shannonH weight2 := by
      linarith
    unfold bernoulliH2 shannonH2
    rw [show (1 / 2 + 1 / 2 * (bernoulliH (1 / 1000) / Real.log 2)) =
        (Real.log 2 + bernoulliH (1 / 1000)) / (2 * Real.log 2) by
      field_simp [hlog2_pos.ne']]
    rw [show (shannonH weight2 / Real.log 2 / 2) =
        shannonH weight2 / (2 * Real.log 2) by
      field_simp [hlog2_pos.ne']]
    exact div_lt_div_of_pos_right hnats (by positivity)
  · -- Strict Gibbs inequality on the non-uniform 4-point distribution `weight2`.
    have hgibbs_strict : shannonH weight2 < Real.log (4 : ℝ) := by
      have hsub : shannonH weight2 - Real.log (4 : ℝ) =
          ∑ i : Fin 4, (Real.negMulLog (weight2 i) - weight2 i * Real.log (4 : ℝ)) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, weight2_sum_one, one_mul]
        rfl
      have hterm_le : ∀ i : Fin 4,
          Real.negMulLog (weight2 i) - weight2 i * Real.log (4 : ℝ) ≤ 1 / 4 - weight2 i := by
        intro i
        have hpos := weight2_pos i
        have hlog : Real.negMulLog (weight2 i) - weight2 i * Real.log (4 : ℝ) =
            weight2 i * Real.log (1 / (4 * weight2 i)) := by
          rw [Real.negMulLog, one_div, Real.log_inv, Real.log_mul (by norm_num) hpos.ne']
          ring
        rw [hlog]
        have hle := Real.log_le_sub_one_of_pos (show 0 < 1 / (4 * weight2 i) by positivity)
        calc
          weight2 i * Real.log (1 / (4 * weight2 i)) ≤
              weight2 i * (1 / (4 * weight2 i) - 1) :=
            mul_le_mul_of_nonneg_left hle hpos.le
          _ = 1 / 4 - weight2 i := by
            field_simp [hpos.ne']
      have hterm_lt3 :
          Real.negMulLog (weight2 3) - weight2 3 * Real.log (4 : ℝ) < 1 / 4 - weight2 3 := by
        have hpos := weight2_pos 3
        have hlog : Real.negMulLog (weight2 3) - weight2 3 * Real.log (4 : ℝ) =
            weight2 3 * Real.log (1 / (4 * weight2 3)) := by
          rw [Real.negMulLog, one_div, Real.log_inv, Real.log_mul (by norm_num) hpos.ne']
          ring
        rw [hlog]
        have hne1 : (1 : ℝ) / (4 * weight2 3) ≠ 1 := by norm_num [weight2]
        have hlt := Real.log_lt_sub_one_of_pos (show 0 < 1 / (4 * weight2 3) by positivity) hne1
        calc
          weight2 3 * Real.log (1 / (4 * weight2 3)) <
              weight2 3 * (1 / (4 * weight2 3) - 1) :=
            mul_lt_mul_of_pos_left hlt hpos
          _ = 1 / 4 - weight2 3 := by
            field_simp [hpos.ne']
      have hsum_lt : ∑ i : Fin 4, (Real.negMulLog (weight2 i) - weight2 i * Real.log (4 : ℝ)) <
          ∑ i : Fin 4, (1 / 4 - weight2 i) :=
        Finset.sum_lt_sum (fun i _ => hterm_le i) ⟨3, Finset.mem_univ 3, hterm_lt3⟩
      have hrhs0 : ∑ i : Fin 4, (1 / 4 - weight2 i) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          weight2_sum_one]
        norm_num
      linarith
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      norm_num
    unfold shannonH2
    rw [div_lt_one (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ hlog2_pos]
    linarith

/-- **Theorem 1.5 — Counterexample 2 (Full-Span Saturation Gap in `𝔽₄[[t]]`)**:
On `K = 𝔽₂[[t]] × 𝔽₂[[t]] ≅ 𝔽₄[[t]]` with `λ = t`, `W = 𝔽₂[[t]] × {0}`, digits
`D = {(0,0), (1,0), (c,0), (0,1)}` (`c^2 + c = t`), and weights
`w = (333/1000, 333/1000, 333/1000, 1/1000)`:
1. `c^2 + c = t` and the 4 digits are distinct (`Function.Injective digit2`);
2. **Full `𝔽₂[[t]]`-span**: `span_{𝔽₂[[t]]}(D) = 𝔽₂[[t]] × 𝔽₂[[t]]`;
3. **Exact projection**: `π_W(μ_m)` is the `m`-fold i.i.d. Bernoulli `(999/1000, 1/1000)` measure,
   with exact projected entropy `m * H₂(1/1000)` and finite-scale ceiling
   `H(μ_m) / (m log 4) ≤ 1/2 + (1/2) H₂(1/1000)` at every scale `m ≥ 1`;
4. **Strict gap vs similarity dimension**:
   `1/2 + (1/2) H₂(1/1000) < H₂(w) / 2 = s_sim < 1`. -/
theorem counterexample2_full_span_saturation_gap :
    (cArtin ^ 2 + cArtin = (PowerSeries.X : F2PS)) ∧
    Function.Injective digit2 ∧
    (Submodule.span F2PS (Set.range digit2) = ⊤) ∧
    (∀ m : ℕ, piW_mu2 m = prodDist m (bernoulliWeight (1 / 1000))) ∧
    (∀ m : ℕ, 1 ≤ m →
      shannonH2 (piW_mu2 m) = (m : ℝ) * bernoulliH2 (1 / 1000) ∧
      shannonH (mu2 m) / ((m : ℝ) * Real.log 4) ≤ 1 / 2 + (1 / 2) * bernoulliH2 (1 / 1000)) ∧
    (1 / 2 + (1 / 2) * bernoulliH2 (1 / 1000) < shannonH2 weight2 / 2 ∧
      shannonH2 weight2 / 2 < 1) :=
  ⟨cArtin_sq_add_self, digit2_injective, digit2_full_span, piW_mu2_eq_bernoulli_prod,
    counterexample2_finite_scale_ceiling, counterexample2_strict_gap⟩

/-! ## Part 2c: Exact `c₀ = 2` Exponential Separation for Counterexamples 1 & 2 -/

private lemma ps_zmod2_add_sq (f g : F2PS) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  have h : (f + g) ^ 2 = f ^ 2 + g ^ 2 + (2 : F2PS) * (f * g) := by ring
  rw [h, two_eq_zero_powerSeries_zmod2, zero_mul, add_zero]

private lemma ps_zmod2_sum_sq {ι : Type*} (s : Finset ι) (f : ι → F2PS) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ps_zmod2_add_sq, ih]

private lemma ps_zmod2_C_sq (a : ZMod 2) : (PowerSeries.C a : F2PS) ^ 2 = PowerSeries.C a := by
  rw [sq, ← map_mul, zmod2_mul_self]

/-- In characteristic 2, `c(t^2) = c(t)^2`. -/
lemma cEven_eq_cArtin_sq : cEven = cArtin ^ 2 := by
  classical
  ext m
  rw [coeff_sq_zmod2]
  simp only [cEven, cArtin, PowerSeries.coeff_mk, artinSchreierEvenCoeff, artinSchreierCoeff]
  by_cases heven : m % 2 = 0
  · have hiff : (∃ k : ℕ, m = 2 ^ (k + 1)) ↔ (∃ k : ℕ, m / 2 = 2 ^ k) := by
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, by rw [pow_succ'] at hk; omega⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, by rw [pow_succ']; omega⟩
    simp only [heven, ↓reduceIte, hiff]
  · have hno : ¬ ∃ k : ℕ, m = 2 ^ (k + 1) := by
      rintro ⟨k, hk⟩
      rw [pow_succ'] at hk
      omega
    simp [heven, hno]

private lemma poly_sum_monomial_coe {n : ℕ} (c : Fin n → ZMod 2) :
    ((∑ j : Fin n, Polynomial.monomial j.val (c j) : Polynomial (ZMod 2)) : F2PS) =
      ∑ j : Fin n, PowerSeries.C (c j) * (PowerSeries.X : F2PS) ^ j.val := by
  ext m
  rw [Polynomial.coeff_coe, ← Polynomial.lcoeff_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, coeff_mul_X_pow_zmod2, PowerSeries.coeff_C]
  by_cases hjm : j.val = m
  · simp [hjm]
  · by_cases hle : j.val ≤ m
    · have hne0 : m - j.val ≠ 0 := by omega
      simp [hjm, hle, hne0]
    · simp [hjm, hle]

private lemma poly_sum_monomial_natDegree_lt {n : ℕ} (hn : 0 < n) (c : Fin n → ZMod 2) :
    (∑ j : Fin n, Polynomial.monomial j.val (c j) : Polynomial (ZMod 2)).natDegree < n := by
  have hle : (∑ j : Fin n, Polynomial.monomial j.val (c j) : Polynomial (ZMod 2)).natDegree ≤
      n - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    have hne : j.val ≠ N := by omega
    simp [hne]
  omega

private lemma poly_sum_monomial_coeff {n : ℕ} (c : Fin n → ZMod 2) (k : Fin n) :
    (∑ j : Fin n, Polynomial.monomial j.val (c j) : Polynomial (ZMod 2)).coeff k.val = c k := by
  rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single k]
  · simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  · intro j _ hjk
    have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hne]
  · intro hnot
    exact absurd (Finset.mem_univ k) hnot

/-- **Counterexample 1 — Exact `c₀ = 2` Exponential Separation**:
For any two distinct length-`n` words `w ≠ w'` in Counterexample 1 (`λ = t^2`, `|λ| = q^{-2}`),
`(wordVal1 w - wordVal1 w').order ≤ 4 * n - 2` (in particular `< 4 * n`), obtained directly from
`artin_schreier_norm_separation` via `cEven = cArtin ^ 2`. -/
theorem counterexample1_exponential_separation {n : ℕ} {w w' : Fin n → Fin 3} (hne : w ≠ w') :
    (wordVal1 w - wordVal1 w').order ≤ (4 * n - 2 : ℕ) := by
  have hex : ∃ j : Fin n, w j ≠ w' j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j₀)
  let a1 : Fin 3 → ZMod 2 := fun i => if i = 1 then 1 else 0
  let b1 : Fin 3 → ZMod 2 := fun i => if i = 2 then 1 else 0
  have hdigit1 : ∀ i : Fin 3, digit1 i = PowerSeries.C (a1 i) + PowerSeries.C (b1 i) * cEven := by
    intro i
    fin_cases i <;> simp [digit1, a1, b1]
  let A : Polynomial (ZMod 2) := ∑ j : Fin n, Polynomial.monomial j.val (a1 (w j) - a1 (w' j))
  let B : Polynomial (ZMod 2) := ∑ j : Fin n, Polynomial.monomial j.val (b1 (w j) - b1 (w' j))
  have hA_deg : A.natDegree < n := poly_sum_monomial_natDegree_lt hn _
  have hB_deg : B.natDegree < n := poly_sum_monomial_natDegree_lt hn _
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    have hpair_ne : a1 (w j₀) - a1 (w' j₀) ≠ 0 ∨ b1 (w j₀) - b1 (w' j₀) ≠ 0 := by
      generalize h1 : w j₀ = x at hj₀ ⊢
      generalize h2 : w' j₀ = y at hj₀ ⊢
      fin_cases x <;> fin_cases y <;> simp [a1, b1] at hj₀ ⊢
    rcases hpair_ne with ha | hb
    · left
      intro hA0
      have hc := congrArg (fun P : Polynomial (ZMod 2) => P.coeff j₀.val) hA0
      rw [poly_sum_monomial_coeff, Polynomial.coeff_zero] at hc
      exact ha hc
    · right
      intro hB0
      have hc := congrArg (fun P : Polynomial (ZMod 2) => P.coeff j₀.val) hB0
      rw [poly_sum_monomial_coeff, Polynomial.coeff_zero] at hc
      exact hb hc
  have hdiff_eq : wordVal1 w - wordVal1 w' = ((A : F2PS) + (B : F2PS) * cArtin) ^ 2 := by
    rw [ps_zmod2_add_sq, mul_pow, ← cEven_eq_cArtin_sq,
      poly_sum_monomial_coe, poly_sum_monomial_coe,
      ps_zmod2_sum_sq, ps_zmod2_sum_sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    unfold wordVal1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow, ps_zmod2_C_sq, ps_zmod2_C_sq, ← pow_mul, mul_comm j.val 2,
      hdigit1 (w j), hdigit1 (w' j), map_sub, map_sub]
    ring
  have hsep : ((A : F2PS) + (B : F2PS) * cArtin).order ≤ (2 * n - 1 : ℕ) :=
    artin_schreier_norm_separation cArtin_sq_add_self hA_deg hB_deg hAB
  rw [hdiff_eq, PowerSeries.order_pow]
  calc
    2 • ((A : F2PS) + (B : F2PS) * cArtin).order ≤ 2 • ((2 * n - 1 : ℕ) : ℕ∞) :=
      nsmul_le_nsmul_right hsep 2
    _ = ((4 * n - 2 : ℕ) : ℕ∞) := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, show 2 * (2 * n - 1) = 4 * n - 2 by omega]

/-- **Counterexample 2 — Exact `c₀ = 2` Exponential Separation**:
For any two distinct length-`n` words `w ≠ w'` in Counterexample 2 (`λ = t`, represented in
`𝔽₂[[t]] × 𝔽₂[[t]] ≅ 𝔽₄[[t]]`),
`min ((wordVal2 w).1 - (wordVal2 w').1).order ((wordVal2 w).2 - (wordVal2 w').2).order ≤ 2 * n - 1`,
wired directly to `poly_order_le_natDegree` and `artin_schreier_norm_separation`. -/
theorem counterexample2_exponential_separation {n : ℕ} {w w' : Fin n → Fin 4} (hne : w ≠ w') :
    min ((wordVal2 w).1 - (wordVal2 w').1).order ((wordVal2 w).2 - (wordVal2 w').2).order ≤
      (2 * n - 1 : ℕ) := by
  have hex : ∃ j : Fin n, w j ≠ w' j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j₀)
  let a2 : Fin 4 → ZMod 2 := fun i => if i = 1 then 1 else 0
  let b2 : Fin 4 → ZMod 2 := fun i => if i = 2 then 1 else 0
  let c2 : Fin 4 → ZMod 2 := fun i => if i = 3 then 1 else 0
  have hdigit2_1 : ∀ i : Fin 4,
      (digit2 i).1 = PowerSeries.C (a2 i) + PowerSeries.C (b2 i) * cArtin := by
    intro i
    fin_cases i <;> simp [digit2, a2, b2]
  have hdigit2_2 : ∀ i : Fin 4, (digit2 i).2 = PowerSeries.C (c2 i) := by
    intro i
    fin_cases i <;> simp [digit2, c2]
  let A : Polynomial (ZMod 2) := ∑ j : Fin n, Polynomial.monomial j.val (a2 (w j) - a2 (w' j))
  let B : Polynomial (ZMod 2) := ∑ j : Fin n, Polynomial.monomial j.val (b2 (w j) - b2 (w' j))
  let C : Polynomial (ZMod 2) := ∑ j : Fin n, Polynomial.monomial j.val (c2 (w j) - c2 (w' j))
  have hA_deg : A.natDegree < n := poly_sum_monomial_natDegree_lt hn _
  have hB_deg : B.natDegree < n := poly_sum_monomial_natDegree_lt hn _
  have hC_deg : C.natDegree < n := poly_sum_monomial_natDegree_lt hn _
  have hdiff1 : (wordVal2 w).1 - (wordVal2 w').1 = (A : F2PS) + (B : F2PS) * cArtin := by
    rw [poly_sum_monomial_coe, poly_sum_monomial_coe, Finset.sum_mul, ← Finset.sum_add_distrib]
    unfold wordVal2
    dsimp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdigit2_1 (w j), hdigit2_1 (w' j), map_sub, map_sub]
    ring
  have hdiff2 : (wordVal2 w).2 - (wordVal2 w').2 = (C : F2PS) := by
    rw [poly_sum_monomial_coe]
    unfold wordVal2
    dsimp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdigit2_2 (w j), hdigit2_2 (w' j), map_sub]
    ring
  by_cases hC0 : C ≠ 0
  · refine (min_le_right _ _).trans ?_
    rw [hdiff2]
    exact (poly_order_le_natDegree hC0).trans (by exact_mod_cast (show C.natDegree ≤ 2 * n - 1 by omega))
  · push Not at hC0
    have hc_zero : c2 (w j₀) - c2 (w' j₀) = 0 := by
      have hc := congrArg (fun P : Polynomial (ZMod 2) => P.coeff j₀.val) hC0
      rwa [poly_sum_monomial_coeff, Polynomial.coeff_zero] at hc
    have hpair_ne : a2 (w j₀) - a2 (w' j₀) ≠ 0 ∨ b2 (w j₀) - b2 (w' j₀) ≠ 0 := by
      generalize h1 : w j₀ = x at hj₀ hc_zero ⊢
      generalize h2 : w' j₀ = y at hj₀ hc_zero ⊢
      fin_cases x <;> fin_cases y <;> simp [a2, b2, c2] at hj₀ hc_zero ⊢
    have hAB : A ≠ 0 ∨ B ≠ 0 := by
      rcases hpair_ne with ha | hb
      · left
        intro hA0
        have hc := congrArg (fun P : Polynomial (ZMod 2) => P.coeff j₀.val) hA0
        rw [poly_sum_monomial_coeff, Polynomial.coeff_zero] at hc
        exact ha hc
      · right
        intro hB0
        have hc := congrArg (fun P : Polynomial (ZMod 2) => P.coeff j₀.val) hB0
        rw [poly_sum_monomial_coeff, Polynomial.coeff_zero] at hc
        exact hb hc
    refine (min_le_left _ _).trans ?_
    rw [hdiff1]
    exact artin_schreier_norm_separation cArtin_sq_add_self hA_deg hB_deg hAB

end CharpEntropyInverse
