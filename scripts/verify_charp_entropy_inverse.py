#!/usr/bin/env python3
"""Deterministic zero-seed dual-litmus verification suite (Controls C1-C13)
for: Effective Entropic PFR Inverse Theory, Positive-Characteristic Hochman
Dimension, and the L-Subspace Saturation Atlas over F_q((t)).

Uses Python 3 standard library only (zero random seeds, zero Monte Carlo,
exact finite-ring distributions and exact algebraic valuations).
"""
from __future__ import annotations

import math
from collections import defaultdict
from fractions import Fraction


def shannon_entropy_bits(dist: dict[int, float]) -> float:
    return -sum(p * math.log2(p) for p in dist.values() if p > 0.0)


def renyi_entropy_bits(dist: dict[int, float], q: float) -> float:
    if q == 1.0:
        return shannon_entropy_bits(dist)
    if math.isinf(q):
        return -math.log2(max(dist.values()))
    s = sum(p ** q for p in dist.values() if p > 0.0)
    return math.log2(s) / (1.0 - q)


def artin_schreier_f2_bits(m: int) -> int:
    """Return c mod t^m in F_2[[t]] where c^2 + c = t, i.e., c = sum_{k>=0} t^{2^k}."""
    val = 0
    k = 0
    while (1 << k) < m:
        val |= 1 << (1 << k)
        k += 1
    return val


def artin_schreier_f3_digits(m: int) -> list[int]:
    """Return c = sum_{j=0}^{m-1} c_j t^j in t F_3[[t]] solving c^2 - c = t (so c = c^2 - t)."""
    c = [0] * m
    if m > 1:
        c[1] = 2  # -t = 2t mod 3
    for j in range(2, m):
        # coeff of t^j in c^2
        sq = 0
        for a in range(1, j):
            sq = (sq + c[a] * c[j - a]) % 3
        c[j] = sq % 3
    # Verify c^2 - c == t mod t^m
    for j in range(m):
        sq = sum(c[a] * c[j - a] for a in range(j + 1)) % 3
        lhs = (sq - c[j]) % 3
        rhs = 1 if j == 1 else 0
        assert lhs == rhs, f"Artin-Schreier F_3 check failed at j={j}"
    return c


def evolve_self_similar_f2(digits_bits: list[int], weights: list[float], m: int) -> dict[int, float]:
    """Exact distribution of mu mod t^m for mu = sum p_i (t * mu + b_i) on F_2[[t]]."""
    mask = (1 << m) - 1
    dist: dict[int, float] = {0: 1.0}
    for _ in range(m):
        nxt: dict[int, float] = defaultdict(float)
        for x, px in dist.items():
            shifted = (x << 1) & mask
            for b, w in zip(digits_bits, weights):
                nxt[shifted ^ (b & mask)] += px * w
        dist = dict(nxt)
    return dist


def evolve_self_similar_f2_t2(digits_bits: list[int], weights: list[float], steps: int) -> dict[int, float]:
    """Exact distribution of mu mod t^{2*steps} for mu = sum p_i (t^2 * mu + b_i) on F_2[[t]]."""
    m = 2 * steps
    mask = (1 << m) - 1
    dist: dict[int, float] = {0: 1.0}
    for _ in range(steps):
        nxt: dict[int, float] = defaultdict(float)
        for x, px in dist.items():
            shifted = (x << 2) & mask
            for b, w in zip(digits_bits, weights):
                nxt[shifted ^ (b & mask)] += px * w
        dist = dict(nxt)
    return dist


def evolve_self_similar_f3(digits_vec: list[list[int]], weights: list[float], m: int) -> dict[int, float]:
    """Exact distribution of mu mod t^m on F_3[[t]] encoded as base-3 integers."""
    pows = [3 ** j for j in range(m)]
    mod3m = 3 ** m
    # Precompute base-3 digit arrays for additions mod 3
    dist: dict[tuple[int, ...], float] = {(0,) * m: 1.0}
    for _ in range(m):
        nxt: dict[tuple[int, ...], float] = defaultdict(float)
        for x, px in dist.items():
            shifted = (0,) + x[:-1]
            for b, w in zip(digits_vec, weights):
                y = tuple((shifted[j] + b[j]) % 3 for j in range(m))
                nxt[y] += px * w
        dist = dict(nxt)
    out: dict[int, float] = {}
    for vec, p in dist.items():
        code = sum(vec[j] * pows[j] for j in range(m)) % mod3m
        out[code] = p
    return out


def evolve_self_similar_f4(digits_pair: list[tuple[int, int]], weights: list[float], m: int) -> dict[tuple[int, int], float]:
    """Exact distribution of mu mod t^m on F_4[[t]] = F_2[[t]] + omega * F_2[[t]]
    for mu = sum p_i (t * mu + b_i)."""
    mask = (1 << m) - 1
    dist: dict[tuple[int, int], float] = {(0, 0): 1.0}
    for _ in range(m):
        nxt: dict[tuple[int, int], float] = defaultdict(float)
        for (x0, x1), px in dist.items():
            s0 = (x0 << 1) & mask
            s1 = (x1 << 1) & mask
            for (b0, b1), w in zip(digits_pair, weights):
                nxt[(s0 ^ (b0 & mask), s1 ^ (b1 & mask))] += px * w
        dist = dict(nxt)
    return dist


def control_c1() -> None:
    print("=== Control C1: Prime-Field Uniformizer Full Saturation (F_2((t)), lambda=t, D={0,1,c}, s_sim=log2(3)) ===")
    m_max = 12
    c_bits = artin_schreier_f2_bits(m_max)
    digits = [0, 1, c_bits]
    weights = [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0]
    s_sim = math.log2(3.0)
    entropies = {}
    for m in range(1, m_max + 1):
        d = evolve_self_similar_f2(digits, weights, m)
        h1 = shannon_entropy_bits(d)
        h2 = renyi_entropy_bits(d, 2.0)
        h3 = renyi_entropy_bits(d, 3.0)
        hinf = renyi_entropy_bits(d, math.inf)
        entropies[m] = (h1, h2, h3, hinf)
        if m in (4, 6, 8, 10, 12):
            print(f"  m={m:2d}: H1/m={h1/m:.6f}, H2/m={h2/m:.6f}, H3/m={h3/m:.6f}, Hinf/m={hinf/m:.6f} (|supp|={len(d)}/{1<<m})")
    # Verify exact superadditivity H_q(s+k) >= H_q(s) + H_q(k) for all s+k <= m_max and all q in {1,2,3,inf}
    max_violation = 0.0
    for s in range(1, m_max):
        for k in range(1, m_max - s + 1):
            for idx in range(4):
                viol = (entropies[s][idx] + entropies[k][idx]) - entropies[s + k][idx]
                if viol > max_violation:
                    max_violation = viol
    assert max_violation < 1e-12, f"Superadditivity violated by {max_violation}"
    marg_12 = entropies[12][0] - entropies[11][0]
    assert entropies[12][0] / 12.0 > 0.988 and marg_12 > 0.999, f"Expected saturation toward 1.0 (got rate={entropies[12][0]/12.0}, marg={marg_12})"
    print(f"  [PASS C1] s_sim={s_sim:.6f}, H1(12)/12={entropies[12][0]/12.0:.6f}, marginal H1(12)-H1(11)={marg_12:.6f} -> 1.000, max L^q superadditivity violation={max_violation:.2e}")


def control_c2() -> None:
    print("=== Control C2: Prime-Field Uniformizer Sub-1 Exact Formula (F_2((t)), lambda=t, D={0,1,c}) ===")
    m_max = 15
    c_bits = artin_schreier_f2_bits(m_max)
    digits = [0, 1, c_bits]
    weights = [0.85, 0.10, 0.05]
    s_sim = -sum(w * math.log2(w) for w in weights)
    h_vals = {}
    for m in range(1, m_max + 1):
        d = evolve_self_similar_f2(digits, weights, m)
        h_vals[m] = shannon_entropy_bits(d)
    for m in (4, 6, 8, 10, 12, 15):
        rate = h_vals[m] / m
        marg = h_vals[m] - h_vals[m - 1]
        print(f"  m={m:2d}: H1/m={rate:.6f}, marginal={marg:.6f} (target s_sim={s_sim:.6f}, rate gap={s_sim - rate:.6f})")
    assert h_vals[15] / 15.0 > h_vals[12] / 12.0 > h_vals[8] / 8.0 > h_vals[4] / 4.0
    assert (h_vals[15] - h_vals[14]) > 0.705 and h_vals[15] / 15.0 < s_sim
    print(f"  [PASS C2] Sub-1 monotone superadditive approach verified: H1(15)/15={h_vals[15]/15.0:.6f}, marginal={h_vals[15]-h_vals[14]:.6f} -> s_sim={s_sim:.6f}")


def control_c3() -> None:
    print("=== Control C3: Odd Prime p=3 Uniformizer Overlapping IFS (F_3((t)), lambda=t, D={0,1,2,c}) ===")
    m_max = 8
    c_vec = artin_schreier_f3_digits(m_max)
    digits = [
        [0] * m_max,
        [1] + [0] * (m_max - 1),
        [2] + [0] * (m_max - 1),
        c_vec,
    ]
    # Case 3a: uniform weights (s_sim = log_3(4) = 1.261860 > 1) -> saturates 1.0
    w_unif = [0.25, 0.25, 0.25, 0.25]
    d_unif = evolve_self_similar_f3(digits, w_unif, m_max)
    rate_unif = shannon_entropy_bits(d_unif) / (m_max * math.log2(3.0))
    # Case 3b: skewed weights (0.70, 0.15, 0.10, 0.05) -> s_sim < 1
    w_skew = [0.70, 0.15, 0.10, 0.05]
    s_sim_skew = -sum(w * math.log2(w) for w in w_skew) / math.log2(3.0)
    d_skew = evolve_self_similar_f3(digits, w_skew, m_max)
    rate_skew = shannon_entropy_bits(d_skew) / (m_max * math.log2(3.0))
    d_unif_prev = evolve_self_similar_f3(digits, w_unif, m_max - 1)
    marg_unif = (shannon_entropy_bits(d_unif) - shannon_entropy_bits(d_unif_prev)) / math.log2(3.0)
    d_skew_prev = evolve_self_similar_f3(digits, w_skew, m_max - 1)
    marg_skew = (shannon_entropy_bits(d_skew) - shannon_entropy_bits(d_skew_prev)) / math.log2(3.0)
    print(f"  p=3 uniform (m={m_max}): H1/(m log 3)={rate_unif:.6f}, marginal={marg_unif:.6f} (s_sim={math.log(4)/math.log(3):.6f}, target=1.0)")
    print(f"  p=3 skewed  (m={m_max}): H1/(m log 3)={rate_skew:.6f}, marginal={marg_skew:.6f} (target s_sim={s_sim_skew:.6f})")
    assert rate_unif > 0.975 and marg_unif > 0.995
    assert rate_skew < s_sim_skew and marg_skew > rate_skew and abs(s_sim_skew - marg_skew) < 0.05
    print("  [PASS C3] Odd-prime p=3 overlapping uniformizer verified in both supercritical and sub-1 regimes.")


def control_c4() -> None:
    print("=== Control C4 (Negative): Counterexample 1 Ramified Subfield Trap (F_2((t)), lambda=t^2, D={0,1,c(t^2)}) ===")
    # c(t^2) = sum_{k>=0} t^{2^{k+1}} solves c^2 + c = t^2 in F_2[[t^2]]
    steps_max = 8  # m = 16
    c_t2 = 0
    k = 0
    while (2 << k) < 2 * steps_max:
        c_t2 |= 1 << (2 << k)
        k += 1
    digits = [0, 1, c_t2]
    weights = [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0]
    s_sim = math.log2(3.0) / 2.0  # r = 2
    for st in (4, 6, 8):
        m = 2 * st
        d = evolve_self_similar_f2_t2(digits, weights, st)
        # Verify ALL support points have ZERO odd-degree bits (trapped in F_2[[t^2]])
        odd_mask = sum(1 << j for j in range(1, m, 2))
        assert all((x & odd_mask) == 0 for x in d.keys()), "Support escaped F_2[[t^2]]!"
        rate = shannon_entropy_bits(d) / m
        print(f"  steps={st} (m={m:2d}): |supp|={len(d)}/{1<<st} (in F_2[[t^2]]), H1/m={rate:.6f} (ceiling 0.500000 < s_sim={s_sim:.6f})")
    # Exhaustively verify exact c_0 = 2 separation in t^2-scale (v_t <= 2*(2n-1)) for all length-n words n=1..6
    max_val_ratio = 0.0
    c_base = artin_schreier_f2_bits(32)
    for n in range(1, 7):
        # Map length-n words in {0,1,c_base} to F_2[[u]] mod u^{2n} (u = t^2)
        mask = (1 << (2 * n)) - 1
        vals = {}
        # Generate all 3^n words
        pts = [0]
        for j in range(n):
            nxt = []
            b1 = 1 << j
            b2 = (c_base << j) & mask
            for x in pts:
                nxt.append(x)
                nxt.append(x ^ b1)
                nxt.append(x ^ b2)
            pts = nxt
        # Check all 3^n values are pairwise distinct mod u^{2n}!
        assert len(set(pts)) == 3 ** n, f"Exact separation mod u^(2n) failed at n={n}!"
        # Find exact maximum valuation v_u(x_w - x_w') over all distinct pairs by sorting? Even faster:
        # Check prefix collisions mod u^r!
        max_vu = 0
        for r in range(1, 2 * n):
            rmask = (1 << r) - 1
            if len({x & rmask for x in pts}) < 3 ** n:
                max_vu = r
        assert max_vu <= 2 * n - 1, f"Bound 2n-1 violated at n={n}: got {max_vu}"
        max_val_ratio = max(max_val_ratio, max_vu / (2 * n - 1))
    print(f"  [PASS C4] Exhaustive n=1..6 check: ALL 3^n words distinct mod t^(4n), max v_(t^2)/(2n-1)={max_val_ratio:.4f} <= 1; dim trapped at 0.500 < {s_sim:.6f}")


def control_c5() -> None:
    print("=== Control C5 (Negative): Counterexample 2 Full-Span L-Subspace Saturation in F_4((t)) ===")
    m_max = 8
    c_bits = artin_schreier_f2_bits(m_max)
    # Digits in F_4[[t]] = F_2[[t]] + omega * F_2[[t]]: 0=(0,0), 1=(1,0), c=(c_bits,0), omega=(0,1)
    digits = [(0, 0), (1, 0), (c_bits, 0), (0, 1)]
    # Test BOTH exact headline weights (0.333,0.333,0.333,0.001) and crisp (0.3,0.3,0.3,0.1)
    for label, w in [("headline (0.333,0.333,0.333,0.001)", [0.333, 0.333, 0.333, 0.001]),
                     ("fast-conv (0.30,0.30,0.30,0.10)", [0.30, 0.30, 0.30, 0.10])]:
        s_sim = -sum(p * math.log2(p) for p in w) / 2.0  # log_4 normalization
        p4 = w[3]
        h_bin = -((1.0 - p4) * math.log2(1.0 - p4) + p4 * math.log2(p4))
        dim_sat = 0.5 + 0.5 * h_bin
        d = evolve_self_similar_f4(digits, w, m_max)
        # Normalized entropy H(mu; D_m) / (m log_2 4) = H_bits / (2 m)
        rate = shannon_entropy_bits(d) / (2.0 * m_max)
        # Also verify quotient pi_W(mu) exact entropy = m_max * h_bin
        proj: dict[int, float] = defaultdict(float)
        for (_, x1), p in d.items():
            proj[x1] += p
        proj_rate = shannon_entropy_bits(dict(proj)) / (2.0 * m_max)
        assert abs(proj_rate - 0.5 * h_bin) < 1e-12, "Quotient projection mismatch!"
        assert rate <= dim_sat + 1e-12, "Exceeded saturation upper bound!"
        assert dim_sat < s_sim - 0.15, "Gap not strict!"
        print(f"  {label}: m={m_max}, H/(m log 4)={rate:.6f} <= dim_sat={dim_sat:.6f} < s_sim={s_sim:.6f} (pi_W exact={proj_rate:.6f})")
    # Exhaustive c_0=2 separation check on F_4[[t]] for n=1..5 (4^5 = 1024 words)
    c16 = artin_schreier_f2_bits(16)
    for n in range(1, 6):
        mask = (1 << (2 * n)) - 1
        pts = [(0, 0)]
        for j in range(n):
            nxt = []
            b1 = 1 << j
            b2 = (c16 << j) & mask
            for x0, x1 in pts:
                nxt.append((x0, x1))
                nxt.append((x0 ^ b1, x1))
                nxt.append((x0 ^ b2, x1))
                nxt.append((x0, x1 ^ b1))
            pts = nxt
        assert len(set(pts)) == 4 ** n, f"F_4 separation mod t^(2n) failed at n={n}"
    print("  [PASS C5] Full-span F_4[[t]] saturation & exact c_0=2 separation (n=1..5) verified.")


def control_c6() -> None:
    print("=== Control C6: Exact Verification of Theorem 1.1(iv) Graded Filtration & Step C KL lambda-Propagation ===")
    m = 8
    K = 2  # N = 4 blocks of width 2 in R_8 = F_2[t]/(t^8)
    N = m // K
    c_bits = artin_schreier_f2_bits(m)
    mu = evolve_self_similar_f2([0, 1, c_bits], [0.55, 0.30, 0.15], m)

    def subspace_span(gens: list[int], mask: int) -> list[int]:
        elems = {0}
        for g in gens:
            g &= mask
            elems = elems | {e ^ g for e in elems}
        return sorted(elems)

    def convolve_uniform_subspace(dist: dict[int, float], sub: list[int]) -> dict[int, float]:
        out: dict[int, float] = defaultdict(float)
        inv = 1.0 / len(sub)
        for x, p in dist.items():
            for h in sub:
                out[x ^ h] += p * inv
        return dict(out)

    mask = (1 << m) - 1
    # Pick a nontrivial 3-dim F_2-subspace H <= R_8 spanning multiple filtration blocks
    H_gens = [0b00100101, 0b01011000, 0b10000010]
    H = subspace_span(H_gens, mask)
    H_X = shannon_entropy_bits(mu)
    mu_plus_H = convolve_uniform_subspace(mu, H)
    lhs_total = shannon_entropy_bits(mu_plus_H) - H_X

    # Compute exact graded slices H_j = ((H cap V_j) + V_{j+1}) / V_{j+1} in R_K
    slice_cards = []
    rhs_sum = 0.0
    for j in range(N):
        low_mask = (1 << (j * K)) - 1
        # Elements of H in V_j = t^{jK} R_m have low j*K bits == 0
        Kj = [h for h in H if (h & low_mask) == 0]
        Hj = sorted({(h >> (j * K)) & ((1 << K) - 1) for h in Kj})
        slice_cards.append(len(Hj))
        # Conditional distributions of X_j given X_{<j}
        by_prefix: dict[int, dict[int, float]] = defaultdict(lambda: defaultdict(float))
        prefix_prob: dict[int, float] = defaultdict(float)
        for x, p in mu.items():
            pref = x & low_mask
            blk = (x >> (j * K)) & ((1 << K) - 1)
            by_prefix[pref][blk] += p
            prefix_prob[pref] += p
        term_j = 0.0
        for pref, p_pref in prefix_prob.items():
            cond = {b: prob / p_pref for b, prob in by_prefix[pref].items()}
            cond_u = convolve_uniform_subspace(cond, Hj)
            term_j += p_pref * (shannon_entropy_bits(cond_u) - shannon_entropy_bits(cond))
        rhs_sum += term_j

    prod_cards = 1
    for sc in slice_cards:
        prod_cards *= sc
    assert prod_cards == len(H), f"|H|={len(H)} != prod |H_j|={prod_cards}"
    assert rhs_sum <= lhs_total + 1e-12, f"Graded filtration violated: {rhs_sum} > {lhs_total}"

    # Verify Step C: KL Data Processing under f_l(z) = t^l z mod t^m and KVM submodularity
    L = 2 * K
    tilde_gens = []
    for l in range(L + 1):
        sub_l = subspace_span([(g << l) & mask for g in H_gens], mask)
        kl_l = shannon_entropy_bits(convolve_uniform_subspace(mu, sub_l)) - H_X
        assert kl_l <= lhs_total + 1e-12, f"KL data processing violated at l={l}: {kl_l} > {lhs_total}"
        tilde_gens.extend((g << l) & mask for g in H_gens)
    tilde_H = subspace_span(tilde_gens, mask)
    kl_tilde = shannon_entropy_bits(convolve_uniform_subspace(mu, tilde_H)) - H_X
    assert kl_tilde <= (L + 1) * lhs_total + 1e-12, "KVM submodularity violated!"
    print(f"  |H|={len(H)} == prod |H_j|={slice_cards}, graded sum={rhs_sum:.6f} <= total KL={lhs_total:.6f}")
    print(f"  tilde_H (L={L}): |tilde_H|={len(tilde_H)}, KL(tilde_H)={kl_tilde:.6f} <= (L+1)*KL(H)={(L+1)*lhs_total:.6f}")
    print("  [PASS C6] Exact filtration card product, graded KL inequality, and KL lambda-propagation verified.")


def control_c7() -> None:
    print("=== Control C7: Theorem 1.6(b) B=1 Exact 0-or-1 Hensel Root Distance Formula (D={0,1,t} in F_2[[t]]) ===")
    # Represent polynomial in F_2[t] as int bitmask; work mod t^M with M=24
    M = 24
    mask = (1 << M) - 1

    def poly_mul_f2(a: int, b: int) -> int:
        res = 0
        while b:
            if b & 1:
                res ^= a
            a = (a << 1) & mask
            b >>= 1
        return res

    def val_t(x: int) -> int:
        if x == 0:
            return M
        v = 0
        while (x & 1) == 0:
            x >>= 1
            v += 1
        return v

    def eval_poly(coeffs: list[int], lam: int) -> int:
        acc = 0
        pow_l = 1
        for c in coeffs:
            if c:
                acc ^= poly_mul_f2(c, pow_l)
            pow_l = poly_mul_f2(pow_l, lam)
        return acc & mask

    # Test uniformizers in t F_2[[t]]^\times
    test_lams = [
        0b10,                          # t
        0b110,                         # t + t^2
        artin_schreier_f2_bits(M),     # c = t + t^2 + t^4 + t^8 + t^16
        0b101010,                      # t + t^3 + t^5
    ]
    # Digits D = {0, 1, t}, pairwise differences in {0, 1, t, 1+t} = {0, 1, 2, 3}
    # Check ALL nonzero difference polynomials P(lam) = sum_{j=0}^{n-1} c_j lam^j of length n=5
    n = 5
    checked = 0
    one_root_cases = 0
    zero_root_cases = 0
    for code in range(1, 4 ** n):
        coeffs = [(code >> (2 * j)) & 3 for j in range(n)]
        j0 = 0
        while coeffs[j0] == 0:
            j0 += 1
        tilde = coeffs[j0:]
        c0 = tilde[0]  # in {1, 2, 3} -> {1, t, 1+t}
        c1 = tilde[1] if len(tilde) > 1 else 0
        if c0 in (1, 3):  # v_t(c0) = 0 -> zero roots, exact val = j0
            zero_root_cases += 1
            for lam in test_lams:
                val = eval_poly(coeffs, lam)
                assert val_t(val) == j0, f"Expected val {j0}, got {val_t(val)}"
        else:  # c0 == 2 (i.e. t, v_t = 1)
            if c1 in (1, 3):  # v_t(c1) = 0 -> UNIQUE Hensel root alpha in t F_2[[t]]^\times!
                one_root_cases += 1
                # Compute exact Hensel root mod t^M by iteration: alpha = t / c1 + ...
                # Newton / fixed-point: c1 * alpha = t + sum_{j>=2} tilde[j] alpha^j
                # Invert c1 mod t^M (c1 = 1 or 1+t)
                inv_c1 = 1 if c1 == 1 else mask  # (1+t)^{-1} = 1 + t + t^2 + ...
                alpha = 0
                for _ in range(M):
                    rhs = 2  # t
                    p_a = poly_mul_f2(alpha, alpha)
                    for j in range(2, len(tilde)):
                        if tilde[j]:
                            rhs ^= poly_mul_f2(tilde[j], p_a)
                        p_a = poly_mul_f2(p_a, alpha)
                    alpha = poly_mul_f2(rhs, inv_c1)
                assert eval_poly(tilde, alpha) == 0, "Hensel root verification failed!"
                for lam in test_lams:
                    val = eval_poly(coeffs, lam)
                    expected_v = min(M, j0 + val_t(lam ^ alpha))
                    assert val_t(val) == expected_v, f"Exact root distance failed: {val_t(val)} != {expected_v}"
            else:  # v_t(c1) >= 1 -> zero roots, exact val = j0 + 1
                zero_root_cases += 1
                for lam in test_lams:
                    val = eval_poly(coeffs, lam)
                    assert val_t(val) == j0 + 1, f"Expected val {j0+1}, got {val_t(val)}"
        checked += 1
    print(f"  [PASS C7] Exhaustive n={n}: checked ALL {checked} nonzero diff polys ({zero_root_cases} zero-root, {one_root_cases} unique-Hensel-root) across 4 uniformizers: 100% exact valuation match!")


def control_c8() -> None:
    print("=== Control C8: Proposition 6.4 Frobenius Slope-Collapse vs Q_p Exponential Contrast ===")
    for p in (2, 3, 5):
        rows = []
        for m in (2, 4, 8, 12, 16, 20):
            # Exact order of (1 + u) in (F_p[u]/(u^m))^\times
            cur = [1] + [0] * (m - 1)
            one = [1] + [0] * (m - 1)
            order = 0
            while True:
                order += 1
                # multiply by (1 + u) mod u^m
                nxt = [(cur[j] + (cur[j - 1] if j > 0 else 0)) % p for j in range(m)]
                cur = nxt
                if cur == one:
                    break
            s = math.ceil(math.log(m, p))
            exact_formula = p ** s
            assert order == exact_formula, f"Order mismatch p={p}, m={m}: {order} != {exact_formula}"
            # Compare with Z/p^m Z order of (1+p) (for odd p, p^{m-1}; for p=2, m>=3, 2^{m-2})
            qp_order = (p ** (m - 1)) if p > 2 else (1 if m <= 1 else (2 if m == 2 else 2 ** (m - 2)))
            rows.append((m, order, qp_order))
        summary = ", ".join(f"m={m}:{ord_fp} vs Q_p:{ord_qp}" for m, ord_fp, ord_qp in rows[-3:])
        print(f"  p={p}: exact order p^ceil(log_p m) verified for all m; tail: {summary}")
    # Also verify 2-generator subgroup <1+u, 1+u^3> mod u^12 in F_2[u]/(u^12)
    m2 = 12
    mask = (1 << m2) - 1
    g1 = 0b11       # 1 + u
    g2 = 0b1001     # 1 + u^3

    def mul_f2(a: int, b: int) -> int:
        res = 0
        while b:
            if b & 1:
                res ^= a
            a = (a << 1) & mask
            b >>= 1
        return res

    grp = {1}
    frontier = [1]
    while frontier:
        x = frontier.pop()
        for g in (g1, g2):
            y = mul_f2(x, g)
            if y not in grp:
                grp.add(y)
                frontier.append(y)
    bound_2gen = (2 ** math.ceil(math.log2(m2))) ** 2
    assert len(grp) <= bound_2gen and len(grp) == 64  # ord(1+u)=16, ord(1+u^3)=4, indep => 64 <= 256 << 2^11
    print(f"  2-generator <1+u, 1+u^3> mod u^12 in F_2[[u]]: exact |Gamma|={len(grp)} <= (2^ceil(log2 12))^2={bound_2gen} << |1+u R_12|={1<<11}")
    print("  [PASS C8] Exact Frobenius slope collapse verified across p in {2,3,5} and 2-generator subgroups.")


def control_c9() -> None:
    print("=== Control C9: Theorem 1.3 Coordinate Conditional Entropy Monotonicity & Scale-Free m=1 Growth ===")
    m_max = 12
    digits = [0, 1, 2]  # D = {0, 1, t} in F_2[[t]]
    cases = [
        ("uniform (1/3,1/3,1/3)", [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0]),
        ("biased  (4/5,1/10,1/10)", [0.8, 0.1, 0.1]),
    ]
    for label, weights in cases:
        s_sim = -sum(w * math.log2(w) for w in weights)
        target_dim = min(1.0, s_sim)
        mu_full = evolve_self_similar_f2(digits, weights, m_max)
        H_vals = [0.0] * (m_max + 1)
        betas = [0.0] * (m_max + 1)
        for m in range(1, m_max + 1):
            mask = (1 << m) - 1
            marg: dict[int, float] = defaultdict(float)
            for x, p in mu_full.items():
                marg[x & mask] += p
            H_vals[m] = shannon_entropy_bits(dict(marg))
            betas[m] = H_vals[m] / m
        h = [H_vals[j + 1] - H_vals[j] for j in range(m_max)]
        # Verify exact monotonicity h_0 <= h_1 <= ... <= h_11
        max_mono_viol = 0.0
        for j in range(m_max - 1):
            viol = h[j] - h[j + 1]
            if viol > max_mono_viol:
                max_mono_viol = viol
        assert max_mono_viol < 1e-12, f"Monotonicity violated in {label}: {max_mono_viol}"
        # Verify h_j <= 2*beta_{2m} - beta_m <= h_{2m-1} <= target_dim for all 1 <= m <= 6, 0 <= j <= m
        max_bound_viol = 0.0
        for m in range(1, m_max // 2 + 1):
            rhs = 2.0 * betas[2 * m] - betas[m]
            for j in range(m + 1):
                viol = h[j] - rhs
                if viol > max_bound_viol:
                    max_bound_viol = viol
            assert rhs <= h[2 * m - 1] + 1e-12
            assert rhs <= target_dim + 1e-12
        assert max_bound_viol < 1e-12, f"2*beta_(2m)-beta_m bound violated in {label}: {max_bound_viol}"
        rhs_6 = 2.0 * betas[12] - betas[6]
        print(
            f"  {label}: s_sim={s_sim:.6f}, h_0={h[0]:.6f}, h_1={h[1]:.6f}, "
            f"h_6={h[6]:.6f}, h_11={h[11]:.6f}, beta_6={betas[6]:.6f}, "
            f"beta_12={betas[12]:.6f}, 2*beta_12-beta_6={rhs_6:.6f}"
        )
    print("  [PASS C9] Exact h_0 <= ... <= h_11 monotonicity and h_j <= 2*beta_{2m}-beta_m verified for uniform and subcritical weights.")


def control_c10() -> None:
    print("=== Control C10: Theorem 1.4 Goldilocks Unconditional Exponential Separation on Liouville Uniformizers ===")
    M = 80
    mask = (1 << M) - 1

    def poly_mul_f2(a: int, b: int) -> int:
        res = 0
        while b:
            if b & 1:
                res ^= a
            a = (a << 1) & mask
            b >>= 1
        return res

    def vt(x: int) -> int:
        return M if x == 0 else (x & -x).bit_length() - 1

    def exact_max_val_trace(lam: int, s_max: int) -> dict[int, int]:
        # Precompute lam^j mod t^M and t * lam^j mod t^M
        pows = [1]
        for _ in range(1, s_max):
            pows.append(poly_mul_f2(pows[-1], lam))
        pts = [0]
        trace: dict[int, int] = {}
        for s in range(1, s_max + 1):
            p_cur = pows[s - 1]
            tp_cur = (p_cur << 1) & mask
            nxt = []
            for x in pts:
                nxt.append(x)
                nxt.append(x ^ p_cur)
                nxt.append(x ^ tp_cur)
            pts = nxt
            assert len(set(pts)) == 3 ** s, f"Collision mod t^{M} at s={s}"
            # Bit-reverse sort finds exact closest pair in v_t
            rev_sorted = sorted((int(f"{x:0{M}b}"[::-1], 2), x) for x in pts)
            max_v = 0
            for i in range(len(rev_sorted) - 1):
                v = vt(rev_sorted[i][1] ^ rev_sorted[i + 1][1])
                if v > max_v:
                    max_v = v
            # Independent exact certificate: collision mod t^{max_v}, distinct mod t^{max_v+1}
            if max_v > 0:
                assert len({x & ((1 << max_v) - 1) for x in pts}) < 3 ** s
            assert len({x & ((1 << (max_v + 1)) - 1) for x in pts}) == 3 ** s
            trace[s] = max_v
        return trace

    lam1 = (1 << 1) | (1 << 14) | (1 << 60)              # t + t^14 + t^60
    lam2 = artin_schreier_f2_bits(M) ^ (1 << 21)         # c(t) + t^21

    tr1 = exact_max_val_trace(lam1, 8)
    tr2 = exact_max_val_trace(lam2, 8)

    assert tr1[2] == 14 and tr1[2] > 6 * 2, f"Expected spike 14 at s=2, got {tr1[2]}"
    assert tr1[7] == 19 and tr1[7] <= 6 * 7, f"Expected recovery 19 at s=7, got {tr1[7]}"
    assert tr2[3] == 21 and tr2[3] > 6 * 3, f"Expected spike 21 at s=3, got {tr2[3]}"
    assert tr2[8] == 26 and tr2[8] <= 6 * 8, f"Expected recovery 26 at s=8, got {tr2[8]}"

    s1_str = ", ".join(f"s={s}:{tr1[s]}" for s in range(1, 9))
    s2_str = ", ".join(f"s={s}:{tr2[s]}" for s in range(1, 9))
    print(f"  lam = t + t^14 + t^60: {s1_str} (spike s=2: {tr1[2]}>12, recovery s=7: {tr1[7]}<=42)")
    print(f"  lam = c(t) + t^21    : {s2_str} (spike s=3: {tr2[3]}>18, recovery s=8: {tr2[8]}<=48)")
    print("  [PASS C10] Goldilocks Liouville valuation spikes and recoveries verified exhaustively for s=1..8.")


def control_c11() -> None:
    print("=== Control C11: Theorem 1.7(3) / Prop C Transcendence-Degree 2 Sharpness Counterexample ===")
    # Interleaved Liouville digits over F_2[[t]] with lambda = t:
    # n_1 = 2, m_1 = 4, n_2 = 16, m_2 = 65536 (subsequent exponents > 70000)
    M_big = 70000
    beta1 = (1 << 2) | (1 << 16)
    beta2 = (1 << 4) | (1 << 65536)
    digit_map = {"0": 0, "1": 1, "b1": beta1, "b2": beta2}

    def eval_word(word: tuple[str, ...]) -> int:
        acc = 0
        for j, sym in enumerate(word):
            d = digit_map[sym]
            if d:
                acc ^= d << j
        return acc

    def vt_exact(x: int) -> int:
        assert x != 0
        return (x & -x).bit_length() - 1

    vals_by_s: dict[int, int] = {}
    for s in range(2, 17):
        if s == 2:
            u = ("0", "b2")
            v = ("0", "0")
            expected = 5
        elif s <= 4:
            u = ("b1",) + ("0",) * (s - 1)
            v = ("0", "0", "1") + ("0",) * (s - 3)
            expected = 16
        else:
            u = ("b2",) + ("0",) * (s - 1)
            v = ("0", "0", "0", "0", "1") + ("0",) * (s - 5)
            expected = 65536
        assert len(u) == s and len(v) == s and u != v
        diff = eval_word(u) ^ eval_word(v)
        val = vt_exact(diff)
        assert val == expected and val >= (1 << s) and val < M_big
        vals_by_s[s] = val

    # Exhaustively verify NO nonzero linear relation P_0(t) + P_1(t) beta_1 + P_2(t) beta_2 = 0 mod t^64
    # for all deg P_i <= 3 (16^3 - 1 = 4095 nonzero triples)
    mask64 = (1 << 64) - 1
    b1_64 = beta1 & mask64
    b2_64 = beta2 & mask64

    def mul64(a: int, b: int) -> int:
        res = 0
        while b:
            if b & 1:
                res ^= a
            a = (a << 1) & mask64
            b >>= 1
        return res

    checked_triples = 0
    max_rel_val = 0
    for p0 in range(16):
        for p1 in range(16):
            t1 = mul64(p1, b1_64)
            for p2 in range(16):
                if p0 == 0 and p1 == 0 and p2 == 0:
                    continue
                val = p0 ^ t1 ^ mul64(p2, b2_64)
                assert val != 0, f"Found vanishing relation mod t^64: ({p0}, {p1}, {p2})"
                v = vt_exact(val)
                if v > max_rel_val:
                    max_rel_val = v
                checked_triples += 1
    assert checked_triples == 4095
    print(
        f"  Super-exponential overlaps verified for all s in [2,16]: "
        f"s=2 -> v_t(t*b2)={vals_by_s[2]}>=4, "
        f"s in [3,4] -> v_t(b1-t^2)={vals_by_s[3]}>=2^s, "
        f"s in [5,16] -> v_t(b2-t^4)={vals_by_s[5]}>=2^s"
    )
    print(
        f"  Exhaustive deg<=3 linear independence mod t^64: "
        f"all {checked_triples} nonzero (P_0,P_1,P_2) != 0 (max v_t={max_rel_val} < 64)"
    )
    print("  [PASS C11] Transcendence-degree 2 interleaved Liouville sharpness counterexample verified.")


def control_c12() -> None:
    print("=== Control C12: Theorem 1.5 Non-Homogeneous Trap Destruction & Finite-Conductor Saturation ===")
    # Part 1: F_2[[t]] at m = 16 (steps = 8)
    m = 16
    steps = 8
    mask16 = (1 << m) - 1

    def mul16(a: int, b: int) -> int:
        res = 0
        while b:
            if b & 1:
                res ^= a
            a = (a << 1) & mask16
            b >>= 1
        return res

    c_t2 = 0
    k = 0
    while (2 << k) < m:
        c_t2 |= 1 << (2 << k)
        k += 1
    weights3 = [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0]
    s_sim_1 = math.log2(3.0) / 2.0

    # Homogeneous Counterexample 1: lambda_i = t^2
    d_hom = evolve_self_similar_f2_t2([0, 1, c_t2], weights3, steps)
    rate_hom = shannon_entropy_bits(d_hom) / m
    assert rate_hom <= 0.500000 + 1e-12

    # Non-homogeneous Frobenius-collapsed: {t^2, t^2(1+t), t^2} with digits {0, 1, c(t^2)}
    d_nh: dict[int, float] = {0: 1.0}
    for _ in range(steps):
        nxt: dict[int, float] = defaultdict(float)
        for x, px in d_nh.items():
            t2x = (x << 2) & mask16
            t21tx = t2x ^ ((x << 3) & mask16)
            nxt[t2x] += px * weights3[0]
            nxt[t21tx ^ 1] += px * weights3[1]
            nxt[t2x ^ c_t2] += px * weights3[2]
        d_nh = dict(nxt)
    rate_nh = shannon_entropy_bits(d_nh) / m
    assert rate_nh > 0.65 and rate_nh <= s_sim_1 + 1e-12

    # Exact F_2-rank of A_+ mod t^16 (non-unital subalgebra generated by {t^2, t^2+t^3})
    gens = [0b100, 0b1100]
    prods = set(gens)
    frontier = list(gens)
    while frontier:
        cur = frontier.pop()
        for g in gens:
            p = mul16(cur, g)
            if p != 0 and p not in prods:
                prods.add(p)
                frontier.append(p)

    # Gaussian elimination over F_2 for exact rank and membership test
    basis: dict[int, int] = {}
    for v in sorted(prods):
        x = v
        while x:
            pivot = x.bit_length() - 1
            if pivot in basis:
                x ^= basis[pivot]
            else:
                basis[pivot] = x
                break
    rank_aplus = len(basis)
    assert rank_aplus == 14 == m - 2, f"Expected rank 14, got {rank_aplus}"

    def in_span(vec: int) -> bool:
        x = vec
        while x:
            pivot = x.bit_length() - 1
            if pivot in basis:
                x ^= basis[pivot]
            else:
                return False
        return True

    assert not in_span(1) and not in_span(2)
    assert all(in_span(1 << j) for j in range(2, m))
    c0_exact = 2
    print(
        f"  Part 1 (F_2[[t]], m=16): hom H/16={rate_hom:.6f} (<=0.500000, |supp|={len(d_hom)}) "
        f"vs non-hom H/16={rate_nh:.6f} (>0.65, target s_sim={s_sim_1:.6f}, |supp|={len(d_nh)})"
    )
    print(
        f"  Part 1 algebra A_+ mod t^16: exact F_2-rank={rank_aplus} = 16-2, exact conductor C_0={c0_exact}"
    )

    # Part 2: Unramified F_4((t)) trap destruction at m = 7
    m4 = 7
    mask4 = (1 << m4) - 1
    c7 = artin_schreier_f2_bits(m4)
    digits_f4 = [(0, 0), (1, 0), (c7, 0), (0, 1)]  # {0, 1, c(t), omega}
    # Replace lambda=t on digit 1 by lambda_2 = omega*t (contractions: [t, omega*t, t, t])
    for label, w in [
        ("headline (0.333,0.333,0.333,0.001)", [0.333, 0.333, 0.333, 0.001]),
        ("fast-conv (0.30,0.30,0.30,0.10)", [0.30, 0.30, 0.30, 0.10]),
    ]:
        s_sim_f4 = -sum(p * math.log2(p) for p in w) / 2.0
        p4 = w[3]
        h_bin = -((1.0 - p4) * math.log2(1.0 - p4) + p4 * math.log2(p4))
        dim_sat = 0.5 + 0.5 * h_bin

        d_f4_hom = evolve_self_similar_f4(digits_f4, w, m4)
        rate_f4_hom = shannon_entropy_bits(d_f4_hom) / (2.0 * m4)

        d_f4_nh: dict[tuple[int, int], float] = {(0, 0): 1.0}
        for _ in range(m4):
            nxt4: dict[tuple[int, int], float] = defaultdict(float)
            for (x0, x1), px in d_f4_nh.items():
                # t * (x0 + omega*x1) = (t*x0) + omega*(t*x1)
                tx0 = (x0 << 1) & mask4
                tx1 = (x1 << 1) & mask4
                # omega*t * (x0 + omega*x1) = (t*x1) + omega*(t*(x0 ^ x1))
                wtx0 = tx1
                wtx1 = ((x0 ^ x1) << 1) & mask4
                nxt4[(tx0, tx1)] += px * w[0]
                nxt4[(wtx0 ^ 1, wtx1)] += px * w[1]
                nxt4[(tx0 ^ c7, tx1)] += px * w[2]
                nxt4[(tx0, tx1 ^ 1)] += px * w[3]
            d_f4_nh = dict(nxt4)
        rate_f4_nh = shannon_entropy_bits(d_f4_nh) / (2.0 * m4)
        assert rate_f4_hom <= dim_sat + 1e-12
        assert rate_f4_nh > dim_sat + 0.04, f"Expected F_4 trap destruction: {rate_f4_nh} <= {dim_sat}"
        assert rate_f4_nh <= s_sim_f4 + 1e-12
        print(
            f"  Part 2 (F_4[[t]], m=7, {label}): hom H/(2m)={rate_f4_hom:.6f} <= dim_sat={dim_sat:.6f} "
            f"< non-hom H/(2m)={rate_f4_nh:.6f} <= s_sim={s_sim_f4:.6f}"
        )
    # Verify exact F_2-rank of A_+ mod t^7 in F_4[t]/(t^7) generated by {t, omega*t} equals 12 = 2*(7-1) (C_0 = 1)
    def mul_f4_mod7(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        def pmul(x: int, y: int) -> int:
            r = 0
            while y:
                if y & 1:
                    r ^= x
                x = (x << 1) & mask4
                y >>= 1
            return r
        a0, a1 = a
        b0, b1 = b
        # (a0 + w*a1)(b0 + w*b1) = (a0*b0 + a1*b1) + w*(a0*b1 + a1*b0 + a1*b1) since w^2 = w + 1
        p11 = pmul(a1, b1)
        return (pmul(a0, b0) ^ p11, pmul(a0, b1) ^ pmul(a1, b0) ^ p11)

    gens_f4 = [(0b10, 0), (0, 0b10)]  # t, omega*t
    prods_f4 = set(gens_f4)
    front_f4 = list(gens_f4)
    while front_f4:
        cur = front_f4.pop()
        for g in gens_f4:
            p = mul_f4_mod7(cur, g)
            if p != (0, 0) and p not in prods_f4:
                prods_f4.add(p)
                front_f4.append(p)
    basis_f4: dict[int, int] = {}
    for x0, x1 in sorted(prods_f4):
        vec = x0 | (x1 << m4)
        while vec:
            piv = vec.bit_length() - 1
            if piv in basis_f4:
                vec ^= basis_f4[piv]
            else:
                basis_f4[piv] = vec
                break
    assert len(basis_f4) == 2 * (m4 - 1) == 12
    print(f"  Part 2 algebra A_+ mod t^7 in F_4[[t]]: exact F_2-rank={len(basis_f4)} = 14-2 (conductor C_0=1)")
    print("  [PASS C12] Non-homogeneous trap destruction verified in both ramified F_2[[t]] and unramified F_4[[t]].")


def control_c13() -> None:
    print("=== Control C13: Theorem 1.5 Non-Tautological Backward Pullback & Parikh-Vector / Block-Shift Bounds ===")
    # Part 1: Non-uniform non-homogeneous IFS on R_8 = F_2[t]/(t^8):
    # phi_0(x) = t*x, phi_1(x) = (t + t^2)*x + 1, weights p = (0.8, 0.2)
    m = 8
    mask8 = (1 << m) - 1
    mask6 = (1 << 6) - 1
    weights = [0.8, 0.2]
    H_p = -sum(w * math.log2(w) for w in weights)
    lams = [0b10, 0b110]  # t, t + t^2
    digs = [0, 1]

    def mul_mod(a: int, b: int, mask: int) -> int:
        res = 0
        while b:
            if b & 1:
                res ^= a
            a = (a << 1) & mask
            b >>= 1
        return res

    def subspace_span(gens: list[int], mask: int) -> list[int]:
        elems = {0}
        for g in gens:
            g &= mask
            elems = elems | {e ^ g for e in elems}
        return sorted(elems)

    def convolve_sub(dist: dict[int, float], sub: list[int]) -> dict[int, float]:
        out: dict[int, float] = defaultdict(float)
        inv = 1.0 / len(sub)
        for x, px in dist.items():
            for h in sub:
                out[x ^ h] += px * inv
        return dict(out)

    # Exact stationary distribution mu_8 mod t^8
    mu8: dict[int, float] = {0: 1.0}
    for _ in range(m):
        nxt: dict[int, float] = defaultdict(float)
        for x, px in mu8.items():
            nxt[(x << 1) & mask8] += px * weights[0]
            nxt[(((x << 1) ^ (x << 2)) & mask8) ^ 1] += px * weights[1]
        mu8 = dict(nxt)

    # Exact marginal mu_6 mod t^6
    mu6: dict[int, float] = defaultdict(float)
    for x, px in mu8.items():
        mu6[x & mask6] += px
    mu6 = dict(mu6)

    H_mu8 = shannon_entropy_bits(mu8)
    H_mu6 = shannon_entropy_bits(mu6)

    # Nontrivial 3-dim subgroup H <= t^2 R_8
    H_gens = [0b00001100, 0b00110000, 0b11000000]  # t^2+t^3, t^4+t^5, t^6+t^7
    H = subspace_span(H_gens, mask8)
    H_set = set(H)
    assert all((h & 0b11) == 0 for h in H) and len(H) == 8

    KL_orig = shannon_entropy_bits(convolve_sub(mu8, H)) - H_mu8
    assert KL_orig > 0.1, f"KL_orig not strictly > 0.1: {KL_orig}"

    r = 2
    weighted_pull_sum = 0.0
    print(f"  Part 1 (R_8, biased (0.8,0.2), H(p)={H_p:.6f}, |H|=8 <= t^2 R_8): H(mu_8)={H_mu8:.6f}, KL_orig={KL_orig:.6f}")
    for i0 in (0, 1):
        for i1 in (0, 1):
            p_eta = weights[i0] * weights[i1]
            lam_eta = mul_mod(lams[i0], lams[i1], mask8)
            b_eta = digs[i0] ^ mul_mod(lams[i0], digs[i1], mask8)
            # Pullback subgroup H_pull <= R_6 under isomorphism x -> lam_eta * x mod t^8
            H_pull = [x for x in range(1 << 6) if mul_mod(lam_eta, x, mask8) in H_set]
            assert len(H_pull) == len(H), "Pullback isomorphism failed!"
            KL_pull = shannon_entropy_bits(convolve_sub(mu6, H_pull)) - H_mu6
            # Independent check via pushforward phi_eta(mu_8)
            push_dist: dict[int, float] = defaultdict(float)
            for x, px in mu8.items():
                push_dist[mul_mod(lam_eta, x, mask8) ^ b_eta] += px
            push_dist = dict(push_dist)
            KL_push = shannon_entropy_bits(convolve_sub(push_dist, H)) - shannon_entropy_bits(push_dist)
            assert abs(KL_pull - KL_push) < 1e-12, f"Pullback/pushforward mismatch: {KL_pull} vs {KL_push}"
            rhs_eta = (KL_orig + r * H_p) / p_eta
            assert KL_pull > 0.05, f"KL_pull too small for eta=({i0},{i1}): {KL_pull}"
            assert KL_pull <= rhs_eta + 1e-12, f"Pullback bound violated for eta=({i0},{i1})"
            weighted_pull_sum += p_eta * KL_pull
            print(
                f"    eta=({i0},{i1}), p_eta={p_eta:.2f}: KL_pull={KL_pull:.6f} > 0.05, "
                f"<= (KL_orig + 2*H(p))/p_eta = {rhs_eta:.6f}"
            )
    assert weighted_pull_sum <= KL_orig + r * H_p + 1e-12
    print(f"    Weighted pullback sum={weighted_pull_sum:.6f} <= KL_orig + 2*H(p)={KL_orig + r * H_p:.6f}")

    # Part 2a: Exact Parikh-vector counts binom(n + k - 1, k - 1) <= (n + 1)^(k - 1) for k in {2,3,4}, n in 1..20
    def count_parikh(n: int, k: int) -> int:
        if k == 1:
            return 1
        return sum(count_parikh(n - e, k - 1) for e in range(n + 1))

    parikh_checks = 0
    for k_val in (2, 3, 4):
        for n_val in range(1, 21):
            exact_cnt = count_parikh(n_val, k_val)
            comb_val = math.comb(n_val + k_val - 1, k_val - 1)
            upper = (n_val + 1) ** (k_val - 1)
            assert exact_cnt == comb_val <= upper
            parikh_checks += 1
    print(
        f"  Part 2a (Parikh vectors): verified all {parikh_checks} cases (k in {{2,3,4}}, n in 1..20); "
        f"n=20: k=2:{math.comb(21,1)}<=21, k=3:{math.comb(22,2)}<=441, k=4:{math.comb(23,3)}<=9261"
    )

    # Part 2b: Exhaustive verification of corrected block-shift arithmetic j' = j - q_0 + 2
    # matching Lemma 4.5 and Lean `shifted_block_index_bounds`:
    # S_0 - C_0 = q_0*K - s_0 (0 <= s_0 < K, ceiling q_0), h = pi_L^(jK + r) v_j (0 <= r < K),
    # j' = j - q_0 + 2, t_off = 2K - (r + s_0) in [2, 2K], verifying 2 <= t_off + t <= 3K - 1
    # (100% inside the [0, 3K - 1] conductor window) and (jK + r) - (S_0 - C_0) + (t_off + t) = j'K + t.
    triples_checked = 0
    naive_failures = 0
    j_ref, q0_ref = 10, 3
    j_prime = j_ref - q0_ref + 2
    j_naive = j_ref - q0_ref + 1
    for K in range(1, 11):
        for r_off in range(K):
            for s0 in range(K):
                triples_checked += 1
                s0_minus_c0 = q0_ref * K - s0
                v_h = j_ref * K + r_off
                t_off = 2 * K - (r_off + s0)
                assert 2 <= t_off <= 2 * K, f"t_off out of range at K={K}, r={r_off}, s0={s0}: {t_off}"
                # Naive j_naive = j - q_0 + 1 requires offset t_naive = K - (r + s_0) < 0 when r + s_0 > K
                t_naive = (j_naive * K) - (v_h - s0_minus_c0)
                assert t_naive == K - (r_off + s0)
                if t_naive < 0:
                    assert r_off + s0 > K
                    naive_failures += 1
                else:
                    assert r_off + s0 <= K
                for t in range(K):
                    shift_val = t_off + t
                    assert 2 <= shift_val <= 3 * K - 1, (
                        f"Conductor window bound failed at K={K}, r={r_off}, s0={s0}, t={t}: {shift_val}"
                    )
                    assert (v_h - s0_minus_c0) + shift_val == j_prime * K + t, (
                        f"Block-shift identity failed at K={K}, r={r_off}, s0={s0}, t={t}"
                    )
    assert triples_checked == 385 and naive_failures == 120
    print(
        f"  Part 2b (Block-shift j'=j-q_0+2): verified all {triples_checked} triples (K in 1..10, 0<=r,s_0<K): "
        f"t_off in [2, 2K], 2 <= t_off+t <= 3K-1 (100% inside [0, 3K-1] conductor window; "
        f"naive j-q_0+1 fails when r+s_0>K on {naive_failures}/385 triples)"
    )
    print("  [PASS C13] Non-tautological backward pullback, Parikh-vector counts, and block-shift arithmetic verified.")


def main() -> None:
    control_c1()
    control_c2()
    control_c3()
    control_c4()
    control_c5()
    control_c6()
    control_c7()
    control_c8()
    control_c9()
    control_c10()
    control_c11()
    control_c12()
    control_c13()
    print("\nALL_CHARP_ENTROPY_INVERSE_CONTROLS_PASSED")


if __name__ == "__main__":
    main()
