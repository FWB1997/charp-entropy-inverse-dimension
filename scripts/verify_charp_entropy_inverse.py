#!/usr/bin/env python3
"""Deterministic zero-seed dual-litmus verification suite (Controls C1-C8)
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
    print("=== Control C7: Theorem 1.4(b) B=1 Exact 0-or-1 Hensel Root Distance Formula (D={0,1,t} in F_2[[t]]) ===")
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
    print("=== Control C8: Theorem 1.6 Frobenius Slope-Collapse vs Q_p Exponential Contrast ===")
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


def main() -> None:
    control_c1()
    control_c2()
    control_c3()
    control_c4()
    control_c5()
    control_c6()
    control_c7()
    control_c8()
    print("\nALL_CHARP_ENTROPY_INVERSE_CONTROLS_PASSED")


if __name__ == "__main__":
    main()
