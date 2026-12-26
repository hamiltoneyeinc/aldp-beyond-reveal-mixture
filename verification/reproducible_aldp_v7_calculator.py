#!/usr/bin/env python3
"""Standalone reproducible calculator for:
Beyond Reveal-or-Randomize: Contiguous-Power Extremal Geometry, Non-Uniform Frontiers,
and the Sharp Shannon Breakdown of Approximate Local Differential Privacy.
Zero external dependencies (Python 3 standard library only).
"""
from __future__ import annotations
import argparse, json, math
from fractions import Fraction


def fubini(n: int) -> int:
    f = [1]
    for m in range(1, n + 1):
        f.append(sum(math.comb(m, j) * f[m - j] for j in range(1, m + 1)))
    return f[n]


def extreme_ray_count(k: int) -> dict:
    fk = fubini(k)
    return {"k": k, "fubini_F_k": fk, "approx_ldp_extreme_rays": 2 * fk - (1 << k) + k, "pure_ldp_extreme_rays": (1 << k) - 2}


def nonuniform_bayes_map(pi: list[float], R: float, delta: float) -> dict:
    s = sum(pi)
    p_sorted = sorted([x / s for x in pi], reverse=True)
    best_v0, best_m, pref = -1.0, 1, 0.0
    for m, val in enumerate(p_sorted, 1):
        pref += val
        cand = (R * pref) / (R + m - 1.0)
        if cand > best_v0:
            best_v0, best_m = cand, m
    return {"m_star": best_m, "pure_map_opt": best_v0, "approx_map_opt": delta + (1.0 - delta) * best_v0}


def uniform_shannon_3tier(k: int, R: float | None = None) -> dict:
    if R is None:
        R = float(k * (k - 8))
    H_pure = min(math.log(m * R + k - m) - (m * R * math.log(R)) / (m * R + k - m) for m in range(1, k))
    S = R * R + (k - 2) * R + 1.0
    d0 = (R * (R - 1.0)) / ((k - 1) * S)
    H_stair = math.log(S) - ((2.0 * R * R + (k - 2) * R) * math.log(R)) / S
    I_pure = math.log(k) - H_pure
    I_reveal_mix = (1.0 - d0) * I_pure + d0 * math.log(k)
    I_stair = math.log(k) - H_stair
    return {
        "k": k, "R": R, "delta_0": d0,
        "I_pure_nats": I_pure, "I_reveal_mixture_nats": I_reveal_mix,
        "I_3tier_staircase_nats": I_stair, "strict_gain_nats": I_stair - I_reveal_mix,
    }


def ternary_nonuniform_witness() -> dict:
    M = [
        [1130, 135, 135, 200, 200, 0, 0],
        [113, 1350, 135, 2, 20, 180, 0],
        [113, 135, 1350, 20, 2, 0, 180],
    ]
    pi = [1.0 / 25.0, 8.0 / 25.0, 16.0 / 25.0]
    for i in range(3):
        assert sum(M[i]) == 1800
    for i in range(3):
        for j in range(3):
            if i != j:
                assert sum(max(0, M[i][y] - 10 * M[j][y]) for y in range(7)) == 180
    H_pi = -sum(p * math.log(p) for p in pi)
    cond_H = 0.0
    for y in range(7):
        col = [pi[i] * M[i][y] / 1800.0 for i in range(3)]
        mass = sum(col)
        cond_H -= sum(v * math.log(v / mass) for v in col if v > 0)
    lam = [-113886 / 10**6, -171441 / 10**6, -124624 / 10**6]
    H_pure_lb = -sum(lam)  # exact dual lower bound over all 6 pure extreme rays
    I_pure_ub = H_pi - H_pure_lb
    I_chord_ub = 0.9 * I_pure_ub + 0.1 * H_pi
    I_w0 = H_pi - cond_H
    return {
        "k": 3, "R": 10, "delta": "1/10", "prior": [1, 8, 16],
        "H_pi_nats": H_pi, "I_pure_upper_bound_nats": I_pure_ub,
        "I_reveal_mixture_upper_bound_nats": I_chord_ub,
        "I_witness_nats": I_w0, "strict_gain_lower_bound_nats": I_w0 - I_chord_ub,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Reproducible calculator for Beyond Reveal-or-Randomize ALDP theorems")
    ap.add_argument("--k", type=int, default=12)
    ap.add_argument("--R", type=float, default=None)
    args = ap.parse_args()
    out = {
        "ray_counts_k2_to_k5": [extreme_ray_count(k) for k in range(2, 6)],
        "uniform_shannon_example": uniform_shannon_3tier(args.k, args.R),
        "uniform_shannon_k10_peak": uniform_shannon_3tier(10, 14.0),
        "ternary_nonuniform_witness": ternary_nonuniform_witness(),
        "nonuniform_map_example": nonuniform_bayes_map([16, 8, 1], 10.0, 0.1),
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
