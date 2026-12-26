#!/usr/bin/env python3
"""Standalone 80-digit flint.arb interval verifier for Beyond Reveal-or-Randomize ALDP theorems."""
from __future__ import annotations
import json, math
from flint import arb, ctx

ctx.dps = 80


def arb_H_pure_m(k: int, R: int, m: int) -> arb:
    D = arb(m * R + (k - m))
    return D.log() - (arb(m * R) * arb(R).log()) / D


def arb_H_3tier(k: int, R: int) -> tuple[arb, arb]:
    S = arb(R * R + (k - 2) * R + 1)
    d = arb(R * (R - 1)) / (arb(k - 1) * S)
    H = S.log() - (arb(2 * R * R + (k - 2) * R) * arb(R).log()) / S
    return d, H


def main() -> int:
    fub = [1]
    for n in range(1, 7):
        fub.append(sum(math.comb(n, j) * fub[n - j] for j in range(1, n + 1)))
    assert [2 * fub[k] - (1 << k) + k for k in range(2, 6)] == [4, 21, 138, 1055]

    for k in list(range(10, 26)) + [50, 100, 1000]:
        R = k * (k - 8)
        H1 = arb_H_pure_m(k, R, 1)
        if k <= 25:
            for m in range(2, k):
                assert arb_H_pure_m(k, R, m) - H1 > 0
        else:
            assert arb((R - 1) * (R + k - 1)) - arb(k * R) * arb(R).log() > 0
        d, Hp = arb_H_3tier(k, R)
        assert (arb(1) - d) * H1 - Hp > 0

    pi3 = [arb(1) / arb(25), arb(8) / arb(25), arb(16) / arb(25)]

    def u_sh(r: tuple[int, int, int]) -> arb:
        s = sum(pi3[i] * arb(r[i]) for i in range(3))
        tot = arb(0)
        for i in range(3):
            if r[i] > 0:
                pw = pi3[i] * arb(r[i])
                tot += pw * (pw / s).log()
        return tot

    lam = [arb(v) / arb(10**6) for v in (-113886, -171441, -124624)]
    for r in [(10, 1, 1), (1, 10, 1), (1, 1, 10), (10, 10, 1), (10, 1, 10), (1, 10, 10)]:
        assert sum(lam[i] * arb(r[i]) for i in range(3)) - u_sh(r) > 0

    M = [
        [1130, 135, 135, 200, 200, 0, 0],
        [113, 1350, 135, 2, 20, 180, 0],
        [113, 135, 1350, 20, 2, 0, 180],
    ]
    for i in range(3):
        assert sum(M[i]) == 1800
        for j in range(3):
            if i != j:
                assert sum(max(0, M[i][y] - 10 * M[j][y]) for y in range(7)) == 180
    V_d = sum(u_sh((M[0][y], M[1][y], M[2][y])) / arb(1800) for y in range(7))
    gap = V_d - (arb(9) / arb(10)) * sum(lam)
    assert gap > arb(27817) / arb(10**8)
    print(json.dumps({"arb_dps": 80, "ternary_gap_nats": str(gap.mid())[:22], "all_passed": True}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
