#!/usr/bin/env python3
"""
Refutation test (a): verify ELS93 Lemma 2 and the prime-power cap, by brute force.

ELS93 conventions (primary source, Math. Comp. 61 (1993) 215-224):
  For 1 <= i <= k write  N - k + i = a_i * b_i,  where p|a_i => p <= k
                                                 and p|b_i => p > k.
  C(N,k) is "good" iff p(C(N,k)) > k  iff  prod a_i = k!  iff gcd(C(N,k),k!)=1.
  Lemma 1 (Kummer/Lucas): p does not divide C(N,k) iff every base-p digit of N
                          is >= the corresponding base-p digit of k.
  Lemma 2: if C(N,k) is good then a_i | i*C(k,i).
  Deficiency d(N,k) = #{ i : b_i = 1 }.

Claims tested here, independently of the paper's proof:
  (L2)   a_i | i*C(k,i)                    for every good C(N,k)
  (CAP)  p^v || a_i  =>  p^v <= k          for every good C(N,k)
  (PROD) prod_i a_i == k!                  (definition <-> goodness)
Goodness is decided TWICE per (N,k): by trial division of the actual binomial
coefficient (independent of Lemma 1) and by Lemma 1's digit test.
"""

import sys
from math import comb, factorial, isqrt


def primes_upto(n):
    if n < 2:
        return []
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i:: i] = bytearray(len(s[i * i:: i]))
    return [i for i in range(n + 1) if s[i]]


def split_smooth(m, ps):
    """Return (a, exps, b): a = k-smooth part of m, b = m/a, exps = {p: v}."""
    a = 1
    e = {}
    for p in ps:
        v = 0
        while m % p == 0:
            m //= p
            v += 1
        if v:
            e[p] = v
            a *= p ** v
    return a, e, m


def good_by_trial(N, k, ps):
    """Decide goodness by trial-dividing C(N,k). Independent of Lemma 1."""
    c = comb(N, k)
    return all(c % p for p in ps)


def good_by_lemma1(N, k, ps):
    """Decide goodness by base-p digit domination (Lemma 1)."""
    for p in ps:
        n_, k_ = N, k
        while k_:
            if n_ % p < k_ % p:
                return False
            n_ //= p
            k_ //= p
    return True


def run(kmax, nmax):
    fails = {"L2": [], "CAP": [], "PROD": [], "LEMMA1_DISAGREE": []}
    stats = {"good": 0, "pairs": 0, "posdef": []}
    for k in range(2, kmax + 1):
        ps = primes_upto(k)
        kf = factorial(k)
        bk = [comb(k, i) for i in range(k + 1)]
        for N in range(k + 1, nmax + 1):
            g1 = good_by_lemma1(N, k, ps)
            g2 = good_by_trial(N, k, ps)
            if g1 != g2:
                fails["LEMMA1_DISAGREE"].append((N, k, g1, g2))
                continue
            stats["pairs"] += 1
            if not g1:
                continue
            stats["good"] += 1
            prod_a = 1
            defic = 0
            for i in range(1, k + 1):
                a, e, b = split_smooth(N - k + i, ps)
                prod_a *= a
                if b == 1:
                    defic += 1
                if (i * bk[i]) % a != 0:
                    fails["L2"].append((N, k, i, a, i * bk[i]))
                for p, v in e.items():
                    if p ** v > k:
                        fails["CAP"].append((N, k, i, p, v))
            if prod_a != kf:
                fails["PROD"].append((N, k, prod_a, kf))
            if defic > 0 and N >= 2 * k:
                stats["posdef"].append((k, N, defic))
    return fails, stats


if __name__ == "__main__":
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    fails, stats = run(kmax, nmax)
    print(f"range: 2 <= k <= {kmax}, k+1 <= N <= {nmax}")
    print(f"(N,k) pairs where the two goodness tests agreed: {stats['pairs']}")
    print(f"good binomial coefficients found: {stats['good']}")
    for key in ("LEMMA1_DISAGREE", "PROD", "L2", "CAP"):
        n = len(fails[key])
        extra = "" if n == 0 else f"   e.g. {fails[key][:3]}"
        print(f"  {key:16s} violations: {n}{extra}")
    pd = sorted(stats["posdef"])
    print(f"positive-deficiency examples with N >= 2k in range: {len(pd)}")
    for k, N, d in pd:
        print(f"    k={k:3d} N={N:8d} d={d}")
