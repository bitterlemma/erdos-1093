#!/usr/bin/env python3
"""Fire controls for the independent re-enumeration (indep.c).

Every control here is written against a KNOWN, EXTERNALLY PUBLISHED value:
ELS93 Tables 2 and 3, the ELS93 prose claims U1/U2/U3 quoted in
our internal audit notes, and OEIS A003458's b-file (Williams/Webster)
for the Erdos-Selfridge function g(k).

Goodness and smoothness are recomputed here in Python from the definition,
sharing nothing with indep.c: C(N,k) is formed exactly and gcd'd with k!.

usage: controls_indep.py <indep output file>
"""
import os, re, sys, math
from math import gcd

# The parent directory, which carries els_tables.py and b003458.txt.  An
# absolute author path made this unrunnable anywhere else; the third-pass
# reviewer named it (2026-08-13).
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
from els_tables import TABLE2, TABLE3           # published data only

def primes_upto(n):
    return [p for p in range(2, n+1) if all(p % q for q in range(2, int(p**0.5)+1))]

def is_good(N, k):
    """no prime p <= k divides C(N,k) -- by exact construction of C(N,k)"""
    if N < k:
        return False
    return gcd(math.comb(N, k), math.factorial(k)) == 1

def deficiency(N, k):
    ps = primes_upto(k)
    d = 0
    for j in range(1, k+1):
        m = N - k + j
        for p in ps:
            while m % p == 0:
                m //= p
        if m == 1:
            d += 1
    return d

def load(path):
    res = {}
    for line in open(path):
        m = re.match(r'RESULT k=(\d+) N=(\d+) d=(\d+)', line)
        if m:
            k, N, d = int(m.group(1)), int(m.group(2)), int(m.group(3))
            res.setdefault(k, {})[N] = d
    return res

def main():
    res = load(sys.argv[1])
    kmax = max(res)
    fails = []
    def chk(name, ok, detail=""):
        print(f"{'PASS' if ok else 'FAIL'}  {name}{(' -- ' + detail) if detail else ''}")
        if not ok:
            fails.append(name)

    # ---- F1: every published ELS table entry is present, with the same d ----
    missing, wrongd, npub = [], [], 0
    for d, k, Ns in TABLE2:
        for N in Ns:
            npub += 1
            if k > kmax: continue
            if N not in res.get(k, {}): missing.append((k, N, d))
            elif res[k][N] != d: wrongd.append((k, N, d, res[k][N]))
    for k, Ns in TABLE3.items():
        for N in Ns:
            npub += 1
            if k > kmax: continue
            if N not in res.get(k, {}): missing.append((k, N, 1))
            elif res[k][N] != 1: wrongd.append((k, N, 1, res[k][N]))
    chk(f"F1  all {npub} published ELS93 Table 2+3 entries present with matching d",
        not missing and not wrongd,
        f"missing={missing[:5]} wrong_d={wrongd[:5]}")

    # ---- U1 / U2: ELS prose, restricted to the published domain N >= 2k ----
    def hits_ge_2k(k):
        return {N: d for N, d in res.get(k, {}).items() if N >= 2*k}
    empty42 = sorted(k for k in range(3, 43) if not hits_ge_2k(k))
    chk("U1  k<=42 with no positive-deficiency good N (domain N>=2k)",
        empty42 == [13, 20, 21, 22, 24, 29, 31, 37], f"got {empty42}")

    if kmax >= 101:
        nonempty = sorted(k for k in range(43, 102) if hits_ge_2k(k))
        dgt1 = sorted(k for k in range(43, 102) if any(d > 1 for d in hits_ge_2k(k).values()))
        chk("U2  43<=k<=101: exactly 13 values of k, none with d>1 (domain N>=2k)",
            nonempty == [46, 48, 52, 57, 58, 59, 65, 66, 70, 78, 95, 96, 100] and not dgt1,
            f"nonempty={nonempty} d>1 at {dgt1}")

    # ---- F2 / F3 / U3: the Erdos-Selfridge function g(k), OEIS A003458 ----
    g = {}
    for line in open(f"{HERE}/b003458.txt"):
        line = line.strip()
        if not line or line.startswith('#'): continue
        a, b = line.split()
        g[int(a)] = int(b)

    badgood = [k for k in range(2, min(kmax, 149)+1) if k in g and not is_good(g[k], k)]
    chk(f"F2  every g(k), 2<=k<=min({kmax},149), is good by direct gcd(C(g,k),k!)",
        not badgood, f"not good at k={badgood}")

    dg = {k: deficiency(g[k], k) for k in range(2, min(kmax, 149)+1) if k in g}
    pos = sorted(k for k, d in dg.items() if d >= 1)
    chk("F3a d(g(k),k) >= 1 exactly at the ELS-listed k",
        pos == [3,4,5,6,7,8,10,11,12,14,15,16,19,23,25,27,28,32,33,34,41,42,46],
        f"got {pos}")
    notfound = [(k, g[k]) for k in pos if g[k] not in res.get(k, {})]
    chk("F3b every such g(k) appears in the independent enumeration at that k",
        not notfound, f"absent: {notfound}")
    d1 = sorted(k for k, d in dg.items() if d == 1 and k <= 46)
    chk("U3a exactly 11 values of k<=46 with d(g(k),k)=1",
        d1 == [3,5,6,7,15,19,23,32,34,41,46], f"got {d1}")
    tail = sorted(k for k, d in dg.items() if k > 46 and d != 0)
    chk("U3b d(g(k),k)=0 for every 46<k<=149 (ELS's own checked range)",
        not tail, f"nonzero at {tail}")

    # d agreement between indep.c and this Python recomputation, on all rows
    mismatch = [(k, N, d, deficiency(N, k)) for k in res for N, d in res[k].items()
                if d != deficiency(N, k)]
    chk("D   deficiency of every emitted row recomputed in Python agrees",
        not mismatch, f"{mismatch[:5]}")
    notgood = [(k, N) for k in res for N in res[k] if not is_good(N, k)]
    chk("G   every emitted row is genuinely good by exact gcd(C(N,k),k!)",
        not notgood, f"{notgood[:5]}")

    print("\nALL CONTROLS: " + ("PASS" if not fails else "FAIL " + str(fails)))
    return 1 if fails else 0

if __name__ == "__main__":
    sys.exit(main())
