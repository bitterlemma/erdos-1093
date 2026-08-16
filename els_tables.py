#!/usr/bin/env python3
"""
ELS93 Tables 2 and 3, transcribed, plus a row-by-row comparison against our
own enumeration.

Source: P. Erdos, C. B. Lacampagne, J. L. Selfridge, "Estimates of the least
prime factor of a binomial coefficient", Math. Comp. 61 (1993) 215-224,
Tables 2 (deficiency d > 1) and 3 (deficiency d = 1).

Transcription conventions in the paper:
  "*"  after N means N = g(k)  (an annotation only; no arithmetic content)
  "+1" after N means N and N+1 are BOTH solutions -- expanded here.

WARNING: these rows come from a PDF-to-text
rendering, which is exactly the artefact class that silently corrupts table
cells.  Two rows of Table 3 arrived visibly mangled, with a missing comma
between two entries:
     k=15  "719*799"       read as 719, 799
     k=32  "371942*1828859" read as 371942, 1828859
     k=34  "69614*657719"   read as 69614, 657719
In each case the "*" is the g(k) annotation and the comma was dropped.  Our
enumeration independently produces both members of each pair, which is what
settles the reading -- we do not trust the rendering for any load-bearing digit.

A fourth cell was corrupted in a way that a comma cannot explain, and it is the
one that mattered.  The scispace rendering gives the first k=96 entry as
709762778251372 (15 digits).  That number is NOT a solution and cannot be one:
C(709762778251372, 96) is divisible by 3, 7, 11, 13, 17, 29, 31, 47, ..., so it
is not even good, verified independently by Lemma 1's digit test and by trial
division of the binomial coefficient itself.  Our enumeration -- complete at
k=96 relative to Lemma 2 -- instead returns 7097627778251372 (16 digits), which
is good with deficiency 1.  The authoritative AMS PDF
(www.ams.org/journals/mcom/1993-61-203/S0025-5718-1993-1199990-6) prints
7097627778251372, confirming that the rendering dropped a digit.  The value
below is the AMS one.
"""

# Table 2: deficiency > 1.  (d, k, [N values])
TABLE2 = [
    (9, 28, [284]),
    (4, 11, [47]),
    (3, 10, [46, 47]),      # 46+1
    (3, 16, [241]),
    (3, 25, [2105]),
    (3, 27, [1119]),
    (3, 33, [6459]),
    (2, 4, [7]),            # N=7 < 2k=8: present in ELS, excluded by erdosproblems.com's n>=2k
    (2, 8, [44]),
    (2, 10, [74]),
    (2, 12, [174]),
    (2, 14, [239]),
    (2, 27, [5179]),
    (2, 28, [8413, 8414]),  # 8413+1
    (2, 42, [96622]),
]

# Table 3: deficiency == 1.  k -> [N values]
TABLE3 = {
    3: [7],
    4: [13, 14],
    5: [23],
    6: [62],
    7: [143],
    8: [89, 143],
    9: [319, 509],
    10: [94, 95, 122, 187, 286, 319, 362, 367, 635],
    11: [1391],
    12: [188, 237, 797, 3967, 5549],
    14: [719],
    15: [719, 799, 2319, 3967, 5471, 10015],
    16: [566, 1241, 1591, 1592, 2293, 2294, 8017, 8018, 11447, 20599, 25748,
         102967, 102968],
    17: [74267],
    18: [5718, 20599, 36474, 350074],
    19: [2099],
    23: [35423],
    26: [76922, 177659],
    27: [2239, 49279, 3834683, 70204063],
    28: [2239, 20479, 22813, 49279, 150718, 153404, 218974, 225244, 281533,
         434719, 469214, 1285213, 1285214, 1352093, 2713213, 2713214,
         16046653, 22465309, 70204063, 187210813, 187210814],
    30: [3834687, 4750206, 13572799, 17235294, 26613311, 40820414, 40820415,
         775587614],
    32: [371942, 1828859],
    34: [69614, 657719],
    35: [236663, 1869047],
    36: [239797, 336621, 1828863, 1869047, 4352423, 69537661, 69537662,
         97582118, 261813614, 300402671, 1296447917, 1296447918, 2634716718,
         7425110718],
    38: [40465463],
    39: [5776999, 13161839, 151479719, 228986799, 11732392319],
    40: [96620, 4171067, 37396798, 117929965, 228986798, 652046569, 698703290,
         18379537195, 18379537196],
    41: [3017321],
    46: [692222],
    48: [26687672013624],
    52: [17692343, 23836084, 364728823, 2083691314934, 25081469531324],
    57: [561133817, 618031933, 498565957819],
    58: [16794619, 28676734, 1589319934, 2052428219, 2385269114, 4398350459,
         12678949498, 12678949499, 42659680319, 498565957819, 8251483160059],
    59: [12678949499],
    65: [113642398319, 215662310621, 1748704870373],
    66: [138143173371874, 345496076602971874],
    70: [6910212567374, 153619118501974, 1700140546689622, 314071326474420095],
    78: [47229486938863],
    95: [216198140655426106847],
    96: [7097627778251372, 803511397376448532847],
    100: [121557162475124854],
}


def published():
    """Return {(k, N): d} for every entry of Tables 2 and 3."""
    out = {}
    for d, k, ns in TABLE2:
        for n in ns:
            out[(k, n)] = d
    for k, ns in TABLE3.items():
        for n in ns:
            out[(k, n)] = 1
    return out


def parse_run(path):
    """Parse 'RESULT k=.. N=.. d=..' lines into {(k, N): d}."""
    out = {}
    for line in open(path):
        line = line.strip()
        if not line.startswith("RESULT"):
            continue
        parts = dict(p.split("=", 1) for p in line.split()[1:])
        out[(int(parts["k"]), int(parts["N"]))] = int(parts["d"])
    return out


if __name__ == "__main__":
    import sys
    run = parse_run(sys.argv[1])
    kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 101
    pub = {kn: d for kn, d in published().items() if kn[0] <= kmax}
    run = {kn: d for kn, d in run.items() if kn[0] <= kmax}

    only_pub = sorted(set(pub) - set(run))
    only_run = sorted(set(run) - set(pub))
    both = sorted(set(pub) & set(run))
    dmismatch = [(kn, pub[kn], run[kn]) for kn in both if pub[kn] != run[kn]]

    print(f"published entries (k <= {kmax}): {len(pub)}")
    print(f"our entries       (k <= {kmax}): {len(run)}")
    print(f"in both, same deficiency        : {len(both) - len(dmismatch)}")
    print(f"in both, DEFICIENCY MISMATCH    : {len(dmismatch)}")
    for kn, a, b in dmismatch:
        print(f"    k={kn[0]} N={kn[1]}  published d={a}  ours d={b}")
    print(f"published but MISSING from ours : {len(only_pub)}")
    for k, n in only_pub:
        print(f"    k={k} N={n} (published d={pub[(k, n)]})")
    print(f"ours but NOT in published table : {len(only_run)}")
    for k, n in only_run:
        print(f"    k={k} N={n} (our d={run[(k, n)]})")

    # per-k row-by-row
    print("\nrow-by-row (k: published | ours)")
    ks = sorted({k for k, _ in pub} | {k for k, _ in run})
    for k in ks:
        p = sorted(n for kk, n in pub if kk == k)
        r = sorted(n for kk, n in run if kk == k)
        flag = "OK  " if p == r else "DIFF"
        print(f"  {flag} k={k:3d}  n_pub={len(p):2d} n_ours={len(r):2d}"
              + ("" if p == r else f"\n        pub ={p}\n        ours={r}"))
