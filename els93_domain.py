#!/usr/bin/env python3
"""What does ELS93 Table 3 actually tabulate?  Settled from the paper.

SOURCE, and it is the authoritative one.  Erdos, Lacampagne, Selfridge,
"Estimates of the Least Prime Factor of a Binomial Coefficient", Math. Comp. 61
(1993) 215-224.  DOI 10.1090/S0025-5718-1993-1199990-6, confirmed against
Crossref by title/author/journal/volume/pages before anything was quoted.  Text
pulled from the AMS PDF itself:

    https://www.ams.org/journals/mcom/1993-61-203/S0025-5718-1993-1199990-6/
        S0025-5718-1993-1199990-6.pdf

(HTTP 200, 10 pages.  A plain fetch is refused by a Cloudflare interstitial;
the PDF was retrieved through firecrawl with the pdf parser.)

Beware a title collision: Konyagin, "Estimates of the least prime factor of a
binomial coefficient", Mathematika 46 (1999) 41-55, DOI
10.1112/S0025579300007555, is a DIFFERENT paper with the same title.

THE FOUR SENTENCES THAT SETTLE THE DOMAIN, quoted verbatim from the AMS text
--------------------------------------------------------------------------
(a) the tables' inclusion rule, section 2, immediately below Table 2:

    "We ran a program (based on a more precise bound on a_i) to find binomial
     coefficients with positive deficiency for k <= 101 and all possible N.
     Tables 2 and 3 give the results of our computer search."

(b) the ambient range of N, from the definition of g(k), section 1:

    "Let g(k) be the least integer N > k + 1 such that (N choose k) is good."

(c) the table headings:

    "TABLE 2.  Binomial coefficients (N choose k) with deficiency d > 1"
    "TABLE 3.  Binomial coefficients with deficiency d(N,k) = 1"

(d) that the endpoint is computational, not mathematical, section 2:

    "Notice that in Table 3 below there is a positive deficiency at k = 100
     near the top of our search range."

So the inclusion rule is:  C(N,k) good, d(N,k) >= 1, N > k+1, k <= 101 --
Table 2 taking d > 1 and Table 3 taking d = 1.  It is NOT N >= 2k: Table 2's
first entry is (d=2, k=4, N=7), and 7 < 2k = 8.

This script proves that reading rather than asserting it: it applies each
candidate predicate to our own enumeration and reports which one reproduces the
published tables EXACTLY -- equality in both directions, not containment.

usage: els93_domain.py [indep-or-cert output file]
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

# --------------------------------------------------------------------------
# Tables 2 and 3 as printed in the AMS PDF.  Transcribed here a SECOND time,
# independently of els_tables.py, which came from a scispace rendering.
# Conventions in the paper: "*" after N means N = g(k) (an annotation with no
# arithmetic content); "+1" means N and N+1 are both solutions, expanded here.
# --------------------------------------------------------------------------

AMS_TABLE2 = [           # (d, k, [N...])
    (9, 28, [284]),
    (4, 11, [47]),
    (3, 10, [46, 47]),          # 46*+1
    (3, 16, [241]),
    (3, 25, [2105]),
    (3, 27, [1119]),
    (3, 33, [6459]),
    (2, 4, [7]),
    (2, 8, [44]),
    (2, 10, [74]),
    (2, 12, [174]),
    (2, 14, [239]),
    (2, 27, [5179]),
    (2, 28, [8413, 8414]),      # 8413+1
    (2, 42, [96622]),
]

AMS_TABLE3 = {
    3: [7],
    4: [13, 14],                                            # 13+1
    5: [23],
    6: [62],
    7: [143],
    8: [89, 143],
    9: [319, 509],
    10: [94, 95, 122, 187, 286, 319, 362, 367, 635],        # 94+1, ...
    11: [1391],
    12: [188, 237, 797, 3967, 5549],
    14: [719],
    15: [719, 799, 2319, 3967, 5471, 10015],                # "719*799"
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
    32: [371942, 1828859],                                  # "371942*1828859"
    34: [69614, 657719],                                    # "69614*657719"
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

KMAX_PUBLISHED = 101      # "for k <= 101 and all possible N"


def published_set(t2, t3):
    """(k, N, d) for every coefficient printed in Tables 2 and 3."""
    out = set()
    for d, k, Ns in t2:
        for N in Ns:
            out.add((k, N, d))
    for k, Ns in t3.items():
        for N in Ns:
            out.add((k, N, 1))
    return out


# --------------------------------------------------------------------------
# candidate domain predicates
# --------------------------------------------------------------------------
DOMAINS = {
    "N > k+1   (ELS's own g(k) range)": lambda k, N: N > k + 1,
    "N > 2k    (what C7 used)":         lambda k, N: N > 2 * k,
    "N >= 2k   (the problem page's)":   lambda k, N: N >= 2 * k,
    "N >= k    (no restriction)":       lambda k, N: N >= k,
}


def load_rows(path):
    rows = set()
    for line in open(path):
        m = re.search(r'RESULT k=(\d+) N=(\d+) d=(\d+)', line)
        if m:
            rows.add((int(m.group(1)), int(m.group(2)), int(m.group(3))))
    return rows


def main():
    src = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        HERE, "independent", "out_2_160.txt")

    ams = published_set(AMS_TABLE2, AMS_TABLE3)
    print(f"ELS93 Tables 2+3 as printed in the AMS PDF: {len(ams)} coefficients")

    # ---- 1. the AMS transcription against the scispace-derived one ----------
    from els_tables import TABLE2, TABLE3
    old = published_set(TABLE2, TABLE3)
    print(f"els_tables.py (scispace-derived, one cell AMS-corrected): {len(old)}")
    only_ams, only_old = sorted(ams - old), sorted(old - ams)
    print(f"  in AMS transcription only : {only_ams}")
    print(f"  in scispace transcription only: {only_old}")
    trans_ok = not only_ams and not only_old
    print(f"  TRANSCRIPTIONS AGREE: {trans_ok}")

    # ---- 2. which predicate reproduces the published tables exactly? --------
    rows = load_rows(src)
    print(f"\nour enumeration ({os.path.basename(src)}): {len(rows)} rows, "
          f"k up to {max(k for k, _, _ in rows)}")
    print("\nrestricting to k <= 101 and testing each candidate domain for "
          "EXACT equality with the published tables:\n")
    winners = []
    for name, pred in DOMAINS.items():
        ours = {(k, N, d) for k, N, d in rows
                if k <= KMAX_PUBLISHED and pred(k, N)}
        extra, missing = sorted(ours - ams), sorted(ams - ours)
        ok = not extra and not missing
        if ok:
            winners.append(name)
        print(f"  {name:<36} |ours|={len(ours):>4}  "
              f"extra={len(extra):>3}  missing={len(missing):>3}  "
              f"{'EXACT MATCH' if ok else ''}")
        if extra[:4] or missing[:4]:
            if extra:
                print(f"      first extra  : {extra[:4]}")
            if missing:
                print(f"      first missing: {missing[:4]}")

    # "unique" means unique AMONG THE CANDIDATES TESTED, not among all
    # logically possible predicates.  (external reviewer pass 4.)
    print(f"\nexact-match predicates, among the {len(DOMAINS)} tested: {winners}")

    # ---- 3. the paper's own prose counts, under the winning predicate -------
    if winners:
        pred = DOMAINS[winners[0]]
        ours = {(k, N, d) for k, N, d in rows if k <= 101 and pred(k, N)}
        d_gt1 = [r for r in ours if r[2] > 1]
        print(f"\nELS: \"our list of 17 binomial coefficients with deficiency "
              f"> 1\"  ->  ours: {len(d_gt1)}")
        empty = sorted(k for k in range(3, 43)
                       if not any(r[0] == k for r in ours))
        print(f"ELS: \"The only values of k <= 42 for which d = 0 for all good "
              f"N are 13, 20, 21, 22, 24, 29, 31, 37\"\n  ->  ours: {empty}")
        band = sorted(r for r in ours if r[1] < 2 * r[0])
        print(f"published entries with N < 2k (which N > 2k would have "
              f"dropped): {band}")

        # A discrepancy in the paper's own prose, found by this check and
        # reported CONDITIONALLY.  Under N > k+1 the value k = 2 also has d = 0
        # for every good N -- its only positive-deficiency rows are N = 2 and
        # N = 3, both excluded, while g(2) = 6 is good with d = 0 -- yet ELS's
        # list of such k starts at 13.  The fourth external reviewer pass confirmed
        # the arithmetic and required the conclusion be qualified: we have not
        # supplied enough surrounding prose to exclude an implicit k >= 3
        # convention, so this is "omits k=2 if read literally", not "is wrong".
        # It changes nothing here: the two readings agree at every 3<=k<=42.
        k2 = sorted(r for r in rows if r[0] == 2)
        print(f"\nk=2 rows in our enumeration: {k2}; surviving N > k+1: "
              f"{[r for r in k2 if pred(2, r[1])]}")
        print("  -> read literally with k=2 included, ELS's sentence omits "
              "k=2; the surrounding paper context should be checked for an "
              "implicit k>=3 convention before calling it an error.")

        # Where the two readings can differ at all: g(k) > 2k for k > 4
        # (Ecklund-Erdos-Selfridge, quoted by ELS), so the band k+1 < N <= 2k
        # is empty except at small k.  Checked over the whole enumeration.
        allband = sorted(r for r in rows if r[0] + 1 < r[1] <= 2 * r[0])
        print(f"\nrows anywhere in 2 <= k <= 160 with k+1 < N <= 2k: {allband}")
        print("  -> exactly ELS's Table 2 entry (d=2, k=4, N=7), as "
              "g(k) > 2k for k > 4 predicts.  This is why N > k+1 and N > 2k "
              "agree over 102 <= k <= 160: a consequence, not a definition.")

    return 0 if (trans_ok and winners) else 1


if __name__ == "__main__":
    sys.exit(main())
