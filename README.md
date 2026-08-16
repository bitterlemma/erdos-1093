# erdos-1093 — the ELS93 deficiency table, extended from k ≤ 101 to k ≤ 160

Artifacts for a computational contribution to
[Erdős problem #1093](https://www.erdosproblems.com/1093), posted on its
[forum thread](https://www.erdosproblems.com/forum/thread/1093) by the
Bitter Lemma project (`bitterlemma@gmail.com` — monitored; questions and
requests answered).

## The claim

Erdős, Lacampagne and Selfridge, *Estimates of the least prime factor of a
binomial coefficient*, Math. Comp. **61** (1993) 215–224, determined every
*good* binomial coefficient `C(N,k)` with positive deficiency for `k ≤ 101`
(`C(N,k)` is good if no prime `p ≤ k` divides it; its deficiency is
`#{0 ≤ i < k : N−i is k-smooth}`). This repository extends that determination
to `k ≤ 160`:

* all 176 published ELS93 table entries are reproduced exactly, and
* exactly **six** further entries exist for `102 ≤ k ≤ 160` under the tables'
  domain (`N > k+1`; equivalently `N ≥ 2k` — the outputs agree above `k = 4`),
  all of deficiency 1:

| k   | N |
|-----|---|
| 106 | 275204387105968945551700859 |
| 126 | 36859713316079485808433663 |
| 129 | 3180883073384828665489 |
| 136 | 11665201258379042011335164 |
| 148 | 8784118930086899149724 |
| 148 | 192726492089012046660816823 |

In particular no good coefficient with deficiency > 1 exists for
`102 ≤ k ≤ 160`, extending the range over which the ELS conjecture (their list
of 17 with `d > 1` is complete) has been verified.

**Not claimed:** anything about either infinitary headline question of #1093.
This is a finite computation.

## What is in the repository

Two independent implementations, written separately from the mathematical
definition (the second author did not read the first implementation), plus the
certificate machinery and the comparison:

```
enumerate.c            primary enumerator (divisor enumeration via ELS Lemma 2), 128-bit
enumerate256.c         the same, 256-bit accumulators (the production run)
enumerate256_cert.c    256-bit enumerator emitting per-k certificate lines
build_cert.sh          the exact, reproducible build command for the emitter
certificate.py         certificate builder/checker (recomputes per-k invariants from k alone)
certificate_selftest.py  mutation self-test for the checker (fails closed on an empty dir)
cert/                  36 certificate files: cert_k2_125.txt (aggregate, k = 2..125)
                       plus one per-k file for k = 126..160
certificate-check.json the checker's full machine-readable report (written by certificate.py)
b003458.txt            OEIS A003458 b-file, used by the independent controls
els_tables.py          the ELS93 published tables, transcribed, for the 176-row comparison
lemma2_check.py        direct verification of ELS Lemma 2 on every emitted row
els93_domain.py        the domain analysis (N > k+1 vs N ≥ 2k)
results.json           machine-readable results: entries, counts, per-k data
independent/
  indep.c              the second, independently written enumerator (GMP)
  brute.c              reduction-free brute force over all (n,k), n ≤ 1e5 (Kummer digit test)
  compare_cert.py      exact set comparison between the two enumerators
  controls_indep.py    controls for the independent implementation
  comparison.txt       the comparison output: EXACT SET COMPARISON: IDENTICAL (377 = 377 rows)
  out_2_160.txt        the independent enumerator's full output, k = 2..160
```

## Checking it

One entry by hand, in any language with big integers: form `C(N,k)`, confirm
`gcd(C(N,k), k!) = 1`, then factor the `k` consecutive integers `N−k+1 … N`
and confirm exactly one is `k`-smooth.

The full pipeline:

```
cc -O3 -o enumerate256 enumerate256.c        # primary (no external deps)
cc -O3 -o indep independent/indep.c -lgmp    # independent (needs GMP)
./build_cert.sh                              # reproducible build of the cert emitter
python3 certificate.py cert                  # verify the 36 certificate files (~1 s)
python3 independent/compare_cert.py          # exact set comparison of the two outputs
python3 independent/controls_indep.py independent/out_2_160.txt   # controls: ALL PASS
python3 lemma2_check.py                      # Lemma 2 on every emitted row
```

The per-k certificate lines are corruption checks (divisor count, divisor sum,
largest divisor, recomputable from `k` alone), not a proof of the search; the
completeness guarantee is the agreement of the two independent
implementations, and the `n ≤ 1e5` region is additionally covered by
`independent/brute.c`, which shares no reduction with either enumerator.

## Provenance

Produced with Claude (Anthropic) under human direction and review, as part of
a verification-gated campaign on the Erdős problems; every value was
re-verified by an implementation that did not produce it. The binaries'
self-reported hashes (`PROV*` lines) make rebuilds comparable; they
authenticate nothing — see the note in `enumerate256_cert.c`.

MIT licensed. © 2026 The Bitter Lemma project.
