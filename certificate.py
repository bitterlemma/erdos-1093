"""The end-to-end certificate verifier for the #1093 enumeration.

WHAT `COMPLETE` ASSERTS, in one sentence, as a statement about a single `k`:

    For every 1 <= i <= k, the recursion visited every divisor of
    D_i = gcd(i*C(k,i), lcm(1..k)) exactly once and computed each one exactly,
    so the emitted results are the complete set of N = a + k - i over all such
    divisors a.

The reviewer's objection was that the `COMPLETE` flag did not support that
sentence -- it reported only that no overflow was *detected* at the monitored
multiplication sites.  This file replaces the flag with an artifact, on the
#934 principle: do not ask a reader to trust the search, hand them something
they can replay without trusting the solver.

THE CHECKS ARE C1-C8.  C1-C5 below are recomputed from `k` alone, in closed
form; C6 compares the emitted record count against the run's own counter (and
see its own comment for what that does and does not establish); C7 derives the
publication's headline records from the certified rows; C8 requires the rule C7
uses to reproduce ELS93's published Tables 2 and 3 exactly.

Producing the certificate costs ~30 core-minutes; checking it costs ~2 seconds
for the whole range.  That gap is a FINGERPRINT gap, not a replay gap: this is
not the LRAT shape, because an LRAT checker re-executes every inference while
this replays aggregate identities the run supplied about itself.

  C1  NO OVERFLOW, PROVED, not checked at runtime.
      In `recurse`, the accumulator only ever holds a product of prime powers
      p_j^{e_j} with e_j <= expo[j], i.e. a DIVISOR OF D_i.  So max_i D_i bounds
      every intermediate value the enumeration ever forms, and N = a + k - i is
      at most max_i D_i + k.  max_i D_i is computable exactly from k, and

          max_i D_i  <  2^256   for every k <= 253.

      At k = 160 there are 93 bits of headroom.  This is a theorem about the
      range, not a runtime observation, and it makes `n_overflow` a redundant
      witness rather than the guarantee.
      Cross-check that the theorem describes THIS code: max_i D_i first reaches
      2^128 at exactly k = 126, which is exactly where the 128-bit build first
      reported an overflow.  Predicted and observed ceilings coincide.

  C2  EVERY BRANCH VISITED.  The emitted `ndiv` must equal sum_i tau(D_i),
      recomputed here by forming i*C(k,i) as an exact integer and factoring it.
      A skipped branch or a mis-derived exponent vector changes this.

  C3  EVERY LEAF VALUE CORRECT.  The emitted `sigma` must equal
      sum_i sigma(D_i) mod (2^61 - 1), where sigma(D) = prod_p (1 + p + ... +
      p^{e_p}) in closed form.  C2 cannot see a bug that multiplies by the wrong
      prime -- tau depends only on the exponents -- and C3 can.
      C3 IS A DETERMINISTIC CHECKSUM AND SUPPLIES NO PROBABILISTIC SOUNDNESS
      BOUND.  The modulus is fixed and public, there is no random challenge and
      no stated fault distribution, so "a wrapped value would have to hit the
      right residue by chance" -- which this docstring used to say -- is not a
      claim that can be made.  (external reviewer, 2026-08-13.)

  C4  THE LARGEST DIVISOR.  The emitted `maxdiv` must equal max_i D_i exactly.
      This is C1's empirical half: the run reports the biggest number it ever
      built, and it must be the number the proof says bounds everything.

  C5  THE RECORDS.  Every emitted RESULT is re-derived from the problem
      statement -- goodness by Legendre valuations (not the digit test the
      enumerator uses), deficiency by trial division.

WHAT THE PROVENANCE CHAIN ESTABLISHES, AND WHAT IT DOES NOT.  Read this before
reading `PROV` as authentication, because it is not authentication.

  THE WORDING BELOW IS THE CROSS-REFEREE'S OWN, ADOPTED VERBATIM AFTER IT
  RULED THE PREVIOUS PARAGRAPH FALSE AS WRITTEN.  What that paragraph claimed
  -- "all shards came from the same executable image", and that shards from
  different invocations "cannot be silently combined" -- is not what any of
  this establishes; the second was facially wrong, since the certificate is
  deliberately made of many invocations.

      The verifier establishes internal consistency of the archived
      declarations: every shard has exactly one provenance header, declares the
      committed source hash and `all-n` mode, declares the same
      executable-digest string as the other shards, and has a declared range
      consistent with its file name and CERT records.  In an unmodified honest
      run, the executable digest is a useful correlation and rebuild-comparison
      label.  The verifier does not establish that any shard was produced by
      the declared executable, compiler, build command, architecture, or
      invocation, and the provenance fields are not authenticated.

  THE GUARANTEE IS ELSEWHERE.  That the rows are right rests on the
  independent re-enumeration of our internal audit notes -- separately written code
  that reproduced all 377 rows -- which the external reviewer audited by hand.
  Provenance is a convenience for tracing which run produced which file.  No
  text in this repository may present it as more than that.

REFUSAL.  Following the lesson from `reviewer_reenumerate.py`: this verifier is
unable to report success on work it did not do.  It exits non-zero if any k in
the claimed range has no CERT line, if any k is INCOMPLETE, or if any check
fails.  A missing certificate is a failure, never a silent skip.

Usage:
    ../.venv/bin/python certificate.py cert/            # verify a directory
    ../.venv/bin/python certificate.py cert/ --kmax 160
"""

import glob
import hashlib
import json
import os
import re
import sys
from math import comb, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_M = 2305843009213693951          # 2^61 - 1, the modulus the emitter uses
W256 = 1 << 256
W128 = 1 << 128


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if s[p]:
            s[p * p::p] = bytearray(len(s[p * p::p]))
    return [i for i, b in enumerate(s) if b]


def exponents(k, i, ps):
    """The exponent vector of D_i = gcd(i*C(k,i), lcm(1..k)).

    Formed by dividing the exact integer i*C(k,i), not by Legendre's formula,
    so this shares no arithmetic with the C code it is checking."""
    m = i * comb(k, i)
    out = []
    for p in ps:
        cap, q = 0, p
        while q <= k:
            cap += 1
            if q > k // p:
                break
            q *= p
        v = 0
        while m % p == 0:
            m //= p
            v += 1
        out.append(min(v, cap))
    return out


def k_invariants(k):
    """(sum_i tau(D_i), sum_i sigma(D_i) mod M, max_i D_i) from k alone."""
    ps = primes_upto(k)
    tau_tot, sig_tot, maxD = 0, 0, 0
    for i in range(1, k + 1):
        exps = exponents(k, i, ps)
        tau, sig, D = 1, 1, 1
        for p, e in zip(ps, exps):
            tau *= e + 1
            sig *= (p ** (e + 1) - 1) // (p - 1)     # 1 + p + ... + p^e
            D *= p ** e
        tau_tot += tau
        sig_tot = (sig_tot + sig) % CERT_M
        if D > maxD:
            maxD = D
    return tau_tot, sig_tot, maxD


# ------------------------------------------------------------------ C5 helpers

def vp_binom(N, k, p):
    v, q, M = 0, p, N - k
    while q <= N:
        v += N // q - k // q - M // q
        if q > N // p:
            break
        q *= p
    return v


def is_good(N, k, ps):
    return all(vp_binom(N, k, p) == 0 for p in ps)


def deficiency(N, k, ps):
    d = 0
    for i in range(1, k + 1):
        m = N - k + i
        for p in ps:
            while m % p == 0:
                m //= p
        if m == 1:
            d += 1
    return d


# --------------------------------------------------------------------- parsing

CERT_RE = re.compile(r"^CERT k=(\d+) ndiv=(\d+) sigma=(\d+) maxdiv=(\d+)"
                     r"(?: nposdef=(\d+) nhits=(\d+) maxhits=(\d+))?\s*$")
SUMM_RE = re.compile(r"^k=(\d+) candidates=(\d+) good=(\d+) posdef_hits=(\d+) "
                     r"overflow=(\d+) (COMPLETE|INCOMPLETE)\s*$")
RES_RE = re.compile(r"^\s*RESULT k=(\d+) N=(\d+) d=(\d+)\s*$")
PROV_RE = re.compile(r"^PROV mode=(\S+) src_sha256=(\S+) exe_sha256=(\S+) "
                     r"arch=(\S+) kmin=(\d+) kmax=(\d+) argv=(.*)$")
PROVCC_RE = re.compile(r"^PROVCC (.*)$")
PROVBUILD_RE = re.compile(r"^PROVBUILD (.*)$")
# Certificate file names are NOT inert packaging.  One of the two forms below
# is required, and the range it names must equal the range the shard's own PROV
# line declares, which must in turn equal the set of CERT lines the shard
# carries.  The reviewer's finding was that `read_certs` gave file names no
# semantics, so a line for k=150 sitting in cert_k151.txt was accepted; the
# choice offered was "enforce the convention or declare it transport-only".
# Enforced.
FNAME_ONE_RE = re.compile(r"^cert_k(\d+)\.txt$")
FNAME_RANGE_RE = re.compile(r"^cert_k(\d+)_(\d+)\.txt$")

# The headline claim the publication makes, transcribed by hand.  C7 requires
# the certified rows to imply exactly this and nothing else.
CLAIMED_NEW = [
    (106, 275204387105968945551700859, 1),
    (126, 36859713316079485808433663, 1),
    (129, 3180883073384828665489, 1),
    (136, 11665201258379042011335164, 1),
    (148, 8784118930086899149724, 1),
    (148, 192726492089012046660816823, 1),
]


def read_certs(path):
    """Parse a certificate directory PER SHARD.

    The reviewer's structural complaint about the parser was that it treated
    every recognised line in a directory as one unordered bag, so a single
    clean PROV line authenticated an arbitrary collection of files and no line
    was tied to the shard it came from.  Each file is now parsed as its own
    run: its PROV/PROVCC/PROVBUILD, the k it declares, the k it actually
    carries, and its file name all have to agree.
    """
    files = ([path] if os.path.isfile(path)
             else sorted(glob.glob(os.path.join(path, "*.txt"))))
    certs, summ, results, dups, prov = {}, {}, [], [], []
    shards, raw_results = [], []
    for f in files:
        sh = {"file": os.path.basename(f), "prov": [], "cc": [], "build": [],
              "cert_ks": [], "summary_ks": [], "result_ks": []}
        shards.append(sh)
        for line in open(f):
            m = PROVCC_RE.match(line)
            if m:
                sh["cc"].append(m.group(1).strip())
                continue
            m = PROVBUILD_RE.match(line)
            if m:
                sh["build"].append(m.group(1).strip())
                continue
            m = PROV_RE.match(line)
            if m:
                rec = {"mode": m.group(1), "src_sha256": m.group(2),
                       "exe_sha256": m.group(3), "arch": m.group(4),
                       "kmin": int(m.group(5)), "kmax": int(m.group(6)),
                       "argv": m.group(7).strip(),
                       "file": os.path.basename(f)}
                prov.append(rec)
                sh["prov"].append(rec)
                continue
            m = CERT_RE.match(line)
            if m:
                k = int(m.group(1))
                rec = {"ndiv": int(m.group(2)), "sigma": int(m.group(3)),
                       "maxdiv": int(m.group(4)), "file": os.path.basename(f),
                       "nposdef": int(m.group(5)) if m.group(5) else None,
                       "nhits": int(m.group(6)) if m.group(6) else None,
                       "maxhits": int(m.group(7)) if m.group(7) else None}
                # A DUPLICATE k IS A FAILURE, NOT A LAST-WINS OVERWRITE.  The
                # first version of this parser did `certs[k] = rec`, so a file
                # carrying a corrupt CERT line followed by a correct one passed
                # silently -- tested, exit 0.  Found by attacking this verifier
                # rather than by the reviewer.
                # ANY duplicate k is a failure, identical or not.  Comparing
                # only three selected fields let overlapping shards disagree in
                # the C6-relevant ones with the first parsed record winning.
                if k in certs:
                    dups.append({"k": k, "first": certs[k], "second": rec})
                certs.setdefault(k, rec)
                sh["cert_ks"].append(k)
                continue
            m = SUMM_RE.match(line)
            if m:
                kk = int(m.group(1))
                rec = {"status": m.group(6), "overflow": int(m.group(5)),
                       "posdef_hits": int(m.group(4))}
                # ANY duplicate summary is a failure now, identical or not --
                # `summ[kk] != rec` let a byte-identical duplicate through,
                # which the second reviewer pass listed as still defective.
                if kk in summ:
                    dups.append({"k": kk, "summary_conflict": [summ[kk], rec]})
                summ.setdefault(kk, rec)
                sh["summary_ks"].append(kk)
                continue
            m = RES_RE.match(line)
            if m:
                row = (int(m.group(1)), int(m.group(2)), int(m.group(3)))
                results.append(row)
                sh["result_ks"].append(row[0])
                # Keep the RAW rows too.  `sorted(set(results))` silently
                # erased identical duplicate RESULT lines, so the verifier
                # certified a set while the summary claimed a row count.
                raw_results.append(row)
    return certs, summ, sorted(set(results)), dups, prov, shards, raw_results


# ------------------------------------------------------------------------ main

def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "cert")
    kmax = 160
    if "--kmax" in sys.argv:
        kmax = int(sys.argv[sys.argv.index("--kmax") + 1])

    certs, summ, results, dups, prov, shards, raw_results = read_certs(path)
    rep = {"source": path, "kmax": kmax, "modulus": CERT_M, "per_k": [],
           "failures": []}

    def refuse(msg, *extra):
        print("REFUSING: " + msg)
        for e in extra:
            print("  " + e)
        json.dump(rep, open(os.path.join(HERE, "certificate-check.json"), "w"),
                  indent=2)
        sys.exit(2)

    # ---- C0: refuse on a gap.  A missing certificate is a failure.
    # PROVENANCE.  Which source, and which invocation, produced this?  Without
    # `--all-n` the emitter's MINA filter drops leaves BEFORE the certificate
    # accumulators see them, so C1-C4 pass unchanged while the result list is a
    # filtered subset -- a domain-filter failure the certificate could not see.
    rep["provenance"] = prov
    src = os.path.join(HERE, "enumerate256_cert.c")
    src_sha = (hashlib.sha256(open(src, "rb").read()).hexdigest()
               if os.path.exists(src) else None)
    rep["emitter_source_sha256_here"] = src_sha
    if not prov:
        refuse("no PROV line -- the certificate does not say which source or "
               "invocation produced it")

    # ---- C0a: EVERY SHARD CARRIES ITS OWN PROVENANCE, AND IT MATCHES THE
    # SHARD.  One clean PROV line used to authenticate a whole directory, no
    # line was tied to the shard it sat in, `argv` was printed and never
    # parsed, and file names had no semantics.  All four are now checked.
    shard_rep = []
    for sh in shards:
        row = {"file": sh["file"], "n_prov": len(sh["prov"]),
               "n_cc": len(sh["cc"]), "n_build": len(sh["build"]),
               "cert_ks": sorted(sh["cert_ks"])}
        shard_rep.append(row)
        if len(sh["prov"]) != 1:
            refuse(f"{sh['file']} carries {len(sh['prov'])} PROV lines; "
                   f"exactly one is required, so that every shard names the "
                   f"run that produced it")
        if len(sh["cc"]) != 1 or len(sh["build"]) != 1:
            refuse(f"{sh['file']} carries {len(sh['cc'])} PROVCC and "
                   f"{len(sh['build'])} PROVBUILD lines; exactly one of each "
                   f"is required")
        p_ = sh["prov"][0]
        declared = list(range(p_["kmin"], p_["kmax"] + 1))
        # argv is now PARSED, not merely printed
        # EVERY payload record must belong to the shard that carries it.  Only
        # CERT keys were checked, so a summary or RESULT line could be moved to
        # the wrong shard while the global collection stayed intact and the
        # directory still passed.  (external reviewer pass 4, 2026-08-13.)
        stray_sum = sorted(set(sh["summary_ks"]) - set(declared))
        stray_res = sorted(set(sh["result_ks"]) - set(declared))
        if stray_sum or stray_res:
            refuse(f"{sh['file']} declares k={p_['kmin']}..{p_['kmax']} but "
                   f"carries summary lines for {stray_sum} and RESULT rows for "
                   f"{stray_res}",
                   "Payload records belong to the shard whose run produced "
                   "them; moving one between shards is a defect even when the "
                   "global collection is unchanged.")
        if sorted(sh["cert_ks"]) != declared:
            refuse(f"{sh['file']}: its PROV declares k={p_['kmin']}..{p_['kmax']} "
                   f"but it carries CERT lines for "
                   f"{sorted(sh['cert_ks'])[:6]}{'...' if len(sh['cert_ks']) > 6 else ''}",
                   "A shard must contain exactly the range its own run declared.")
        toks = p_["argv"].split()
        if len(toks) < 3 or toks[1] != str(p_["kmin"]) or toks[2] != str(p_["kmax"]):
            refuse(f"{sh['file']}: PROV argv {p_['argv']!r} does not agree with "
                   f"the declared range {p_['kmin']}..{p_['kmax']}")
        if "--all-n" not in toks:
            refuse(f"{sh['file']}: PROV argv does not contain --all-n")
        # file name semantics: enforced, not transport-only
        m1, m2 = FNAME_ONE_RE.match(sh["file"]), FNAME_RANGE_RE.match(sh["file"])
        if m1:
            named = (int(m1.group(1)), int(m1.group(1)))
        elif m2:
            named = (int(m2.group(1)), int(m2.group(2)))
        else:
            refuse(f"{sh['file']}: file name is not cert_k<K>.txt or "
                   f"cert_k<A>_<B>.txt.  File names carry meaning here and are "
                   f"checked against the range the shard declares.")
        if named != (p_["kmin"], p_["kmax"]):
            refuse(f"{sh['file']}: file name names k={named[0]}..{named[1]} but "
                   f"the shard declares k={p_['kmin']}..{p_['kmax']}")
    rep["shards"] = shard_rep

    # every shard must come from the SAME executable image
    exes = sorted({p_["exe_sha256"] for p_ in prov})
    rep["exe_sha256"] = exes
    # "unavailable" or any other non-digest passed the equality test when every
    # shard carried it.  (external reviewer pass 4, 2026-08-13.)
    bad_exe = [e for e in exes if not re.fullmatch(r"[0-9a-f]{64}", e)]
    if bad_exe:
        refuse(f"executable digest is not a sha256: {bad_exe}",
               "A run that could not hash its own image does not get to "
               "declare a matching one.")
    # the build metadata must also agree across shards, or the equality of the
    # executable digest is describing nothing
    for field, vals in (
            ("PROVCC", sorted({c for sh in shards for c in sh["cc"]})),
            ("PROVBUILD", sorted({b for sh in shards for b in sh["build"]})),
            ("arch", sorted({p_["arch"] for p_ in prov}))):
        if len(vals) > 1:
            refuse(f"shards disagree on {field}: {vals}",
                   "Declaring one executable digest while declaring different "
                   "build metadata describes nothing.")
    if len(exes) != 1:
        refuse(f"shards were produced by {len(exes)} different executable "
               f"images: {exes}",
               "A certificate assembled from more than one binary is not one "
               "run and is not accepted.")
    rep["compilers"] = sorted({c for sh in shards for c in sh["cc"]})
    rep["build_commands"] = sorted({b for sh in shards for b in sh["build"]})

    bad_mode = [p_ for p_ in prov if p_["mode"] != "all-n"]
    bad_sha = [p_ for p_ in prov if p_["src_sha256"] != src_sha]
    if bad_mode:
        print(f"REFUSING: {len(bad_mode)} run(s) not made with --all-n "
              f"(modes: {sorted({p_['mode'] for p_ in bad_mode})}); MINA would "
              f"have filtered leaves before the certificate saw them")
        sys.exit(2)
    if bad_sha:
        print(f"REFUSING: PROV src_sha256 does not match enumerate256_cert.c "
              f"as committed here.\n  certificate: "
              f"{sorted({p_['src_sha256'] for p_ in bad_sha})}\n  here:        {src_sha}")
        sys.exit(2)

    missing = [k for k in range(2, kmax + 1) if k not in certs]
    missing_summary = [k for k in range(2, kmax + 1) if k not in summ]
    incomplete = [k for k, v in summ.items() if v["status"] != "COMPLETE"]
    overflowed = [k for k, v in summ.items() if v["overflow"] != 0]
    rep["missing_cert_lines"] = missing
    rep["k_marked_INCOMPLETE"] = incomplete
    if missing:
        print(f"REFUSING: no CERT line for k = {missing[:12]}"
              f"{'...' if len(missing) > 12 else ''}")
        print("A missing certificate is a failure, not a skip.")
        json.dump(rep, open(os.path.join(HERE, "certificate-check.json"), "w"),
                  indent=2)
        sys.exit(2)
    if missing_summary:
        print(f"REFUSING: no per-k summary line for k = {missing_summary[:12]}")
        sys.exit(2)
    if incomplete:
        print(f"REFUSING: k marked INCOMPLETE: {incomplete}")
        sys.exit(2)
    # The overflow counter was parsed but never tested, so a summary reading
    # `overflow=5 COMPLETE` passed.  The emitter derives the word from the
    # counter, so the two agree in any honest run -- which is exactly why an
    # edited or forged summary was the one case that got through.
    # (external reviewer, 2026-08-13.)  The second reviewer pass found this test
    # duplicated verbatim, the first copy exiting before the report was
    # written -- "evidence that the refusal paths were patched without
    # cleanup".  One copy now, and it writes the report.
    rep["k_with_nonzero_overflow"] = overflowed
    if overflowed:
        print(f"REFUSING: summary reports COMPLETE with a nonzero overflow "
              f"counter at k = {overflowed}")
        print("The word and the counter disagree; trust neither.")
        json.dump(rep, open(os.path.join(HERE, "certificate-check.json"), "w"),
                  indent=2)
        sys.exit(2)
    # ---- C0b: a duplicate RESULT row is a failure, not a set-union.
    # `sorted(set(results))` silently erased identical duplicate RESULT lines,
    # so the verifier certified a SET while the certificate and the paper both
    # claim a row COUNT.  (Second reviewer pass.)
    dup_rows = sorted({r for r in raw_results if raw_results.count(r) > 1})
    rep["duplicate_result_rows"] = [[k, str(N), d] for k, N, d in dup_rows]
    if dup_rows:
        refuse(f"{len(dup_rows)} RESULT row(s) appear more than once: "
               f"{[(k, str(N), d) for k, N, d in dup_rows[:5]]}",
               "The row list is a list, not a set; duplicates are a defect.")

    # ---- C0c: the summary's own hit count must agree with the CERT line's.
    # These are two counters the emitter maintains separately, and nothing
    # compared them.  (Second reviewer pass.)
    hit_disagree = [{"k": k, "summary_posdef_hits": summ[k]["posdef_hits"],
                     "cert_nhits": certs[k].get("nhits")}
                    for k in range(2, kmax + 1)
                    if certs[k].get("nhits") is not None
                    and summ[k]["posdef_hits"] != certs[k]["nhits"]]
    rep["summary_vs_cert_hit_counts"] = hit_disagree
    if hit_disagree:
        refuse(f"summary posdef_hits disagrees with CERT nhits at "
               f"{[h['k'] for h in hit_disagree]}")

    rep["conflicting_duplicate_cert_lines"] = dups
    if dups:
        print(f"REFUSING: conflicting duplicate CERT lines for k = "
              f"{[d['k'] for d in dups]}")
        json.dump(rep, open(os.path.join(HERE, "certificate-check.json"), "w"),
                  indent=2)
        sys.exit(2)

    in_range = sum(1 for k in certs if 2 <= k <= kmax)
    extra = sorted(k for k in certs if not (2 <= k <= kmax))
    rep["cert_lines_outside_range"] = extra
    print(f"verifying {in_range} certificate lines for k = 2..{kmax} from {path}"
          + (f"  ({len(extra)} further lines outside the range are ignored)"
             if extra else "") + "\n")
    print(f"{'k':>4} {'ndiv':>16} {'C2':>4} {'C3':>4} {'C4':>4} "
          f"{'maxdiv bits':>12} {'headroom to 2^256':>18}")
    ok = True
    for k in range(2, kmax + 1):
        c = certs[k]
        tau, sig, maxD = k_invariants(k)
        c2 = c["ndiv"] == tau
        c3 = c["sigma"] == sig
        c4 = c["maxdiv"] == maxD
        # C1 bounds the LARGEST number the emitter ever builds, which is the
        # leaf addend N = a + (k - i) <= maxD + k, not maxD itself.  Testing
        # maxD < 2^256 alone is the wrong test: near the ceiling it passes
        # while the leaf add wraps.  (external reviewer, 2026-08-13.)
        c1 = maxD + k < W256
        row = {"k": k, "ndiv_emitted": c["ndiv"], "ndiv_recomputed": tau,
               "sigma_emitted": c["sigma"], "sigma_recomputed": sig,
               "maxdiv_emitted": str(c["maxdiv"]), "maxdiv_recomputed": str(maxD),
               "maxdiv_bits": maxD.bit_length(),
               "C1_no_overflow_possible": c1, "C2_branch_count": c2,
               "C3_leaf_values": c3, "C4_maxdiv": c4}
        rep["per_k"].append(row)
        if not (c1 and c2 and c3 and c4):
            ok = False
            rep["failures"].append(row)
        if k <= 4 or k % 20 == 0 or k == kmax or not (c1 and c2 and c3 and c4):
            print(f"{k:>4} {c['ndiv']:>16,} {'ok' if c2 else 'FAIL':>4} "
                  f"{'ok' if c3 else 'FAIL':>4} {'ok' if c4 else 'FAIL':>4} "
                  f"{maxD.bit_length():>12} {256 - maxD.bit_length():>18}")

    # ---- C1 as a range statement, plus the predicted/observed ceiling
    first256 = next((k for k in range(2, 400) if k_invariants(k)[2] + k >= W256), None)
    first128 = next((k for k in range(2, 400) if k_invariants(k)[2] + k >= W128), None)
    rep["C1_first_k_exceeding_2_128"] = first128
    rep["C1_first_k_exceeding_2_256"] = first256
    rep["C1_proved_safe_through_k"] = (first256 - 1) if first256 else None

    # ---- C6.  RE-DESCRIBED after the second reviewer pass, which ruled the
    # old comment here ("this checks that what is real was emitted") false.
    # The reviewer's own wording, adopted verbatim:
    #
    #   C6 checks only that the number of distinct parsed RESULT values agrees
    #   with the emitter's stored post-deduplication `nhits` and remains below
    #   the nominal buffer cap; it detects some output loss after that counter
    #   is established, but it does not independently establish semantic
    #   completeness.  Completeness is instead supported by the separate full
    #   re-enumeration.
    #
    # On the capacity test: the emitter used to cap storage BEFORE
    # de-duplicating, so a saturated array could drop distinct hits and then
    # de-duplicate back under the cap.  That is fixed in the emitter -- hits are
    # de-duplicated on insertion and the run aborts rather than truncating -- so
    # the array holds only distinct N and `nhits <= maxhits` is the correct
    # condition.  `nhits == maxhits` is a SUCCESSFUL run: the last insertion
    # occupies index maxhits-1 and no abort occurs, so rejecting it was an
    # off-by-one.  (external reviewer pass 4, 2026-08-13.)
    print("\nC6  emitted record count vs the run's own hit counter")
    c6_rows, c6_bad, c6_unavailable = [], [], []
    per_k_results = {}
    for k, N, d in results:
        per_k_results.setdefault(k, set()).add(N)
    for k in range(2, kmax + 1):
        c, sm = certs[k], summ.get(k, {})
        emitted = len(per_k_results.get(k, ()))
        claimed = c.get("nhits")
        if claimed is None:
            claimed = sm.get("posdef_hits")
        if claimed is None:
            c6_unavailable.append(k)
            continue
        head = c.get("maxhits")
        room = (head is None) or (claimed <= head)
        row = {"k": k, "emitted_RESULT_rows": emitted, "run_hit_counter": claimed,
               "buffer_cap": head, "under_cap": room}
        c6_rows.append(row)
        if emitted != claimed or not room:
            c6_bad.append(row)
    rep["C6_hit_list"] = {"rows": c6_rows, "mismatches": c6_bad,
                          "k_without_hit_counter": c6_unavailable}
    if c6_unavailable:
        print(f"    REFUSING: no hit counter for k = {c6_unavailable[:8]}"
              f"{'...' if len(c6_unavailable) > 8 else ''} -- this certificate "
              f"predates the nhits field and cannot see a dropped record")
        json.dump(rep, open(os.path.join(HERE, "certificate-check.json"), "w"),
                  indent=2)
        sys.exit(2)
    print(f"    {len(c6_rows)} values of k, {len(c6_bad)} mismatches; "
          f"max hits {max(r['run_hit_counter'] for r in c6_rows)} against a "
          f"buffer of {c6_rows[0]['buffer_cap']}")
    if c6_bad:
        ok = False

    # ---- C5: re-derive every emitted record
    print(f"\nC5  re-deriving {len(results)} emitted records from the definition")
    bad = []
    for k, N, d in results:
        ps = primes_upto(k)
        if not is_good(N, k, ps) or deficiency(N, k, ps) != d:
            bad.append([k, str(N), d])
    rep["C5_records_checked"] = len(results)
    rep["C5_records_failing"] = bad
    if bad:
        ok = False
    print(f"    {len(results)} records, {len(bad)} failing")

    print(f"\nC1  the accumulator only ever holds a divisor of D_i, so max_i D_i")
    print(f"    bounds every intermediate.  max_i D_i first reaches 2^128 at "
          f"k = {first128}")
    print(f"    (the 128-bit build's observed first overflow is k = 126) and "
          f"2^256 at k = {first256},")
    print(f"    so the 256-bit build cannot overflow for any k <= {first256 - 1}.")

    # ---- C7: the publication's headline claim, derived from certified rows
    #
    # THE TABLE 3 DOMAIN IS THE PAPER'S, NOT ONE INVENTED HERE.  This predicate
    # used to read `N > 2k`, which the external reviewer correctly called "the
    # locally invented predicate": nothing tied it to what ELS93 Table 3
    # actually tabulates, and extensional coincidence is not a derivation.
    # Settled from the authoritative AMS PDF (see els93_domain.py for the
    # retrieval and the verbatim quotations):
    #
    #   inclusion rule, section 2 -- "We ran a program (based on a more precise
    #     bound on a_i) to find binomial coefficients with positive deficiency
    #     for k <= 101 and all possible N.  Tables 2 and 3 give the results of
    #     our computer search."
    #   ambient range of N, section 1 -- "Let g(k) be the least integer
    #     N > k + 1 such that (N choose k) is good."
    #   headings -- Table 2 takes d > 1, Table 3 takes d = 1.
    #
    # So the criterion is: good, d >= 1, N > k+1.  It is NOT N >= 2k: Table 2's
    # entry (d=2, k=4, N=7) has N < 2k.  Over 102 <= k <= 160 the two agree,
    # because ELS quote Ecklund-Erdos-Selfridge for g(k) > 2k when k > 4 -- but
    # that is now a consequence, not the definition.  C8 below is the control.
    TABLE_RULE = "good, d >= 1, N > k+1 (ELS93 sections 1-2; see els93_domain.py)"
    derived = sorted((k, N, d) for k, N, d in results
                     if 102 <= k <= kmax and N > k + 1)
    # restrict the claim to the range actually being verified, so a partial
    # certificate is checked against the part of the claim it covers
    claimed = sorted((k, N, d) for k, N, d in CLAIMED_NEW if k <= kmax)
    c7 = derived == claimed
    covers_claim = kmax >= max(k for k, _, _ in CLAIMED_NEW)
    rep["C7_headline_records"] = {
        "claimed": [[k, str(N), d] for k, N, d in claimed],
        "derived_from_certified_rows": [[k, str(N), d] for k, N, d in derived],
        "match": c7,
        "covers_full_claim": covers_claim,
        "rule": f"rows with 102 <= k <= kmax and {TABLE_RULE}",
    }
    print(f"\nC7  headline records derived from the certified rows "
          f"(k <= {kmax}): {len(derived)} found, claimed {len(claimed)} -> "
          f"{'MATCH' if c7 else 'MISMATCH'}")
    if not covers_claim:
        # Below k=102 both sides are empty and the old code printed MATCH,
        # which read as verification of the headline six.  It is not.
        print(f"      (kmax={kmax} does not reach the claim's range; this says "
              f"nothing about the headline records)")
    for k, N, d in derived:
        print(f"      k={k:>4}  N={N}  d={d}")
    if not c7:
        ok = False

    # ---- C8: the same rule must reproduce the PUBLISHED table exactly
    # The reviewer's requirement: reproduce the existing Table 3 selection from
    # the published data before applying the rule to 102 <= k <= 160.  If the
    # predicate is the right one, applying it to the certified rows at
    # k <= 101 must give ELS93's Tables 2 and 3 back -- equality in both
    # directions, not containment.  This is what makes C7 a check on the
    # claim rather than on a filter of our own choosing.
    c8 = None
    try:
        from els93_domain import AMS_TABLE2, AMS_TABLE3, published_set
        pub = published_set(AMS_TABLE2, AMS_TABLE3)
        ours = {(k, N, d) for k, N, d in results if k <= min(101, kmax)
                and N > k + 1}
        pub_in_range = {(k, N, d) for k, N, d in pub if k <= min(101, kmax)}
        extra, missing = sorted(ours - pub_in_range), sorted(pub_in_range - ours)
        c8 = not extra and not missing
        rep["C8_published_table_reproduced"] = {
            "rule": TABLE_RULE, "published": len(pub_in_range),
            "derived": len(ours), "extra": [[k, str(N), d] for k, N, d in extra],
            "missing": [[k, str(N), d] for k, N, d in missing], "match": c8}
        print(f"\nC8  the same rule applied to k <= {min(101, kmax)} reproduces "
              f"ELS93 Tables 2+3: {len(ours)} derived vs {len(pub_in_range)} "
              f"published, {len(extra)} extra, {len(missing)} missing -> "
              f"{'MATCH' if c8 else 'MISMATCH'}")
        if not c8:
            ok = False
    except ImportError:
        # A CHECK DESCRIBED AS REQUIRED CANNOT BE OPTIONAL IN THE SUCCESS PATH.
        # This used to print "SKIPPED" and leave `ok` alone, so deleting one
        # file turned a required control off and still printed VERIFIED.
        # (external reviewer pass 4, 2026-08-13.)
        rep["C8_published_table_reproduced"] = {"missing": "els93_domain.py"}
        refuse("els93_domain.py is absent, so C8 cannot run.  C8 is required: "
               "without it nothing checks that C7's rule is the ELS93 Table 3 "
               "rule.")

    rep["all_passed"] = bool(ok)
    json.dump(rep, open(os.path.join(HERE, "certificate-check.json"), "w"),
              indent=2)
    print("\nCERTIFICATE:", "VERIFIED" if ok else "FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
