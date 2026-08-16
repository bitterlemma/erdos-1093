/*
 * Complete enumeration of all good binomial coefficients C(N,k) with positive
 * deficiency, for a given k, over ALL N -- relative to an explicitly derived
 * finite bound.
 *
 * PROVENANCE OF THE BOUND (this is the whole point; nothing here is heuristic):
 *
 *   Erdos-Lacampagne-Selfridge, "Estimates of the least prime factor of a
 *   binomial coefficient", Math. Comp. 61 (1993) 215-224.
 *
 *   Conventions: for 1 <= i <= k write N-k+i = a_i b_i with p|a_i => p <= k and
 *   p|b_i => p > k.  C(N,k) is "good" iff its least prime factor exceeds k, iff
 *   prod a_i = k!.  The deficiency d(N,k) = #{ i : b_i = 1 }.
 *
 *   ELS Lemma 1 (Kummer/Lucas): p does not divide C(N,k) iff every base-p digit
 *   of N is >= the corresponding base-p digit of k.
 *
 *   ELS Lemma 2: if C(N,k) is good then a_i | i*C(k,i).
 *
 *   CAP (derived here from Lemma 1, and verified empirically in
 *   lemma2_check.py): if p^v | a_i then p^v <= k.  Proof: p^v | a_i means
 *   N == (k-i) mod p^v, hence the low v base-p digits of N are those of
 *   j := k-i.  Lemma 1 forces digit_t(j) >= digit_t(k) for all t < v.  If
 *   p^v > k then k < p^v so all of k's nonzero digits sit below position v,
 *   whence j dominates k digitwise and so j >= k -- contradicting j = k-i < k
 *   for i >= 1.
 *
 * THE ENUMERATION.  If d(N,k) >= 1 then b_i = 1 for some i, i.e.
 *   N - k + i = a_i,  with  a_i | D_i := gcd( i*C(k,i), prod_p p^floor(log_p k) ).
 * So every such N has the form  N = a + k - i  with 1 <= i <= k and a | D_i.
 * We enumerate every divisor of every D_i, test goodness by Lemma 1, and report
 * the survivors with their deficiency.  The enumeration is COMPLETE relative to
 * Lemma 2 + CAP, and those are theorems, not assumptions.
 *
 * Prime exponents of D_i are obtained by Legendre's formula, so the big
 * number i*C(k,i) is never formed.  Arithmetic is unsigned __int128, which
 * bounds usable k at 125 (max a_i ~ 0.4 * 2^k * sqrt(k), ELS Theorem 3).
 *
 * Build:  cc -O3 -march=native -o enumerate enumerate.c
 * Usage:  ./enumerate <kmin> <kmax> [--min-n-2k|--all-n]
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef unsigned __int128 u128;

#define MAXK 200
#define MAXP 64

static int primes[MAXP], nprimes;
static int cap[MAXP];        /* floor(log_p k) */
static int expo[MAXP];       /* v_p(D_i) for the current i */
static u128 ppow[MAXP][64];  /* ppow[pi][e] = p^e */

static int K;
static u128 MINA;            /* smallest admissible a (enforces N >= 2k) */
static long long n_candidates, n_good, n_posdef;
static long long n_overflow;  /* divisors skipped because they exceed 2^128 */

/* ---- output collection ---------------------------------------------- */
#define MAXHITS 100000
static u128 hitN[MAXHITS];
static int hitD[MAXHITS];
static int nhits;

static void print_u128(char *buf, u128 v) {
    char tmp[64];
    int p = 0;
    if (v == 0) { strcpy(buf, "0"); return; }
    while (v) { tmp[p++] = '0' + (int)(v % 10); v /= 10; }
    for (int i = 0; i < p; i++) buf[i] = tmp[p - 1 - i];
    buf[p] = 0;
}

static void sieve(int n) {
    nprimes = 0;
    for (int i = 2; i <= n; i++) {
        int isp = 1;
        for (int j = 2; (long long)j * j <= i; j++) if (i % j == 0) { isp = 0; break; }
        if (isp) primes[nprimes++] = i;
    }
}

/* ELS Lemma 1: p does not divide C(N,k) iff every base-p digit of N is >= that of k. */
static inline int good_p(u128 N, int k, int p) {
    if (p == 2) {
        /* digits are bits: k's bits must be a subset of N's bits */
        return ((N & (u128)k) == (u128)k);
    }
    u128 n_ = N;
    int k_ = k;
    while (k_) {
        if ((int)(n_ % (u128)p) < k_ % p) return 0;
        n_ /= (u128)p;
        k_ /= p;
    }
    return 1;
}

static inline int is_good(u128 N, int k) {
    for (int t = 0; t < nprimes; t++)
        if (!good_p(N, k, primes[t])) return 0;
    return 1;
}

/* deficiency: number of i in [1,k] with N-k+i entirely composed of primes <= k */
static int deficiency(u128 N, int k) {
    int d = 0;
    for (int i = 1; i <= k; i++) {
        u128 m = N - (u128)k + (u128)i;
        for (int t = 0; t < nprimes; t++) {
            int p = primes[t];
            while (m % (u128)p == 0) m /= (u128)p;
            if (m == 1) break;
        }
        if (m == 1) d++;
    }
    return d;
}

/* Legendre: v_p(m!) */
static int vp_fact(int m, int p) {
    int v = 0;
    long long q = p;
    while (q <= m) { v += m / q; if (q > m / p) break; q *= p; }
    return v;
}

static void recurse(int idx, u128 a, int shift) {
    if (idx == nprimes) {
        if (a < MINA) return;
        n_candidates++;
        u128 N = a + (u128)shift;
        if (!is_good(N, K)) return;
        n_good++;
        int d = deficiency(N, K);
        if (d >= 1) {
            n_posdef++;
            if (nhits < MAXHITS) { hitN[nhits] = N; hitD[nhits] = d; nhits++; }
        }
        return;
    }
    u128 v = a;
    for (int e = 0; e <= expo[idx]; e++) {
        recurse(idx + 1, v, shift);
        if (e < expo[idx]) {
            /* Overflow of the 128-bit accumulator would SILENTLY TRUNCATE the
             * enumeration and void the completeness claim, so it is counted and
             * reported rather than swallowed.  For k <= 125 it cannot fire:
             * every divisor is at most max_i i*C(k,i) < 0.4*2^k*sqrt(k) (ELS
             * Theorem 3), which stays under 2^128.  main() refuses to certify
             * any k where the counter is nonzero. */
            u128 nv = v * (u128)primes[idx];
            if (nv / (u128)primes[idx] != v) { n_overflow++; return; }
            v = nv;
        }
    }
}

int main(int argc, char **argv) {
    int kmin = argc > 1 ? atoi(argv[1]) : 2;
    int kmax = argc > 2 ? atoi(argv[2]) : 40;
    int require_2k = 1;
    for (int i = 3; i < argc; i++) if (!strcmp(argv[i], "--all-n")) require_2k = 0;

    for (int k = kmin; k <= kmax; k++) {
        K = k;
        sieve(k);
        for (int t = 0; t < nprimes; t++) {
            int p = primes[t], v = 0;
            long long q = p;
            while (q <= k) { v++; if (q > k / p) break; q *= p; }
            cap[t] = v;
            ppow[t][0] = 1;
            for (int e = 1; e < 60; e++) ppow[t][e] = ppow[t][e - 1] * (u128)p;
        }
        n_candidates = n_good = n_posdef = n_overflow = 0;
        nhits = 0;

        for (int i = 1; i <= k; i++) {
            /* v_p(i*C(k,i)) = v_p(i) + v_p(k!) - v_p(i!) - v_p((k-i)!), capped */
            for (int t = 0; t < nprimes; t++) {
                int p = primes[t];
                int vi = 0, ii = i;
                while (ii % p == 0) { ii /= p; vi++; }
                int v = vi + vp_fact(k, p) - vp_fact(i, p) - vp_fact(k - i, p);
                expo[t] = v < cap[t] ? v : cap[t];
            }
            /* N = a + (k-i) and N >= 2k  =>  a >= k+i */
            MINA = require_2k ? (u128)(k + i) : (u128)1;
            recurse(0, (u128)1, k - i);
        }

        /* de-duplicate hits (the same N can be reached from several i) */
        for (int x = 0; x < nhits; x++)
            for (int y = x + 1; y < nhits; y++)
                if (hitN[y] == hitN[x]) { hitN[y] = hitN[--nhits]; hitD[y] = hitD[nhits]; y--; }
        /* sort by N */
        for (int x = 1; x < nhits; x++) {
            u128 kn = hitN[x]; int kd = hitD[x]; int y = x - 1;
            while (y >= 0 && hitN[y] > kn) { hitN[y + 1] = hitN[y]; hitD[y + 1] = hitD[y]; y--; }
            hitN[y + 1] = kn; hitD[y + 1] = kd;
        }

        char buf[64];
        printf("k=%d candidates=%lld good=%lld posdef_hits=%d overflow=%lld %s\n",
               k, n_candidates, n_good, nhits, n_overflow,
               n_overflow ? "INCOMPLETE" : "COMPLETE");
        if (n_overflow)
            fprintf(stderr, "k=%d: %lld divisors exceeded 2^128 -- enumeration "
                    "at this k is INCOMPLETE, do not report it\n", k, n_overflow);
        for (int x = 0; x < nhits; x++) {
            print_u128(buf, hitN[x]);
            printf("  RESULT k=%d N=%s d=%d\n", k, buf, hitD[x]);
        }
        fflush(stdout);
    }
    return 0;
}
