/* brute.c -- fire control for indep.c.
 *
 * Walks every N from k upward to a stated ceiling and decides goodness by the
 * DEFINITION: form the exact binomial coefficient C(N,k) and test
 * gcd(C(N,k), k!) == 1.  No Lucas, no Lemma 2, no divisor enumeration.
 * Deficiency by trial division.  Emits the same RESULT lines as indep.c.
 *
 * usage: brute klo khi factor
 *   ceiling for each k is factor * (max_i i*C(k,i) + k), so factor > 1 also
 *   probes the region *beyond* the window the Lemma-2 reduction can reach.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <gmp.h>

int main(int argc, char **argv){
    if (argc < 4){ fprintf(stderr, "usage: %s klo khi factor\n", argv[0]); return 2; }
    int klo = atoi(argv[1]), khi = atoi(argv[2]);
    double factor = atof(argv[3]);

    mpz_t C, kf, g, M, bin;
    mpz_inits(C, kf, g, M, bin, NULL);

    for (int k = klo; k <= khi; k++){
        int primes[64], np = 0;
        for (int p = 2; p <= k; p++){
            int isp = 1;
            for (int q = 2; q*q <= p; q++) if (p % q == 0){ isp = 0; break; }
            if (isp) primes[np++] = p;
        }
        mpz_fac_ui(kf, (unsigned long)k);

        /* window = max_i i*C(k,i) + k */
        double maxd = 0;
        for (int i = 1; i <= k; i++){
            mpz_bin_uiui(bin, (unsigned long)k, (unsigned long)i);
            mpz_mul_ui(M, bin, (unsigned long)i);
            double v = mpz_get_d(M);
            if (v > maxd) maxd = v;
        }
        unsigned long long window = (unsigned long long)(maxd) + (unsigned long long)k;
        unsigned long long ceiling = (unsigned long long)(factor * (double)window);

        unsigned long long nhit = 0, maxhit = 0;
        printf("BRUTE k=%d window=%llu ceiling=%llu\n", k, window, ceiling);
        for (unsigned long long N = (unsigned long long)k; N <= ceiling; N++){
            mpz_bin_uiui(C, (unsigned long)N, (unsigned long)k);
            mpz_gcd(g, C, kf);
            if (mpz_cmp_ui(g, 1) != 0) continue;            /* not good */
            int d = 0;
            for (int j = 1; j <= k; j++){
                unsigned long long m = N - (unsigned long long)k + (unsigned long long)j;
                for (int t = 0; t < np && m > 1; t++)
                    while (m % (unsigned long long)primes[t] == 0) m /= (unsigned long long)primes[t];
                if (m == 1) d++;
            }
            if (d > 0){
                printf("RESULT k=%d N=%llu d=%d\n", k, N, d);
                nhit++; maxhit = N;
            }
        }
        printf("BRUTEEND k=%d hits=%llu maxhit=%llu beyond_window=%s\n",
               k, nhit, maxhit, (maxhit > window ? "YES" : "no"));
        fflush(stdout);
    }
    mpz_clears(C, kf, g, M, bin, NULL);
    return 0;
}
