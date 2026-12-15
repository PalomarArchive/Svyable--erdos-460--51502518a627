/* Joint lower+deep-rough adversary scan (Erdos 460).
 *
 * For each n in [X, X+W): D = floor(sqrt(n-1)), A = isqrt(D)+1
 * (so A^2 > D, A ~ n^(1/4)), F = floor(log n).
 *   low  = sum of 1/a over greedy-selected offsets 2 <= a < A
 *          (initial offset 0; a selected iff gcd(a,n)=1 and no
 *          earlier selected mark shares a prime factor with n-a;
 *          only prime factors < A can block offsets < A)
 *   deep = sum of 1/a over A <= a <= D with P^-(n-a) > F*a
 *          (segmented kill: prime p <= F*D kills a >= max(A,ceil(p/F))
 *          with a = n (mod p))
 *   J = low + deep, all on the SAME n.
 * Prints the joint minimizer, the second-best distinct n (gap
 * enclosure for the float scan), and the separate low/deep minima
 * with the other component's value at those n (tradeoff witnesses).
 * Float sums have error << 1e-12 here; exact Fraction values at the
 * reported n are verified by check_joint_adversary.py.
 *
 * Build: gcc -O2 -o joint_scan joint_scan.c -lm
 * Usage: ./joint_scan X W
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

static int primes[2000000], np;

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: joint_scan X W\n"); return 2; }
  long long X = atoll(argv[1]), W = atoll(argv[2]);
  int N = 20000000;
  char *s = malloc(N + 1);
  memset(s, 1, N + 1);
  s[0] = s[1] = 0;
  for (int i = 2; (long long)i * i <= N; i++)
    if (s[i]) for (int j = i * i; j <= N; j += i) s[j] = 0;
  for (int i = 2; i <= N; i++) if (s[i]) primes[np++] = i;
  free(s);

  double best = 1e100, second = 1e100, bl = 0, bd = 0;
  long long bn = 0, sn = 0;
  double bestlow = 1e100, lld = 0; long long bln = 0;
  double bestdeep = 1e100, dll = 0; long long bdn = 0;

  for (long long n = X; n < X + W; n++) {
    long long D = sqrt((double)(n - 1));
    while ((D + 1) * (D + 1) <= n - 1) D++;
    while (D * D > n - 1) D--;
    long long A = sqrt((double)D) + 1;
    while (A * A <= D) A++;
    long long F = (long long)log((double)n);
    if (F < 1) F = 1;
    static unsigned char blocked[600000], killed[600000];
    if (D >= 600000) { fprintf(stderr, "D too large\n"); return 2; }
    memset(blocked, 0, A + 1);
    memset(killed, 0, D + 1);
    double low = 0;
    for (long long a = 1; a < A; a++) {
      if (blocked[a]) continue;
      long long x = a, y = n;
      while (y) { long long t = x % y; x = y; y = t; }
      if (x > 1) continue;
      if (a >= 2) low += 1.0 / a;
      long long m = n - a;
      for (int i = 0; i < np && primes[i] < A; i++) {
        int p = primes[i];
        if (m % p == 0)
          for (long long b = a + p; b < A; b += p) blocked[b] = 1;
      }
    }
    for (int i = 0; i < np && primes[i] <= F * D; i++) {
      long long p = primes[i];
      long long start = A > (p + F - 1) / F ? A : (p + F - 1) / F;
      long long r = n % p;
      long long a = start + ((r - start) % p + p) % p;
      for (long long b = a; b <= D; b += p) killed[b] = 1;
    }
    double deep = 0;
    for (long long a = A; a <= D; a++)
      if (!killed[a]) deep += 1.0 / a;
    double J = low + deep;
    if (J < best) {
      second = best; sn = bn;
      best = J; bn = n; bl = low; bd = deep;
    } else if (J < second) {
      second = J; sn = n;
    }
    if (low < bestlow) { bestlow = low; bln = n; lld = deep; }
    if (deep < bestdeep) { bestdeep = deep; bdn = n; dll = low; }
  }
  printf("X=%lld W=%lld minJ=%.6f n=%lld low=%.6f deep=%.6f "
         "secondJ=%.6f n2=%lld gap=%.6f | minLow=%.6f n=%lld deep=%.6f "
         "J=%.6f | minDeep=%.6f n=%lld low=%.6f J=%.6f\n",
         X, W, best, bn, bl, bd, second, sn, second - best,
         bestlow, bln, lld, bestlow + lld,
         bestdeep, bdn, dll, dll + bestdeep);
  return 0;
}
