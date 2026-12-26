#include <float.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#if FLT_RADIX != 2 || LDBL_MANT_DIG != 64 || LDBL_MAX_EXP != 16384
#error This verifier requires 80-bit extended precision.
#endif

#define REQUIRE(condition)                                                      \
    do {                                                                        \
        if (!(condition)) {                                                     \
            fprintf(stderr, "line %d: %s\n", __LINE__, #condition);             \
            exit(EXIT_FAILURE);                                                 \
        }                                                                       \
    } while (0)

typedef struct { long double lo, hi; } Interval;
typedef struct { int p, q; } Ratio;

static Interval point(long double x)
{
    return (Interval){x, x};
}

static Interval outward(long double lo, long double hi)
{
    return (Interval){nextafterl(lo, -INFINITY), nextafterl(hi, INFINITY)};
}

static Interval add(Interval a, Interval b)
{
    return outward(a.lo + b.lo, a.hi + b.hi);
}

static Interval subtract(Interval a, Interval b)
{
    return outward(a.lo - b.hi, a.hi - b.lo);
}

static Interval scale(Interval a, long double factor)
{
    return factor == 0 ? point(0) : outward(a.lo * factor, a.hi * factor);
}

/* Products and quotients here have nonnegative operands. */
static Interval multiply(Interval a, Interval b)
{
    return outward(a.lo * b.lo, a.hi * b.hi);
}

static Interval divide(Interval a, Interval b)
{
    return outward(a.lo / b.hi, a.hi / b.lo);
}

static Interval fraction(long double numerator, long double denominator)
{
    return divide(point(numerator), point(denominator));
}

static Interval log_significand(long double x)
{
    if (x == 1) {
        return point(0);
    }
    const Interval t = divide(subtract(point(x), point(1)), add(point(x), point(1)));
    const Interval t_squared = multiply(t, t);
    Interval power = t;
    Interval sum = t;
    for (int degree = 3; degree <= 47; degree += 2) {
        power = multiply(power, t_squared);
        sum = add(sum, divide(power, point(degree)));
    }
    /* For 1 <= x <= 2, t <= 1/3 and the tail is at most
       2/(49 * 3^49 * (1 - 1/9)), which is below 2^-80. */
    sum = scale(sum, 2);
    sum.hi = nextafterl(sum.hi + 0x1p-80L, INFINITY);
    return sum;
}

static Interval log_endpoint(long double x, Interval ln_two)
{
    int exponent;
    const long double significand = 2 * frexpl(x, &exponent);
    const Interval log_mantissa = log_significand(significand);
    return exponent == 1 ? log_mantissa : add(log_mantissa, scale(ln_two, exponent - 1));
}

static Interval entropy(const int counts[], const Interval weights[], int levels,
                        Interval total, Interval ln_two)
{
    int support = 0;
    Interval result = point(0);
    for (int i = 0; i < levels; ++i) {
        if (counts[i] == 0 || weights[i].hi == 0) {
            continue;
        }
        support += counts[i];
        const Interval argument = divide(total, weights[i]);
        const Interval information = {log_endpoint(fmaxl(1, argument.lo), ln_two).lo,
                                      log_endpoint(argument.hi, ln_two).hi};
        const Interval mass = divide(scale(weights[i], counts[i]), total);
        result = add(result, multiply(mass, information));
    }
    return support <= 1 ? point(0) : result;
}

static Interval total_weight(const int counts[], const Interval weights[], int levels)
{
    Interval total = point(0);
    for (int i = 0; i < levels; ++i) {
        total = add(total, scale(weights[i], counts[i]));
    }
    return total;
}

static Interval pure_entropy(int k, Interval r, Interval ln_two, bool require_first)
{
    const Interval weights[] = {r, point(1)};
    const int first_counts[] = {1, k - 1};
    const Interval first = entropy(first_counts, weights, 2,
                                   total_weight(first_counts, weights, 2), ln_two);
    Interval minimum = first;
    for (int m = 2; m < k; ++m) {
        const int counts[] = {m, k - m};
        const Interval h = entropy(counts, weights, 2, total_weight(counts, weights, 2), ln_two);
        REQUIRE(!require_first || h.lo > first.hi);
        minimum.lo = fminl(minimum.lo, h.lo);
        minimum.hi = fminl(minimum.hi, h.hi);
    }
    return minimum;
}

static bool connected(const int levels[], int k, int start, int support)
{
    int queue[5] = {start};
    bool seen[5] = {false};
    int end = 1;
    seen[start] = true;
    for (int head = 0; head < end; ++head) {
        for (int j = 0; j < k; ++j) {
            if (!seen[j] && levels[j] >= 0 && abs(levels[j] - levels[queue[head]]) == 1) {
                seen[j] = true;
                queue[end++] = j;
            }
        }
    }
    return end == support;
}

static void check_rays(int rays[4], int pure[4])
{
    const int64_t expected_fubini[] = {1, 1, 3, 13, 75, 541};
    const int expected_rays[] = {4, 21, 138, 1055};
    const int expected_pure[] = {2, 6, 14, 30};
    int64_t fubini[6] = {1};
    for (int k = 1; k <= 5; ++k) {
        int64_t choose = 1;
        for (int j = 1; j <= k; ++j) {
            choose = choose * (k - j + 1) / j;
            fubini[k] += choose * fubini[k - j];
        }
        REQUIRE(fubini[k] == expected_fubini[k]);
    }
    for (int k = 2; k <= 5; ++k) {
        int assignments = 1;
        for (int i = 0; i < k; ++i) {
            assignments *= k + 1;
        }
        for (int code = 0; code < assignments; ++code) {
            int levels[5];
            int remaining = code;
            int start = -1;
            int support = 0;
            int lowest = k;
            int highest = -1;
            for (int i = 0; i < k; ++i) {
                const int level = remaining % (k + 1) - 1;
                remaining /= k + 1;
                levels[i] = level;
                if (level >= 0) {
                    start = i;
                    ++support;
                    lowest = level < lowest ? level : lowest;
                    highest = level > highest ? level : highest;
                }
            }
            if (support > 0 && connected(levels, k, start, support) && lowest == 0) {
                ++rays[k - 2];
                pure[k - 2] += support == k && highest == 1;
            }
        }
        REQUIRE(rays[k - 2] == 2 * fubini[k] - (1 << k) + k);
        REQUIRE(rays[k - 2] == expected_rays[k - 2]);
        REQUIRE(pure[k - 2] == (1 << k) - 2 && pure[k - 2] == expected_pure[k - 2]);
    }
}

enum { MAP_K = 8, PRIOR_COUNT = 500, COLUMN_TRIALS = 50 };

static uint64_t random_word(uint64_t *state)
{
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    return *state;
}

static int64_t prior_weights(int sample, int k, int64_t weights[MAP_K], uint64_t *state)
{
    const int kind = sample % 5;
    const int64_t base = 2 + (int64_t)(random_word(state) % 2);
    const int nonzero = 1 + (int)(random_word(state) % (unsigned)(k - 1));
    int64_t geometric = 1;
    int64_t total = 0;
    for (int i = k - 1; i >= 0; --i) {
        switch (kind) {
        case 0: weights[i] = 1; break;
        case 1: weights[i] = geometric; geometric *= base; break;
        case 2: weights[i] = i == 0 ? 100 + (int64_t)(random_word(state) % 1901)
                                   : 1 + (int64_t)(random_word(state) % 25); break;
        case 3: weights[i] = i < 2 ? 2000 : 1 + (int64_t)(random_word(state) % 1000); break;
        case 4: weights[i] = i < nonzero ? 1 + (int64_t)(random_word(state) % 1000) : 0; break;
        }
        total += weights[i];
    }
    for (int i = 1; i < k; ++i) {
        const int64_t weight = weights[i];
        int j = i;
        for (; j > 0 && weights[j - 1] < weight; --j) {
            weights[j] = weights[j - 1];
        }
        weights[j] = weight;
    }
    return total;
}

static void check_map_dual(int k, Ratio r, int m, const int64_t weights[], int64_t total,
                           int64_t vnum, int64_t vden, uint64_t *state)
{
    int64_t lambda[MAP_K] = {0};
    int64_t mu[MAP_K][MAP_K] = {{0}};
    int64_t denominator = total;
    if (r.p == r.q) {
        lambda[0] = weights[0];
        for (int i = 1; i < k; ++i) {
            mu[i][0] = weights[i];
        }
    } else {
        /* On the selected prefix, lambda_i = (R*pi_i - V0)/(R - 1).
           Scale its denominator by vnum to represent both forms of mu exactly. */
        int64_t unscaled[MAP_K] = {0};
        denominator = vden * (r.p - r.q) * vnum;
        const int64_t d = vden / total;
        for (int i = 0; i < m; ++i) {
            unscaled[i] = r.p * weights[i] * d - r.q * vnum;
            lambda[i] = unscaled[i] * vnum;
        }
        for (int i = 0; i < k; ++i) {
            const int64_t factor = i < m ? r.q * (vnum / r.p) : weights[i] * d;
            for (int j = 0; j < k; ++j) {
                if (i != j) {
                    mu[i][j] = factor * unscaled[j];
                }
            }
        }
    }
    REQUIRE(denominator % total == 0 && denominator % vden == 0);
    int64_t lambda_sum = 0;
    for (int i = 0; i < k; ++i) {
        REQUIRE(lambda[i] >= 0);
        lambda_sum += lambda[i];
        int64_t row = lambda[i];
        for (int j = 0; j < k; ++j) {
            REQUIRE(mu[i][j] >= 0);
            REQUIRE(r.p * mu[i][j] <= r.q * lambda[j]);
            row += mu[i][j];
        }
        REQUIRE(row == weights[i] * (denominator / total));
    }
    REQUIRE(lambda_sum == vnum * (denominator / vden));
    for (int trial = 0; trial < COLUMN_TRIALS; ++trial) {
        int64_t column[MAP_K];
        int64_t linear = 0;
        for (int i = 0; i < k; ++i) {
            column[i] = (int64_t)(random_word(state) % 64);
            linear += lambda[i] * column[i];
        }
        for (int i = 0; i < k; ++i) {
            int64_t rhs = r.q * linear;
            for (int j = 0; j < k; ++j) {
                const int64_t excess = r.q * column[i] - r.p * column[j];
                if (excess > 0) {
                    rhs += mu[i][j] * excess;
                }
            }
            REQUIRE(rhs >= r.q * weights[i] * (denominator / total) * column[i]);
        }
    }
}

static long double check_map_channel(int k, Ratio r, int m, const int64_t weights[],
                                     int64_t total, int64_t vnum, int64_t d, int delta)
{
    int64_t channel[MAP_K][2 * MAP_K] = {{0}};
    const int64_t denominator = 100 * m * d;
    for (int i = 0; i < k; ++i) {
        int64_t row_sum = 0;
        for (int y = 0; y < m; ++y) {
            /* Inactive rows distribute their pure-channel mass uniformly. */
            const int64_t rr = i < m ? m * (i == y ? r.p : r.q) : d;
            channel[i][y] = (100 - delta) * rr;
            row_sum += channel[i][y];
        }
        channel[i][m + i] = delta * m * d;
        REQUIRE(row_sum + channel[i][m + i] == denominator);
    }
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) {
            if (i != j) {
                int64_t defect = 0;
                for (int y = 0; y < m + k; ++y) {
                    const int64_t excess = r.q * channel[i][y] - r.p * channel[j][y];
                    defect += excess > 0 ? excess : 0;
                }
                REQUIRE(defect == r.q * delta * m * d);
            }
        }
    }
    int64_t map = 0;
    for (int y = 0; y < m + k; ++y) {
        int64_t best = 0;
        for (int i = 0; i < k; ++i) {
            REQUIRE(channel[i][y] >= 0);
            const int64_t joint = weights[i] * channel[i][y];
            best = joint > best ? joint : best;
        }
        map += best;
    }
    REQUIRE(map == m * ((100 - delta) * vnum + delta * d * total));
    const long double actual = (long double)map / (denominator * total);
    const long double expected = (delta + (100 - delta) * (long double)vnum / (d * total)) / 100;
    const long double err = fabsl(actual - expected);
    REQUIRE(err < 1e-13L);
    return err;
}

static long double check_map(int *channels, int *trial_columns)
{
    const Ratio ratios[] = {{1, 1}, {3, 2}, {3, 1}, {10, 1}, {50, 1}};
    const int deltas[] = {0, 10, 35, 90};
    uint64_t state = UINT64_C(0xe83acbe501912abf);
    long double max_err = 0;
    for (int sample = 0; sample < PRIOR_COUNT; ++sample) {
        const int k = 2 + sample % 7;
        int64_t weights[MAP_K];
        const int64_t total = prior_weights(sample, k, weights, &state);
        for (size_t ri = 0; ri < sizeof ratios / sizeof ratios[0]; ++ri) {
            const Ratio r = ratios[ri];
            int m = 1;
            int64_t vnum = r.p * weights[0];
            int64_t d = r.p;
            int64_t prefix = weights[0];
            for (int size = 2; size <= k; ++size) {
                prefix += weights[size - 1];
                const int64_t candidate_d = r.p + r.q * (size - 1);
                const int64_t candidate_num = r.p * prefix;
                if (candidate_num * d > vnum * candidate_d) {
                    m = size;
                    vnum = candidate_num;
                    d = candidate_d;
                }
            }
            check_map_dual(k, r, m, weights, total, vnum, d * total, &state);
            *trial_columns += COLUMN_TRIALS;
            for (size_t di = 0; di < sizeof deltas / sizeof deltas[0]; ++di) {
                max_err = fmaxl(max_err, check_map_channel(k, r, m, weights, total, vnum, d,
                                                          deltas[di]));
                ++*channels;
            }
        }
    }
    REQUIRE(*channels == 10000 && *trial_columns == 125000);
    return max_err;
}

static long double check_two_tier(Interval ln_two, int *cases)
{
    const Ratio ratios[] = {{101, 100}, {6, 5}, {3, 2}, {2, 1}, {3, 1}, {5, 1},
                            {8, 1}, {10, 1}, {14, 1}, {20, 1}, {33, 1}, {50, 1},
                            {100, 1}, {500, 1}, {2000, 1}};
    const long double tolerance = fraction(1, 10000000000000.0L).lo;
    long double min_slack = INFINITY;
    for (int k = 2; k <= 20; ++k) {
        for (size_t ri = 0; ri < sizeof ratios / sizeof ratios[0]; ++ri) {
            const Interval r = fraction(ratios[ri].p, ratios[ri].q);
            const Interval pure = pure_entropy(k, r, ln_two, false);
            const Interval weights[] = {r, point(1)};
            for (int a = 1; a <= k; ++a) {
                for (int b = 0; b <= k - a; ++b) {
                    const int z = k - a - b;
                    const int counts[] = {a, b};
                    const Interval h = entropy(counts, weights, 2,
                                               total_weight(counts, weights, 2), ln_two);
                    const Interval kept = z == k - 1 ? point(0) : fraction(k - 1 - z, k - 1);
                    const Interval gap = subtract(h, multiply(kept, pure));
                    REQUIRE(gap.lo >= -tolerance);
                    min_slack = fminl(min_slack, gap.lo);
                    ++*cases;
                }
            }
        }
    }
    REQUIRE(*cases == 23085);
    return min_slack;
}

static Interval staircase_gain(int k, int ratio, Interval ln_two)
{
    const Interval r = point(ratio);
    const Interval pure = pure_entropy(k, r, ln_two, true);
    const int counts[] = {1, k - 2, 1};
    const Interval weights[] = {point(1), r, point((int64_t)ratio * ratio)};
    const Interval total = total_weight(counts, weights, 3);
    const Interval h = entropy(counts, weights, 3, total, ln_two);
    const Interval delta = divide(point((int64_t)ratio * (ratio - 1)), scale(total, k - 1));
    REQUIRE(delta.lo > 0 && delta.hi < 1);
    return subtract(multiply(subtract(point(1), delta), pure), h);
}

static void check_nine_patterns(Interval ln_two, int *patterns, int *interior,
                                long double *max_viol, long double *max_interior)
{
    enum { K = 9 };
    const int ratios[] = {2, 5, 10, 12, 14, 16, 20, 50, 500};
    const long double tolerance = fraction(1, 100000000000000.0L).lo;
    const Interval endpoint = fraction(1, 1000000000000.0L);
    const long double upper_interior = subtract(point(1), endpoint).lo;
    for (size_t ri = 0; ri < sizeof ratios / sizeof ratios[0]; ++ri) {
        const int r = ratios[ri];
        const Interval pure = pure_entropy(K, point(r), ln_two, false);
        Interval weights[K] = {point(1)};
        for (int i = 1; i < K; ++i) {
            weights[i] = scale(weights[i - 1], r);
        }
        int tested = 0;
        int strictly_interior = 0;
        for (int support = 2; support <= K; ++support) {
            const int zeros = K - support;
            for (unsigned cuts = 1; cuts < (1U << (support - 1)); ++cuts) {
                int counts[K] = {1};
                int levels = 1;
                for (int i = 0; i < support - 1; ++i) {
                    if (cuts & (1U << i)) {
                        counts[levels++] = 1;
                    } else {
                        ++counts[levels - 1];
                    }
                }
                const Interval total = total_weight(counts, weights, levels);
                const Interval h = entropy(counts, weights, levels, total, ln_two);
                /* Ordered pairs into zero coordinates contribute zeros * total.
                   Among positive coordinates only level gaps of at least two contribute. */
                Interval defect = scale(total, zeros);
                for (int high = 2; high < levels; ++high) {
                    for (int low = 0; low < high - 1; ++low) {
                        const Interval excess = subtract(weights[high], weights[low + 1]);
                        defect = add(defect, scale(excess, counts[high] * counts[low]));
                    }
                }
                const bool pure_pattern = zeros == 0 && levels == 2;
                const Interval delta = pure_pattern ? point(0) : divide(defect, scale(total, K - 1));
                const Interval viol = subtract(multiply(subtract(point(1), delta), pure), h);
                REQUIRE(viol.hi <= tolerance);
                *max_viol = fmaxl(*max_viol, viol.hi);
                if (!pure_pattern) {
                    REQUIRE(delta.lo > endpoint.hi && delta.hi < upper_interior);
                    REQUIRE(viol.hi < 0);
                    *max_interior = fmaxl(*max_interior, viol.hi);
                    ++strictly_interior;
                }
                ++tested;
            }
        }
        REQUIRE(tested == 502 && strictly_interior == 494);
        *patterns += tested;
        *interior += strictly_interior;
    }
}

static Interval ternary_column_entropy(const int64_t mass[3], int64_t denominator,
                                       Interval ln_two)
{
    const int counts[] = {1, 1, 1};
    const Interval weights[] = {point(mass[0]), point(mass[1]), point(mass[2])};
    const int64_t total = mass[0] + mass[1] + mass[2];
    const Interval h = entropy(counts, weights, 3, point(total), ln_two);
    return multiply(fraction(total, denominator), h);
}

static long double check_ternary(Interval ln_two, long double *min_slack)
{
    const int64_t prior[] = {1, 8, 16};
    const int64_t matrix[3][7] = {{1130, 135, 135, 200, 200, 0, 0},
                                  {113, 1350, 135, 2, 20, 180, 0},
                                  {113, 135, 1350, 20, 2, 0, 180}};
    const int64_t denominator = 1800;
    const int64_t dual_abs[] = {113886, 171441, 124624};
    const int64_t dual_total = dual_abs[0] + dual_abs[1] + dual_abs[2];
    REQUIRE(dual_total == 409951);
    for (int i = 0; i < 3; ++i) {
        int64_t row_sum = 0;
        for (int y = 0; y < 7; ++y) {
            REQUIRE(matrix[i][y] >= 0);
            row_sum += matrix[i][y];
        }
        REQUIRE(row_sum == denominator);
        for (int j = 0; j < 3; ++j) {
            if (i != j) {
                int64_t defect = 0;
                for (int y = 0; y < 7; ++y) {
                    const int64_t excess = matrix[i][y] - 10 * matrix[j][y];
                    defect += excess > 0 ? excess : 0;
                }
                REQUIRE(defect == 180 && defect * 10 == denominator);
            }
        }
    }
    const long double slack_floor = fraction(1, 100000).hi;
    for (unsigned mask = 1; mask < 7; ++mask) {
        int64_t mass[3];
        int64_t dot_abs = 0;
        for (int i = 0; i < 3; ++i) {
            const int64_t ray = (mask & (1U << i)) ? 10 : 1;
            mass[i] = prior[i] * ray;
            dot_abs += dual_abs[i] * ray;
        }
        const Interval h = ternary_column_entropy(mass, 25, ln_two);
        const Interval slack = subtract(h, fraction(dot_abs, 1000000));
        REQUIRE(slack.lo > slack_floor);
        *min_slack = fminl(*min_slack, slack.lo);
    }
    Interval conditional = point(0);
    for (int y = 0; y < 7; ++y) {
        const int64_t mass[] = {prior[0] * matrix[0][y], prior[1] * matrix[1][y],
                                prior[2] * matrix[2][y]};
        conditional = add(conditional, ternary_column_entropy(mass, 25 * denominator, ln_two));
    }
    const Interval gain = subtract(fraction(9 * dual_total, 10000000), conditional);
    REQUIRE(gain.lo > fraction(275, 1000000).hi);
    return gain.lo;
}

int main(void)
{
    const Interval ln_two = log_significand(2);
    int rays[4] = {0};
    int pure_rays[4] = {0};
    check_rays(rays, pure_rays);

    int channels = 0;
    int trial_columns = 0;
    const long double map_err = check_map(&channels, &trial_columns);
    int two_tier_cases = 0;
    const long double two_tier_min = check_two_tier(ln_two, &two_tier_cases);

    long double min_gain = INFINITY;
    int staircases = 0;
    for (int k = 10; k <= 200; ++k) {
        const Interval gain = staircase_gain(k, k * (k - 8), ln_two);
        REQUIRE(gain.lo > 0);
        min_gain = fminl(min_gain, gain.lo);
        ++staircases;
    }
    const Interval gain_k10_r14 = staircase_gain(10, 14, ln_two);
    REQUIRE(gain_k10_r14.lo > fraction(180, 1000000).hi);
    int patterns = 0;
    int interior = 0;
    long double max_viol = -INFINITY;
    long double max_interior = -INFINITY;
    check_nine_patterns(ln_two, &patterns, &interior, &max_viol, &max_interior);

    long double ternary_slack = INFINITY;
    const long double ternary_gain = check_ternary(ln_two, &ternary_slack);

    printf("{\"rays\":[%d,%d,%d,%d],\"pure_rays\":[%d,%d,%d,%d],"
           "\"map_priors\":%d,\"map_channels\":%d,\"map_test_columns\":%d,\"map_max_err\":%.20Le,"
           "\"two_tier_cases\":%d,\"two_tier_min_slack_lower\":%.20Le,"
           "\"staircases\":%d,\"staircase_min_gain_lower\":%.20Le,\"k10_r14_gain_lower\":%.20Le,"
           "\"k9_pattern_cases\":%d,\"k9_interior_cases\":%d,"
           "\"k9_max_viol_upper\":%.20Le,\"k9_interior_max_viol_upper\":%.20Le,"
           "\"ternary_min_dual_slack_lower\":%.20Le,\"ternary_gain_lower\":%.20Le,"
           "\"c99_independent_verifier_v7_passed\": true}\n",
           rays[0], rays[1], rays[2], rays[3], pure_rays[0], pure_rays[1], pure_rays[2], pure_rays[3],
           PRIOR_COUNT, channels, trial_columns, map_err, two_tier_cases, two_tier_min,
           staircases, min_gain, gain_k10_r14.lo, patterns, interior, max_viol, max_interior,
           ternary_slack, ternary_gain);
    return EXIT_SUCCESS;
}
