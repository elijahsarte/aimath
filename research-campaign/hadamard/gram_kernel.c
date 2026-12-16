/* OpenAI Codex. Exact modular pivot screen for the root Gram matrix. */
#include <stdint.h>

#define PRIME 1009
#define MAX_ORDER 23

static int residue(int64_t n)
{
    int result = (int)(n % PRIME);
    return result < 0 ? result + PRIME : result;
}

int gram_pivots(int n, const uint32_t *adjacency, const int *sum,
                const int *inverse)
{
    if (n < 1 || n > MAX_ORDER)
        return 0;

    int matrix[MAX_ORDER][MAX_ORDER];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j <= i; ++j) {
            int edge = (int)((adjacency[i] >> j) & UINT32_C(1));
            int gram = (n + 1) * (i == j) - 1 + 4 * edge;
            matrix[i][j] = residue((int64_t)n * gram - (int64_t)sum[i] * sum[j]);
        }

    for (int i = n - 1; i >= 0; --i) {
        int pivot = matrix[i][i];
        if (!pivot)
            return 0;
        for (int j = 0; j < i; ++j) {
            int factor = inverse[pivot] * matrix[i][j] % PRIME;
            if (!factor)
                continue;
            for (int k = 0; k <= j; ++k)
                matrix[j][k] = residue(matrix[j][k] - factor * matrix[i][k]);
        }
    }
    return 1;
}
