/* Integer enumeration of 64-pebble placements on the original square. */
typedef unsigned char Stock;
typedef unsigned short Price;
typedef unsigned long long Mask;
typedef int (*Replay)(const Stock *);

enum { ORDER = 64, MAX_PATHS = 512, IMPOSSIBLE = 1000000000 };

struct Search {
  int count, support, limit, stride, average_budget;
  const Stock *vertices, *cap;
  const Mask *followers;
  const Price *path_prices;
  const unsigned int *averages;
  int distance_from_apex[ORDER], cost_from_apex[ORDER], demand[ORDER];
  int midpoint_count[ORDER], midpoints[ORDER][ORDER];
  int discount_count[ORDER], discounts[ORDER][ORDER];
  int gap, max_mass[ORDER + 1][ORDER + 1];
  int minimum[ORDER + 1][ORDER + 1][ORDER + 1];
  Stock bound[ORDER], placement[ORDER];
  Mask counts[4];
  Replay replay;
};

static int min_int(int a, int b) { return a < b ? a : b; }

static void fill_minima(struct Search *s) {
  /* Ignore symmetry and discounted caps. This is a lower bound on the
     cost of finishing any prefix with the given mass and support. */
  for (int i = s->count; i >= 0; --i) {
    for (int mass = 0; mass <= ORDER; ++mass) {
      for (int used = 0; used <= s->support; ++used) {
        int best = IMPOSSIBLE;
        if (used == 0) {
          best = mass == 0 ? 0 : IMPOSSIBLE;
        } else if (s->count - i >= used && mass >= used) {
          int v = s->vertices[i];
          best = s->minimum[i + 1][mass][used];
          int upper = min_int(s->cap[v], mass - used + 1);
          for (int q = 1; q <= upper; ++q) {
            int price = s->averages[v * ORDER + q];
            int next = price + s->minimum[i + 1][mass - q][used - 1];
            best = min_int(best, next);
          }
        }
        s->minimum[i][mass][used] = best;
      }
    }
  }
}

static void fix_apex(struct Search *s, int count) {
  s->gap = ORDER - count;
  for (int v = 0; v < ORDER; ++v) {
    int d = s->distance_from_apex[v];
    s->bound[v] = d < 0 ? s->cap[v] : min_int(s->cap[v], (s->gap - 1) >> d);
  }
}

static void fill_capacities(struct Search *s) {
  for (int i = s->count - 1; i >= 1; --i) {
    for (int k = 1; k <= s->support; ++k) {
      int without = s->max_mass[i + 1][k];
      int with = s->max_mass[i + 1][k - 1] + s->bound[s->vertices[i]];
      s->max_mass[i][k] = without > with ? without : with;
    }
  }
}

static int cap_stock(const struct Search *s, int donor, int upper) {
  /* Reserve one meeting packet for this donor. Every already assigned
     source may fund part of one of the other packets. */
  for (int i = 0; i < s->midpoint_count[donor]; ++i) {
    int meet = s->midpoints[donor][i];
    int used = min_int(s->demand[meet] - 1, s->discount_count[meet]);
    int left = s->gap - 1;
    for (int j = 0; j < used; ++j) left -= s->discounts[meet][j];
    if (left < s->cost_from_apex[meet]) {
      upper = min_int(upper, left / s->cost_from_apex[donor]);
    }
  }
  return upper;
}

static void track_stock(struct Search *s, int donor, int count, int insert) {
  for (int i = 0; i < s->midpoint_count[donor]; ++i) {
    int meet = s->midpoints[donor][i];
    int value = min_int(s->cost_from_apex[meet], s->cost_from_apex[donor] * count);
    int *list = s->discounts[meet];
    if (insert) {
      int j = s->discount_count[meet]++;
      while (j > 0 && list[j - 1] < value) {
        list[j] = list[j - 1];
        --j;
      }
      list[j] = value;
    } else {
      int j = 0;
      int n = --s->discount_count[meet];
      /* The recursive visit restores its own entries before returning. */
      while (list[j] != value) ++j;
      for (; j < n; ++j) list[j] = list[j + 1];
    }
  }
}

static int visit(struct Search *s, int i, int mass, int used, int average,
                 const Price *vector, int solved) {
  if (i && s->limit == ORDER && mass > s->max_mass[i][used]) return 1;
  int remaining = s->minimum[i][mass][used];
  if (remaining == IMPOSSIBLE) return 1;
  ++s->counts[0];
  if (solved) { ++s->counts[1]; return 1; }
  if (average + remaining > s->average_budget) { ++s->counts[2]; return 1; }
  if (!used) {
    ++s->counts[3];
    return s->replay(s->placement);
  }

  int v = s->vertices[i];
  int upper = min_int(s->bound[v], mass - used + 1);
  if (i) upper = cap_stock(s, v, upper);
  int fixed_apex = i == 0 && s->limit == ORDER;
  Stock keep[ORDER];
  for (Mask mask = s->followers[i]; mask; mask &= mask - 1) {
    int k = __builtin_ctzll(mask);
    keep[k] = s->bound[k];
  }
  for (int q = 0; q <= upper; ++q) {
    if (s->minimum[i + 1][mass - q][used - (q > 0)] == IMPOSSIBLE) continue;
    if (fixed_apex) fix_apex(s, q);
    for (Mask mask = s->followers[i]; mask; mask &= mask - 1) {
      int k = __builtin_ctzll(mask);
      s->bound[k] = min_int(fixed_apex ? s->bound[k] : keep[k], q);
    }
    if (fixed_apex) fill_capacities(s);
    s->placement[v] = q;
    if (q) {
      Price combined[MAX_PATHS];
      const Price *addition = s->path_prices + (v * ORDER + q) * s->stride;
      int hit = 0;
      for (int j = 0; j < s->stride; ++j) {
        combined[j] = vector[j] + addition[j];
        hit |= combined[j] >= s->limit;
      }
      if (i && !hit) track_stock(s, v, q, 1);
      int price = s->averages[v * ORDER + q];
      int ok = visit(s, i + 1, mass - q, used - 1, average + price, combined, hit);
      if (i && !hit) track_stock(s, v, q, 0);
      if (!ok) return 0;
    } else if (!visit(s, i + 1, mass, used, average, vector, 0)) {
      return 0;
    }
  }
  s->placement[v] = 0;
  for (Mask mask = s->followers[i]; mask; mask &= mask - 1) {
    int k = __builtin_ctzll(mask);
    s->bound[k] = keep[k];
  }
  return 1;
}

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT __attribute__((visibility("default")))
#endif

EXPORT Mask midpoint_workspace_size(void) {
  return sizeof(struct Search);
}

EXPORT int midpoint_slice(int count, int support, int limit, int paths, int stride,
                          const Stock *vertices, const Stock *cap, const Mask *followers,
                          const Price *path_prices, const unsigned int *averages,
                          const int *distances, int root, Mask *results, Replay replay,
                          void *workspace) {
  if (count < 1 || count > ORDER || support < 1 || support > ORDER ||
      limit < 1 || limit > ORDER || paths < 1 || paths > stride || stride > MAX_PATHS) return 0;
  struct Search *s = workspace;
  if (!s) return 0;
  __builtin_memset(s, 0, sizeof(*s));
  s->count = count;
  s->support = support;
  s->limit = limit;
  s->stride = stride;
  s->average_budget = (limit - 1) * paths;
  s->vertices = vertices;
  s->cap = cap;
  s->followers = followers;
  s->path_prices = path_prices;
  s->averages = averages;
  s->replay = replay;
  int apex = vertices[0];
  for (int v = 0; v < ORDER; ++v) {
    int distance = distances[apex * ORDER + v];
    s->bound[v] = cap[v];
    s->cost_from_apex[v] = 1 << distance;
    s->demand[v] = 1 << distances[v * ORDER + root];
    s->distance_from_apex[v] = v != apex && distance + distances[v * ORDER + root] == 6 ? distance : -1;
    if (limit != ORDER || v == apex) continue;
    for (int m = 0; m < ORDER; ++m) {
      int length = distances[apex * ORDER + m];
      if (distance + distances[v * ORDER + m] == length && length + distances[m * ORDER + root] == 6) {
        s->midpoints[v][s->midpoint_count[v]++] = m;
      }
    }
  }
  fill_minima(s);
  Price initial[MAX_PATHS] = {0};
  int ok = visit(s, 0, ORDER, support, 0, initial, 0);
  for (int i = 0; i < 4; ++i) results[i] = s->counts[i];
  return ok;
}
