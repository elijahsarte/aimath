/* Prescribe the antipodal stock and add necessary bounds from pairs of sites. */
#include "midpoint_search.c"

typedef void (*ReportApex)(int, const Mask *);
enum { GROUPS = 4 };

struct CoupledSearch {
  struct Search search;
  int least_apex, most_apex;
  const Stock *pair_limits;
  const unsigned int *group_prices;
  const int *group_budgets;
  int group_minimum[ORDER + 1][ORDER + 1][ORDER + 1][GROUPS];
  ReportApex report;
};

static void group_suffix_bounds(struct CoupledSearch *c) {
  struct Search *s = &c->search;
  for (int i = s->count; i >= 1; --i) {
    for (int mass = 0; mass <= ORDER; ++mass) {
      for (int used = 0; used <= s->support; ++used) {
        int *best = c->group_minimum[i][mass][used];
        for (int g = 0; g < GROUPS; ++g)
          best[g] = !used && !mass ? 0 : IMPOSSIBLE;
        if (!used || s->count - i < used || mass < used) continue;
        int v = s->vertices[i];
        for (int g = 0; g < GROUPS; ++g)
          best[g] = c->group_minimum[i + 1][mass][used][g];
        int upper = min_int(s->bound[v], mass - used + 1);
        for (int q = 1; q <= upper; ++q) {
          const unsigned int *price = c->group_prices + (v * ORDER + q) * GROUPS;
          const int *tail = c->group_minimum[i + 1][mass - q][used - 1];
          for (int g = 0; g < GROUPS; ++g)
            best[g] = min_int(best[g], (int)price[g] + tail[g]);
        }
      }
    }
  }
}

static void tighten_with_stock(struct CoupledSearch *c, int i, int vertex, int count) {
  struct Search *s = &c->search;
  if (count) {
    const Stock *pair = c->pair_limits + (vertex * ORDER + count) * ORDER;
    for (int u = 0; u < ORDER; ++u)
      s->bound[u] = min_int(s->bound[u], pair[u]);
  }
  for (Mask pending = s->followers[i]; pending; pending &= pending - 1) {
    int u = __builtin_ctzll(pending);
    s->bound[u] = min_int(s->bound[u], count);
  }
}

static int visit_coupled(struct CoupledSearch *c, int i, int mass, int used, int average,
                         const Price *prices, const int *groups, int solved) {
  struct Search *s = &c->search;
  if (i && mass > s->max_mass[i][used]) return 1;
  int remaining = s->minimum[i][mass][used];
  if (remaining == IMPOSSIBLE) return 1;
  ++s->counts[0];
  if (solved) { ++s->counts[1]; return 1; }
  if (average + remaining > s->average_budget) { ++s->counts[2]; return 1; }
  if (i) {
    const int *tail = c->group_minimum[i][mass][used];
    for (int g = 0; g < GROUPS; ++g) {
      if (groups[g] + tail[g] > c->group_budgets[g]) {
        ++s->counts[2];
        return 1;
      }
    }
  }
  if (!used) { ++s->counts[3]; return s->replay(s->placement); }

  int v = s->vertices[i];
  int upper = min_int(s->bound[v], mass - used + 1);
  int lower = i ? 0 : c->least_apex;
  upper = i ? cap_stock(s, v, upper) : min_int(upper, c->most_apex);
  Stock saved[ORDER];
  __builtin_memcpy(saved, s->bound, ORDER);
  for (int q = upper; q >= lower; --q) {
    int next_used = used - (q > 0);
    if (i && s->minimum[i + 1][mass - q][next_used] == IMPOSSIBLE) continue;
    if (i) __builtin_memcpy(s->bound, saved, ORDER);
    else fix_apex(s, q);
    tighten_with_stock(c, i, v, q);
    if (!i) {
      fill_capacities(s);
      const Stock *uncapped = s->cap;
      s->cap = s->bound;
      fill_minima(s);
      s->cap = uncapped;
      group_suffix_bounds(c);
    }
    s->placement[v] = q;
    if (q) {
      Price combined[MAX_PATHS];
      const Price *addition = s->path_prices + (v * ORDER + q) * s->stride;
      int hit = 0;
      for (int j = 0; j < s->stride; ++j) {
        combined[j] = prices[j] + addition[j];
        hit |= combined[j] >= ORDER;
      }
      int totals[GROUPS];
      const unsigned int *local = c->group_prices + (v * ORDER + q) * GROUPS;
      for (int g = 0; g < GROUPS; ++g) totals[g] = groups[g] + local[g];
      if (i && !hit) track_stock(s, v, q, 1);
      int done = visit_coupled(c, i + 1, mass - q, next_used,
                              average + s->averages[v * ORDER + q], combined, totals, hit);
      if (i && !hit) track_stock(s, v, q, 0);
      if (!done) return 0;
    } else if (!visit_coupled(c, i + 1, mass, next_used, average, prices, groups, 0)) {
      return 0;
    }
    if (!i) c->report(q, s->counts);
  }
  s->placement[v] = 0;
  __builtin_memcpy(s->bound, saved, ORDER);
  return 1;
}

EXPORT Mask coupled_workspace_size(void) { return sizeof(struct CoupledSearch); }

EXPORT int coupled_midpoint_slice(int count, int support, int limit, int paths, int stride,
                                  const Stock *vertices, const Stock *cap, const Mask *followers,
                                  const Price *prices, const unsigned int *averages,
                                  const int *distances, int root, Mask *results, Replay replay,
                                  void *work, const Stock *pair_limits,
                                  const unsigned int *group_prices, const int *group_budgets,
                                  int least_apex, int most_apex, ReportApex report) {
  if (count < 1 || count > ORDER || support < 1 || support > ORDER || limit != ORDER ||
      paths < 1 || paths > stride || stride > MAX_PATHS || least_apex < 0 ||
      least_apex > most_apex || most_apex >= ORDER || !work) return 0;
  struct CoupledSearch *c = work;
  __builtin_memset(c, 0, sizeof(*c));
  struct Search *s = &c->search;
  s->count = count;
  s->support = support;
  s->limit = limit;
  s->stride = stride;
  s->average_budget = (limit - 1) * paths;
  s->vertices = vertices;
  s->cap = cap;
  s->followers = followers;
  s->path_prices = prices;
  s->averages = averages;
  s->replay = replay;
  c->pair_limits = pair_limits;
  c->group_prices = group_prices;
  c->group_budgets = group_budgets;
  c->least_apex = least_apex;
  c->most_apex = most_apex;
  c->report = report;
  int apex = vertices[0];
  for (int v = 0; v < ORDER; ++v) {
    int distance = distances[apex * ORDER + v];
    int to_root = distances[v * ORDER + root];
    s->bound[v] = cap[v];
    s->cost_from_apex[v] = 1 << distance;
    s->demand[v] = 1 << to_root;
    s->distance_from_apex[v] = v != apex && distance + to_root == 6 ? distance : -1;
    if (v == apex) continue;
    for (int m = 0; m < ORDER; ++m) {
      int length = distances[apex * ORDER + m];
      if (distance + distances[v * ORDER + m] == length && length + distances[m * ORDER + root] == 6)
        s->midpoints[v][s->midpoint_count[v]++] = m;
    }
  }
  fill_minima(s);
  const Price initial[MAX_PATHS] = {0};
  const int empty_groups[GROUPS] = {0};
  int done = visit_coupled(c, 0, ORDER, support, 0, initial, empty_groups, 0);
  for (int i = 0; i < 4; ++i) results[i] = s->counts[i];
  return done;
}
