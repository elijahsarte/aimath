/* A target relay plus a two-level forest from the remaining stock. */
#define easy_cut ten_cut_easy_cut
#include "ten_cut_acceleration.c"
#undef easy_cut

static int full_relay(Sites relays, Sites main, const Sites *neighbors) {
  while (relays) {
    Sites relay = one(relays);
    relays ^= relay;
    if (count(neighbors[index_of(relay)] & main) < 2) continue;
    Sites visited = 0, touched;
    if (bypass(relay, 0, main | relay, neighbors, &visited, &touched) &&
        visited == (main | relay)) return 1;
  }
  return 0;
}

static int cover_two(Sites outside, Sites cut, Sites main, const Sites *neighbors) {
  if (!outside) return 1;
  Sites covers[64];
  int n = 0;
  while (cut) {
    Sites z = one(cut);
    cut ^= z;
    Sites ends = neighbors[index_of(z)];
    Sites cover = ends & outside;
    if (!(ends & main) || !cover) continue;
    if (cover == outside) return 1;
    for (int i = 0; i < n; ++i)
      if ((covers[i] | cover) == outside) return 1;
    covers[n++] = cover;
  }
  return 0;
}


/* The original square has fewer than 256 undirected edges. */
struct Blocks {
  unsigned char depth[64];
  unsigned char clock;
  Sites from[256], to[256];
  int edges;
  Sites root, allowed;
  const Sites *neighbors;
  Sites best;
};

static int block_dfs(struct Blocks *s, Sites here, Sites parent) {
  int id = index_of(here);
  int low = s->depth[id] = ++s->clock;
  Sites exits = s->neighbors[id] & s->allowed & ~parent;
  while (exits) {
    Sites next = one(exits);
    exits ^= next;
    int v = index_of(next);
    int reached = s->depth[v];
    if (!reached) {
      int edge = s->edges++;
      s->from[edge] = here;
      s->to[edge] = next;
      reached = block_dfs(s, next, here);
      if (reached >= s->depth[id]) {
        Sites block = 0;
        while (s->edges > edge) {
          --s->edges;
          block |= s->from[s->edges] | s->to[s->edges];
        }
        if ((block & s->root) && count(block) > count(s->best)) s->best = block;
      }
    } else if (reached < s->depth[id]) {
      int edge = s->edges++;
      s->from[edge] = here;
      s->to[edge] = next;
    }
    if (reached < low) low = reached;
  }
  return low;
}

static int partial_relay(Sites relays, Sites occupied, Sites cut, const Sites *neighbors) {
  while (relays) {
    Sites z = one(relays);
    relays ^= z;
    if (count(neighbors[index_of(z)] & occupied) < 2) continue;
    struct Blocks s;
    __builtin_memset(&s, 0, sizeof s);
    s.root = z;
    s.allowed = occupied | z;
    s.neighbors = neighbors;
    block_dfs(&s, z, 0);
    if (count(s.best) < 3) continue;
    Sites core = s.best & occupied;
    Sites near = expand(core, neighbors) & occupied & ~core;
    Sites far = occupied & ~(core | near | expand(near, neighbors));
    if (cover_two(far, cut, core, neighbors)) return 1;
  }
  return 0;
}

#ifdef _WIN32
__declspec(dllexport)
#endif
int easy_cut(Sites component, Sites cut, const Sites *neighbors) {
  Sites remaining = ~(component | cut);
  Sites relays = expand(component, neighbors) & cut;
  if (full_relay(relays, remaining, neighbors)) return 1;
  Sites light_row = 0xffULL;
  while (count(light_row & cut) > 1) light_row <<= 8;
  Sites main = flood(one(light_row & ~cut), ~cut, neighbors);
  if (component & main) return 0;
  if (cover_two(remaining & ~main, cut, main, neighbors) && full_relay(relays, main, neighbors))
    return 1;
  return partial_relay(relays, remaining, cut, neighbors);
}
