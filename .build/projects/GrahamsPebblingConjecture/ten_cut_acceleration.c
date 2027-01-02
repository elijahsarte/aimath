/* The easy case has a full biconnected relay and at most one other fringe site. */
typedef unsigned long long Sites;
static Sites one(Sites mask) { return mask & -mask; }
static int index_of(Sites bit) { return __builtin_ctzll(bit); }
static int count(Sites mask) { return __builtin_popcountll(mask); }

static Sites expand(Sites mask, const Sites *neighbors) {
  Sites found = 0;
  while (mask) {
    Sites bit = one(mask);
    mask ^= bit;
    found |= neighbors[index_of(bit)];
  }
  return found;
}

static Sites flood(Sites start, Sites allowed, const Sites *neighbors) {
  Sites front = start, seen = start;
  while (front) {
    front = expand(front, neighbors) & allowed & ~seen;
    seen |= front;
  }
  return seen;
}

static int bypass(Sites v, Sites ancestors, Sites allowed, const Sites *neighbors,
                  Sites *visited, Sites *touched) {
  const Sites exits = neighbors[index_of(v)] & allowed;
  *visited |= v;
  *touched = exits & ancestors;
  while (exits & ~*visited) {
    Sites reaches;
    if (!bypass(one(exits & ~*visited), ancestors | v, allowed, neighbors,
                visited, &reaches)) return 0;
    if (ancestors) {
      if (!(reaches & ancestors)) return 0;
    } else if (exits & ~*visited) {
      return 0;
    }
    *touched |= reaches & ancestors;
  }
  return 1;
}

#ifdef _WIN32
__declspec(dllexport)
#endif
int easy_cut(Sites component, Sites cut, const Sites *neighbors) {
  Sites light_row = 0xffULL;
  while (count(light_row & cut) > 1) light_row <<= 8;
  Sites main = flood(one(light_row & ~cut), ~cut, neighbors);
  if ((component & (cut | main)) || count(~(component | cut | main)) > 1) return 0;
  Sites relays = expand(component, neighbors) & cut;
  while (relays) {
    Sites relay = one(relays);
    relays ^= relay;
    if (count(neighbors[index_of(relay)] & main) < 2) continue;
    Sites visited = 0, touched;
    if (bypass(relay, 0, main | relay, neighbors, &visited, &touched)
        && visited == (main | relay)) return 1;
  }
  return 0;
}
