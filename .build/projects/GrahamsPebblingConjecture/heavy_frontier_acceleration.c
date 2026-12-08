#include "ten_cut_acceleration.c"

typedef void (*DetachedShape)(Sites part, Sites border);

struct Box {
  Sites rows, columns;
  const Sites *neighbors;
  int budget;
  DetachedShape report;
};

static int line_budget(Sites part, Sites holes, Sites heavy, Sites line,
                       int shift, int budget, Sites *saturated) {
  int required = 0;
  Sites at_minimum = 0, closed = 0;
  for (int i = 0; i < 8; ++i, line <<= shift) {
    int chosen = count(holes & line);
    int lower = (heavy & line) ? 2 : 0;
    if (lower ? count(part & line) > 6 : chosen > 1) return 0;
    required += chosen < lower ? lower : chosen;
    if (chosen >= lower) at_minimum |= line;
    if (!lower && chosen == 1) closed |= line;
  }
  if (required > budget) return 0;
  *saturated |= closed | (required == budget ? at_minimum : 0);
  return 1;
}

static int feasible(const struct Box *box, Sites part, Sites holes, Sites *saturated) {
  return count(holes) <= box->budget &&
    line_budget(part, holes, box->rows, 0xffULL, 8, box->budget, saturated) &&
    line_budget(part, holes, box->columns, 0x0101010101010101ULL, 1, box->budget, saturated);
}

static void grow(const struct Box *box, Sites part, Sites adjacent, Sites available) {
  Sites border;
  for (;;) {
    border = adjacent & ~part;
    Sites saturated = 0;
    if (!feasible(box, part, border & ~available, &saturated)) return;
    Sites forced = border & available & saturated;
    if (!forced) break;
    part |= forced;
    available ^= forced;
    adjacent |= expand(forced, box->neighbors);
  }
  Sites discarded = 0;
  if (feasible(box, part, border, &discarded)) box->report(part, border);
  for (Sites candidates = border & available; candidates; candidates &= candidates - 1) {
    Sites v = one(candidates);
    available ^= v;
    grow(box, part | v, adjacent | box->neighbors[index_of(v)], available);
    discarded = 0;
    if (!feasible(box, part, border & ~available, &discarded)) return;
  }
}

#ifdef _WIN32
__declspec(dllexport)
#endif
void box_parts(Sites rows, Sites columns, int row_slack, int col_slack, int budget,
               const Sites *neighbors, DetachedShape report) {
  Sites editable = 0;
  for (Sites possible = rows & columns; possible; possible &= possible - 1) {
    Sites v = one(possible);
    Sites neighbors_of_v = neighbors[index_of(v)];
    if (count(neighbors_of_v & ~rows) <= row_slack && count(neighbors_of_v & ~columns) <= col_slack)
      editable |= v;
  }
  struct Box box = {rows, columns, neighbors, budget, report};
  Sites available = editable;
  for (Sites candidates = editable; candidates; candidates &= candidates - 1) {
    Sites v = one(candidates);
    available ^= v;
    grow(&box, v, neighbors[index_of(v)], available);
  }
}

#ifdef _WIN32
__declspec(dllexport)
#endif
int outside_bound(Sites detached, Sites cut, const Sites *neighbors, int excess) {
  Sites main = ~(detached | cut);
  if (flood(one(main), main, neighbors) != main) return -1;
  Sites seen = main;
  Sites frontier = main;
  int loss = 0;
  for (int d = 1; detached; ++d) {
    frontier = expand(frontier, neighbors) & ~seen;
    if (!frontier) return 0;
    seen |= frontier;
    loss += count(detached & frontier) * ((1 << d) - 2);
    if (loss >= excess) return 0;
    detached &= ~frontier;
  }
  return 1;
}
