#include "twelve_cut_acceleration.c"

struct QuotaSearch {
  Sites component, boundary, checked, failure;
  const Sites *neighbors;
  int row[8], options[8][256], lengths[8];
  unsigned column_bits[256];
  unsigned future[9];
  int weight[256];
};

/* Each column uses one four-bit digit. A subtraction is legal exactly
   when none of the digits borrows, which would set a high bit. */
static int walk_balanced(struct QuotaSearch *search, int depth, unsigned needs, Sites added) {
  if (depth == 8) {
    if (needs != 0) return 1;
    Sites cut = search->boundary | added;
    if (!easy_cut(search->component, cut, search->neighbors)) {
      search->failure = cut;
      return 0;
    }
    ++search->checked;
    return 1;
  }
  const int row = search->row[depth];
  const unsigned future = search->future[depth + 1];
  for (int i = 0; i < search->lengths[depth]; ++i) {
    const int mask = search->options[depth][i];
    const unsigned adjusted = needs - search->column_bits[mask];
    if (adjusted & 0x88888888U) continue;
    if ((future - adjusted) & 0x88888888U) continue;
    if (!walk_balanced(search, depth + 1, adjusted, added | ((Sites)mask << (8 * row)))) return 0;
  }
  return 1;
}

#ifdef _WIN32
__declspec(dllexport)
#endif
int balanced_cuts(Sites component, Sites boundary, unsigned row_quota, unsigned column_quota,
                  const Sites *neighbors, Sites *result) {
  struct QuotaSearch s;
  s.component = component;
  s.boundary = boundary;
  s.neighbors = neighbors;
  s.checked = s.failure = 0;
  unsigned needs = 0;
  int choices[256];
  int degrees[8], free_masks[8];
  for (int j = 0; j < 8; ++j) {
    int required = (int)((column_quota >> (4 * j)) & 15)
                   - count(boundary & (0x0101010101010101ULL << j));
    if (required < 0) return 1;
    needs |= (unsigned)required << (4 * j);
  }
  for (int row = 0; row < 8; ++row) {
    const int fixed = (boundary >> (8 * row)) & 255;
    free_masks[row] = (~(component | boundary) >> (8 * row)) & 255;
    degrees[row] = (int)((row_quota >> (4 * row)) & 15) - count(fixed);
    if (degrees[row] < 0 || count(free_masks[row]) < degrees[row]) return 1;
  }
  for (int mask = 0; mask < 256; ++mask) {
    s.weight[mask] = count(mask);
    s.column_bits[mask] = 0;
    for (int j = 0; j < 8; ++j)
      if (mask & (1 << j)) s.column_bits[mask] |= 1U << (4 * j);
  }
  unsigned used_rows = 0;
  for (int depth = 0; depth < 8; ++depth) {
    int best_row = -1;
    int best_length = 257;
    for (int row = 0; row < 8; ++row) {
      if ((used_rows >> row) & 1) continue;
      int length = 0;
      for (int mask = 0; mask < 256; ++mask)
        if (!(mask & ~free_masks[row]) && s.weight[mask] == degrees[row] &&
            !((needs - s.column_bits[mask]) & 0x88888888U)) choices[length++] = mask;
      if (length < best_length) {
        best_row = row;
        best_length = length;
        for (int i = 0; i < length; ++i) s.options[depth][i] = choices[i];
      }
    }
    s.row[depth] = best_row;
    s.lengths[depth] = best_length;
    if (best_length == 0) return 1;
    used_rows |= 1U << best_row;
  }
  s.future[8] = 0;
  for (int depth = 7; depth >= 0; --depth) {
    unsigned possible = 0;
    for (int i = 0; i < s.lengths[depth]; ++i) possible |= s.options[depth][i];
    s.future[depth] = s.future[depth + 1] + s.column_bits[possible];
  }
  /* No column needs more than four more holes. This also keeps each
     difference within the range where its high bit detects a borrow. */
  for (int depth = 0; depth < 8; ++depth) {
    unsigned capped = 0;
    for (int j = 0; j < 8; ++j) {
      unsigned digit = (s.future[depth] >> (4 * j)) & 15;
      capped |= (digit > 4 ? 4 : digit) << (4 * j);
    }
    s.future[depth] = capped;
  }
  if (((s.future[0] - needs) & 0x88888888U) != 0) return 1;
  const int ok = walk_balanced(&s, 0, needs, 0);
  result[0] += s.checked;
  result[1] = s.failure;
  return ok;
}
