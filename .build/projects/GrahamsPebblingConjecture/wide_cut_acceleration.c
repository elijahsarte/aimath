#include "ten_cut_acceleration.c"

typedef int (*Candidate)(Sites);

struct CutOrder {
  Sites component, boundary;
  const Sites *neighbors;
  const int *column_before;
  int succeeding_row[8];
  int row_masks[8][256];
  int row_choices[8];
  int current[8];
  Sites columns[8];
  Sites easy, remaining;
  Candidate verify, sample;
};

static int ordered_columns(const struct CutOrder *order, Sites used) {
  for (int j = 0; j < 8; ++j) {
    int before = order->column_before[j];
    if (before >= 0 && ((used & order->columns[j]) >> j) <
                        ((used & order->columns[before]) >> before)) return 0;
  }
  return 1;
}

static int walk_cuts(struct CutOrder *order, int row, int left, Sites used) {
  if (row < 0) {
    if (left) return 1;
    Sites cut = order->boundary | used;
    if (easy_cut(order->component, cut, order->neighbors)) {
      if (order->easy % 100000 == 0 && !order->sample(cut)) return 0;
      ++order->easy;
      return 1;
    }
    ++order->remaining;
    return order->verify(cut);
  }
  int next = order->succeeding_row[row];
  int upper = next < 0 ? 255 : order->current[next];
  for (int i = 0; i < order->row_choices[row]; ++i) {
    int mask = order->row_masks[row][i];
    if (mask > upper) break;
    int n = count(mask);
    Sites extended = used | ((Sites)mask << (8 * row));
    /* Lower rows cannot change the first differing bit of two columns. */
    if (n <= left && ordered_columns(order, extended)) {
      order->current[row] = mask;
      if (!walk_cuts(order, row - 1, left - n, extended)) return 0;
    }
  }
  return 1;
}

#ifdef _WIN32
__declspec(dllexport)
#endif
int wide_cuts(Sites component, Sites boundary, int size, const Sites *neighbors,
              const int *row_before, const int *column_before,
              Candidate verify, Candidate sample, Sites *counts) {
  struct CutOrder order;
  order.component = component;
  order.boundary = boundary;
  order.neighbors = neighbors;
  order.column_before = column_before;
  order.easy = order.remaining = 0;
  order.verify = verify;
  order.sample = sample;
  int extra = size - count(boundary);
  for (int i = 0; i < 8; ++i) order.succeeding_row[i] = -1;
  for (int i = 0; i < 8; ++i) {
    if (row_before[i] >= 0) order.succeeding_row[row_before[i]] = i;
    order.columns[i] = 0x0101010101010101ULL << i;
    int allowed = (~(component | boundary) >> (8 * i)) & 255;
    int length = 0;
    for (int mask = 0; mask < 256; ++mask)
      if (!(mask & ~allowed) && count(mask) <= extra) order.row_masks[i][length++] = mask;
    order.row_choices[i] = length;
  }
  int ok = walk_cuts(&order, 7, extra, 0);
  counts[0] = order.easy;
  counts[1] = order.remaining;
  return ok;
}
