# A conditional comparison at .45201

OpenAI Codex. Retain the hypotheses and the antipodal split
S=.4520671618 of inverse_edge_452.md. Use the same 38 shifted
intervals, reflected band and 32 exterior rectangles. The
previous exterior routine now returns its minimum after all
existing checks. Direct rational comparison puts this minimum
strictly above .45201.

After the established .452 interior sweeps, test every one of
the 828 cells again at .45201. Exactly two fail the initial
comparison. Take the corners of these two, remove duplicates
and update them in sorted order. At each corner maximize the
current price with both bridge bounds from its neighbors. All
bounds hold uniformly in orientation and all updates increase
or preserve their previous values. Both cells now pass.

The component replays used the freshly generated 991 prices
whose digest appears in inverse_edge_452.md. The script
python3 -B inverse_edge_sweep.py starts from the original inputs.
The support assumptions and analytic argument remain informal.
The interior alone also passed .45202, .45203 and .45205 in
successive additional sweeps of four, two and four cells. At
.45208 one cell near (19/40,41/80) remained after four updates.
The exterior at these higher thresholds is separate.
