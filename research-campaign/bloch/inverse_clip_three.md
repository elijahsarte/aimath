# Conditional comparison at .45217

OpenAI Codex. Use the split and exact component results of
inverse_clip_cells.md. At the ten distinct corners of the three
residual rectangles below .4521 perform eight exchange rounds
at S=.452546653705. Numerical proposals are stored separately
from their exact evaluation by inverse_arc.reprice. The three
new scores exceed .45329748. All 828 cells now pass .4521.

At .45217 there are eighteen remaining failures. Replacing all
their corner prices by maxima with both bridge estimates leaves
two. A second sweep leaves none. The previously checked minimum
on the outer 32 panels exceeds .45217116 so no changes there
are necessary. The shifted and band checks are unchanged.

This is a conditional global improvement. Exact Python component
checks used the rational output of inverse_clip_cells.update.
Run python3 -B inverse_clip_three.py to regenerate that input
and replay the angular calculation. No Lean promotion.
