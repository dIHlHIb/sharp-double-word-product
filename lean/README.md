# Lean verification of DWTimesDW2

Run `sh check.sh` at the root with Lean 4.19.0. The script accepts
an absolute path in `LEAN`. It builds fresh modules one at a time.

[STATUS](../STATUS.md) describes the coordinates and earlier modules.
For p ≥ 6 the new argument is as follows.

* Compare expands the five inequalities of Section 3 in squared ticks.
* Narrow applies the absolute bounds to a pair at least as good as the
  reference. It proves the small range of high words and the error budgets.
* Signs uses the grid of the first cross product to determine its rounding
  direction and forces both low words positive.
* Maximum eliminates the other high pairs by charging the denominator
  decrease against the loss in the low product. It then determines both
  low words. `Product.maximum` gives the bound and the necessary equality
  condition. `Product.witness` proves attainment in the base scale.
  `Product.six` applies the bound at p = 6 and proves equality there.

Here T = 2^k, G = NT, R = NG. For the reference input the error is
5G²−12GT+3T² and the product is (R+3G−3T)(R+3G−T).
Thus the comparison of error divided by product is exactly the one
in the paper after canceling the common N². Positive high words in
[1,2) and arbitrary common scale are as in the original proof.

The exact upper bound and uniqueness at p = 3, 4, 5 remain outside Lean.
Author dIHlHIb. Extensive AI assistance. No human expert or journal review.
