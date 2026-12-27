# Partial Lean proof

"PROVED" refers to Lean 4.19.0. Nothing that is only assumed in Lean is called proved.
Every row holds in the scaled coordinates explained below.

| Claim of the note | Lean coverage |
|---|---|
| Exact maximum C_p at every p ≥ 3 | **PROVED in part**: the value is attained (next two rows) and no input reaches 5u². The matching upper bound is **PROVED for p ≥ 6** in [Maximum](lean/Maximum.lean). At p = 3, 4, 5 the exact upper bound remains open in Lean. |
| For p ≥ 4 the pair x = y = 1+2u, a = u−3u², b = u−u² is normalized, gives (z,f) = (1+6u, 0) and attains the fraction | **PROVED in full** by [`Product.witness`](lean/Attainment.lean). |
| At p = 3 the pair x = y = 3/2, a = b = 7/64 attains 23616/10609 | **PROVED in full** by [`Product.atThree`](lean/Product.lean). |
| 5 is the least uniform coefficient of u² | **PROVED in full** in scaled coordinates. [`Product.upperFive`](lean/Uniform.lean) gives the strict bound for every p ≥ 3. [`Product.lower`](lean/Limit.lean) gives, for each rational A/B < 5, a precision and an input with a larger coefficient. |
| C_p = 5 − 42u + O(u²) | **PROVED in part**: [`Product.difference`](lean/Limit.lean) shows that the attained fraction lies strictly between 5 − 44u and 5 for p ≥ 4. The coefficient 42 is not a separate result. |
| The maximizing pair is unique | **PROVED for p ≥ 6** by Product.maximum with Product.witness. Open in Lean at p = 3, 4, 5. |
| Exchanging the operands loses equality for p ≥ 4 | **PROVED in part**: `Product.witness` shows that the exchanged pair has a strictly smaller error with the same exact product. That it is then below the maximum uses only that the fraction is attained. |
| First reductions of Section 3 | **PROVED in part**: [`Product.region`](lean/Region.lean) proves the error identity, the exactness of e and of the final FastTwoSum, and the four absolute bounds. [`Region.cut`](lean/Uniform.lean) proves the budgets 5u² and 4u² for xy ≤ 2. |
| Sections 3 and 4, precision-specific inequalities through identification of both lows | **PROVED for p ≥ 6** by Compare, Narrow, Signs and Maximum. |
| Enumeration and tails for p = 3, 4, 5, localization counts, binary64 outputs, prior results | **NOT covered**. |

## Reading the statements

[Product.lean](lean/Product.lean) works with mathematical integers. Put N = 2^p, u = 1/N and
R = N²·2^k. Divide x, a, y, b by R to recover the words, and divide every result of `run` and `err`
by R². `upperFive` holds for every k, so there is no smallest nonzero low word. `witness` and `lower` use k = 0,
and `atThree` has N = 8, R = 64.

`Valid N x a` says that both words are in the format and RN(x+a) = x. The format test `Word` in
[Binary.lean](lean/Binary.lean) accepts a multiple of a power of two with multiplier at most N in
magnitude. This includes zero, short significands and the endpoint N, which is the next power of two.
`rn` rounds to nearest with ties to even: `step` finds the spacing of the binade and `quant` chooses
between the two neighbours, with Euclidean division for negative arguments. Integers below N ticks are exact.

`run` performs h, e, q, j, w and then [`fast`](lean/Fast.lean), which returns z = RN(h+w) and
f = RN(w − RN(z−h)). Each fused operation forms the whole integer expression and rounds once. `err` is the exact
|z+f − (x+a)(y+b)|. The coefficient of u² is therefore err·N²/((x+a)(y+b)), and `upperFive`
states that it is below 5. For the witness the error is 5R − 12N + 3 and the product is
(R+3N−3)(R+3N−1), which gives the fraction of the note after division by R².

The passage from arbitrary nonzero pairs to 1 ≤ x, y < 2 is a hand argument: signs and powers of two commute with
every operation, and k can be chosen large enough to make the four scaled words integers. Lean does
not prove it. Exponents are unbounded. Nothing is proved about a compiled program or about hardware.

## Checking

`sh check.sh` needs only Lean 4.19.0. It scans the sources, builds a fresh copy in a temporary directory, prints
the axiom reports and removes its files. The only axioms are `propext`, `Classical.choice` and
`Quot.sound`. No theorem uses `Lean.ofReduceBool` or `native_decide`. The finite cases are evaluated by the kernel with
the shortcut proved in [Evaluation.lean](lean/Evaluation.lean). The `#eval` line is a diagnostic and proves nothing.
The Lean sources and the shell script are MIT licensed. This guide is CC BY 4.0.


The unchanged paper predates formalization. Its statement about lack
of formalization is superseded for the scaled exact result for p ≥ 6.
See the [module guide](lean/README.md). The analytic proof does not depend
on the enumeration for p = 6 through 8.

Author dIHlHIb. Extensive AI assistance. No human expert or journal review.
