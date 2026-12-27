# The exact relative error maximum of DWTimesDW2

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Binary64 inputs](vectors.csv)

## Prior work

[Joldeş, Muller and Popescu (2017), Algorithm 11 and Theorem 5.3](https://doi.org/10.1145/3121432) bounded the relative error by (6 + u/2)u²/(1 + u)² for p ≥ 5 and reported a binary64 example near 4.9433u². [Muller and Rideau (2022), Algorithm 7 and Theorem 2.7 in HAL v2](https://hal.science/hal-02972245v2/document#page=12) reduced the bound to 5u²/(1 + u)² for p ≥ 5 and left asymptotic optimality open. [Boldo et al. (2023), Algorithm 15 and Table 5.1](https://guillaume.melquiond.fr/doc/23-actanum.pdf#page=68) and [Stloukal and Jézéquel (2026), Algorithm 4](https://arxiv.org/pdf/2611.08371#page=9) give the simpler bound 5u².

[Muller (2023), slides 26–28](https://perso.ens-lyon.fr/jean-michel.muller/CSNC2023.pdf#page=26) reported binary64 errors above 4.98u². For the same [operation order](https://github.com/NVIDIA/cccl/blob/39977afc5fe766f91043dc36b5ae5d5d90f4cd03/libcudacxx/include/cuda/__fp/fpmp_impl_muladd.h#L293-L313), [NVIDIA CCCL’s revised mid pair product](https://github.com/NVIDIA/cccl/pull/12519) reached reported coefficients of 5.00 in binary32 and 4.99 in binary64. These are rounded measurements.

The paper builds on the split at xy = 2 and the denominator estimates of Muller and Rideau, §2.7. It proves that 5 is the least uniform coefficient, gives the exact maximum at every precision p ≥ 3 and identifies every ordered pair attaining it.

## Exact maximum

Use nonzero double words X = x+a and Y = y+b with RN(X) = x and RN(Y) = y. All four words have binary precision p ≥ 3 with unbounded exponents. RN rounds to nearest with ties to even and u = 2⁻ᵖ. The output words z and f satisfy Z = z+f exactly and RN(Z) = z. Each FMA rounds the entire product plus addend once.

    h = RN(xy)             e = FMA(x,y,−h)
    q = RN(xb)             j = FMA(a,y,q)
    w = RN(e+j)            z = RN(h+w)
    f = RN(w−RN(z−h))

The exact maximum of |Z−XY| / (u² |XY|) is

    23616/10609                                   p = 3
    (5−12u+3u²) / ((1+3u−3u²)(1+3u−u²))          p ≥ 4.

For p ≥ 4 take x = y = 1+2u, a = u−3u² and b = u−u². For p = 3 use x = y = 3/2 and a = b = 7/64. These are the unique ordered maximizers up to scaling each pair by a signed power of two. Exchanging the two inputs loses equality at p ≥ 4. The maximum tends to 5, so the earlier uniform bound is sharp.

## Partial Lean proof

Lean 4.19.0 checks these parts for scaled inputs, that is with both high words positive and in [1,2):

- the exact precision-specific upper bound and uniqueness for every p ≥ 6, by [Product.maximum](lean/Maximum.lean)
- the strict bound 5u² for every p ≥ 3 and every normalized pair, with arbitrarily small low words of either sign
- for every p ≥ 4 the pair above attains the stated fraction exactly, and exchanging the two operands gives a strictly smaller error
- for every rational constant below 5 there is a precision and an input that exceeds it, so 5 is the least uniform coefficient
- the p = 3 example attains 23616/10609.

At p = 3, 4, 5 the precision-specific upper bound and uniqueness still rest on finite calculations outside Lean. The hand argument for p ≥ 6 now has a [Lean proof](lean/README.md). The reduction to scaled inputs by signs and powers of two is also a hand argument. [STATUS.md](STATUS.md) goes through the claims one by one.

```sh
sh check.sh
```

builds the [sources](lean) in a temporary directory with Lean 4.19.0 and its bundled library, and prints the axioms used. Set `LEAN` to the absolute path of the executable if it is not on PATH. The paper predates this addition. Its remark that the proof has not been formalized still applies to the exact maximum at the three small precisions.

## Reproduction

Run the following command here with a POSIX shell, a C11 compiler named cc with IEEE binary64 and fma, and Python 3.9 or newer. Keep assertions and nearest-even arithmetic enabled. The check requires no extra packages or network and should take well under five minutes on a laptop.

```sh
sh reproduce.sh
```

- [native.c](native.c) checks all admissible ordered pairs after scaling both high words to [1,2), with lows zero or of magnitude at least u², for 3, 4 and 5 bits. Counts after sign and scaling reduction are 10,000, 270,400 and 6,635,776. All comparisons use scaled integers. At 6 through 8 bits it checks only the region derived in the hand proof.
- [tails.py](tails.py) verifies all arbitrarily small low words omitted from the three small grids by monotone interval bounds. Its 864, 8,289 and 82,179 final boxes all exclude equality.
- [crosscheck.c](crosscheck.c) independently verifies the three small cases using exact binary64 dyadics, rounding via nearbyint, and four equal intervals covering [−u²,u²]. Its 10,816, 278,784 and 6,718,464 boxes give one hit each. Here all endpoints are multiples of 1/U with U = 2^(3p−1). Products in units of 1/U² are below 2³⁰. Multiplication by the largest target numerator, 4,852,736, stays below 2⁵³. Each box has product width at most 2u² since the magnitudes of both inputs are below two. Thus cross differences are at most 10u² by the absolute error budget. Multiplying these differences in integer units by 2^(2p) and the largest denominator, 1,249,923, also stays below 2⁵³.
- [check.py](check.py) uses exact rational arithmetic to reconstruct the maximizing inputs at p = 3 through 200 and compares both binary64 output words with native arithmetic. Running Python alone omits the two C checks. The input rows in hexadecimal order x,a,y,b are the 2017 example followed by the maximizing pair here. Truncated to 18 decimal places, the coefficients are 4.943302319141802896 and 4.999999999999995337. The program also prints the exact fractions and their binary64 conversions.
- To rebuild the paper run `pdflatex paper.tex` twice in a standard TeX Live installation.

## Limits

The proof for p ≥ 6 is analytic. The smaller cases require reproducible finite calculations. For p ≥ 4 the maximizing pair relies on rounding the midpoint 2u + 2u² to 2u at the step computing w. Finite formats must agree with the unbounded model at every step. The result is specific to this order, including one rounded cross product and one fused multiply-add. It does not give a guarantee for a product with a different low-word correction, a final rounding of Z, or underflow or overflow.

## Authorship, review and license

Author dIHlHIb. AI systems were used extensively to produce the proofs, programs and text. An independent AI review re-derived the proofs and checked the programs. Another one compared the Lean statements with the paper, rebuilt the Lean proof and tested stronger statements. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed this work.

[License](LICENSE) covers code under MIT and paper and prose under CC BY 4.0. [Citation metadata](CITATION.cff).
