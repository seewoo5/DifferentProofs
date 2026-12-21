import Verso
import VersoManual
import VersoBlueprint
import DifferentProofsBlueprint.ProofColor
import DifferentProofs.IrrationalSqrtTwo.Basic
import DifferentProofs.IrrationalSqrtTwo.CongruentNumber
import DifferentProofs.IrrationalSqrtTwo.Constructive
import DifferentProofs.IrrationalSqrtTwo.Defs
import DifferentProofs.IrrationalSqrtTwo.Descent
import DifferentProofs.IrrationalSqrtTwo.FermatLastTheorem
import DifferentProofs.IrrationalSqrtTwo.Valuation

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option linter.hashCommand false
set_option linter.style.longLine false

#doc (Manual) "Irrationality of √2" =>

:::group "grp:sqrt-two"
Irrationality of square root of 2.
:::

:::definition "def:sqrt-two" (parent := "grp:sqrt-two") (lean := "IrrationalSqrtTwo")
The real number $`\sqrt{2}` is irrational: it is not the image of any rational
number under the canonical embedding $`\mathbb{Q} \hookrightarrow \mathbb{R}`.
:::

:::definition "def:sqrt-two-nat" (parent := "grp:sqrt-two") (lean := "IrrationalSqrtTwoNat")
The natural-number form says that the equation $`p^2 = 2q^2` has no solution in
natural numbers with $`q \neq 0`.
:::

# Reduction to natural numbers
%%%
number := false
%%%

:::theorem "thm:sqrt-two-nat-impl-sqrt-two" (parent := "grp:sqrt-two") (lean := "IrrationalSqrtTwoNat_impl_IrrationalSqrtTwo")
The natural-number statement {uses "def:sqrt-two-nat"}[] implies the real
statement {uses "def:sqrt-two"}[].
:::

:::proof "thm:sqrt-two-nat-impl-sqrt-two"
If $`\sqrt{2}` were the image of a rational $`r`, squaring gives $`r^2 = 2` in
$`\mathbb{Q}`. Writing $`r` as the quotient of its numerator and denominator
and clearing denominators yields $`\mathrm{num}(r)^2 = 2\,\mathrm{den}(r)^2`,
so taking absolute values gives a natural-number solution of $`p^2 = 2q^2`
with $`q = \mathrm{den}(r) \neq 0`.
:::

# Proof by infinite descent

:::theorem "thm:sqrt-two-descent" (parent := "grp:sqrt-two") (lean := "IrrationalSqrtTwo_Descent") (proofColor := "#bae6fd")
$`\sqrt{2}` is irrational.
:::

:::proof "thm:sqrt-two-descent"
Use {uses "thm:sqrt-two-nat-impl-sqrt-two"}[] to reduce to the natural-number form.
Suppose $`p^2 = 2q^2` with $`q > 0`. Then $`p` is even, because the square of an
odd number is odd; write $`p = 2r`. Substituting gives $`q^2 = 2r^2`, a new
solution whose first component $`q` is strictly smaller than $`p`. By strong
induction no solution with $`q \neq 0` exists. The natural-number form depends
only on the axiom `propext`, which its statement already forces.
:::

# Proof by 2-adic valuation

:::theorem "thm:sqrt-two-valuation" (parent := "grp:sqrt-two") (lean := "IrrationalSqrtTwo_Valuation") (proofColor := "#bae6fd")
$`\sqrt{2}` is irrational.
:::

:::proof "thm:sqrt-two-valuation"
Use {uses "thm:sqrt-two-nat-impl-sqrt-two"}[] to reduce to the natural-number form.
Apply the exponent of $`2` in the prime factorization to both sides of
$`p^2 = 2q^2`. The left side has even $`2`-adic valuation $`2v_2(p)`, while
the right side has odd valuation $`1 + 2v_2(q)`, a contradiction.
:::

# Proof by Fermat's Last Theorem for exponent 3

:::theorem "thm:sqrt-two-flt" (parent := "grp:sqrt-two") (lean := "IrrationalSqrtTwo_FermatLastTheorem") (proofColor := "#bae6fd")
$`\sqrt{2}` is irrational.
:::

:::proof "thm:sqrt-two-flt"
This proof establishes the irrationality of $`\sqrt{2}` {uses "def:sqrt-two"}[]
directly, without the natural-number reduction.
One has the identity $`(18+17\sqrt{2})^3 + (18-17\sqrt{2})^3 = 42^3`, due to
Jarvis and Meekin. If $`\sqrt{2}` were a rational $`r`, then $`18+17r`,
$`18-17r`, and $`42` would be nonzero rationals (nonzero because
$`(\pm 18/17)^2 \neq 2`) solving $`x^3 + y^3 = z^3`, contradicting Fermat's
Last Theorem for exponent $`3`. See
[this Math StackExchange answer](https://math.stackexchange.com/a/4438248).
:::

# Proof by congruent numbers

This proof uses Fermat's theorem that $`1` is not a congruent number.

:::definition "def:congruent-number" (parent := "grp:sqrt-two") (lean := "IsCongruentNumber")
A positive rational number $`n` is a *congruent number* if it is the area of a right triangle
with rational sides: there are rational numbers $`a, b, c > 0` with $`a^2 + b^2 = c^2` and
$`\frac{1}{2}ab = n`.
:::

:::theorem "thm:one-not-congruent" (parent := "grp:sqrt-two") (lean := "not_isCongruentNumber_one")
Fermat's theorem: $`1` is not a congruent number {uses "def:congruent-number"}[].
:::

:::proof "thm:one-not-congruent"
This is Theorem 2.1 of Keith Conrad's notes
[The congruent number problem](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf),
proved by Fermat's method of descent. Write the sides of a rational right triangle with area
$`1` as $`a/d`, $`b/d`, $`c/d` with positive integers $`a, b, c, d`, so that $`a^2 + b^2 = c^2`
and $`ab = 2d^2`. The greatest common divisor $`g` of $`a` and $`b` satisfies $`g^2 \mid c^2` and
$`g^2 \mid 2d^2`, hence $`g \mid c` and $`g \mid d`, and dividing by $`g` gives a solution with
$`a` and $`b` coprime.
Then exactly one of $`a` and $`b` is even, say $`a`, and $`a = 2k^2`, $`b = \ell^2` with
$`\ell` odd, so $`c` is odd too. The coprime integers $`(c+b)/2` and $`(c-b)/2` multiply to
$`k^4`, so they are $`r^4` and $`s^4`, and $`\ell^2 = r^4 - s^4 = (r^2+s^2)(r^2-s^2)` with
coprime factors. Hence $`r^2 + s^2 = t^2` and $`r^2 - s^2 = u^2` with $`t` and $`u` odd and
coprime, and $`u^2 \equiv 1 \pmod{4}` forces $`r` to be odd and $`s` to be even. Now
$`a' = (t+u)/2`, $`b' = (t-u)/2`, $`c' = r`, $`d' = s/2` is another solution with $`a'` and
$`b'` coprime, and $`c' = r \le r^4 < r^4 + s^4 = c`. By descent there is no solution.
:::

:::theorem "thm:sqrt-two-congruent-number" (parent := "grp:sqrt-two") (lean := "IrrationalSqrtTwo_CongruentNumber") (proofColor := "#bae6fd")
$`\sqrt{2}` is irrational.
:::

:::proof "thm:sqrt-two-congruent-number"
This proof establishes the irrationality of $`\sqrt{2}` {uses "def:sqrt-two"}[]
directly, without the natural-number reduction.
If $`\sqrt{2}` were rational, then $`\sqrt{2}`, $`\sqrt{2}` and $`2` would be the sides of a
rational right triangle with area $`1`, contradicting {uses "thm:one-not-congruent"}[]. This is
the remark after Theorem 2.1 in Conrad's notes; see also
[this Math StackExchange answer](https://math.stackexchange.com/a/1332960).
:::

# Constructive proof

This proof is constructive: it bounds the distance from $`\sqrt{2}` to every positive rational
from below, and the bound does not use the axiom `Classical.choice`. The statement that
$`\sqrt{2}` is irrational itself does, because the real numbers do, so the bound is proved in an
ordered commutative ring that need not be $`\mathbb{R}`.

:::lemma_ "lem:sqrt-two-constructive-val" (parent := "grp:sqrt-two") (lean := "IrrationalSqrtTwo.Constructive.sq_ne_two_mul_sq")
For positive integers $`a` and $`b`, we have $`a^2 \neq 2b^2`.
:::

:::proof "lem:sqrt-two-constructive-val"
Halving repeatedly, write $`a = 2^k m` and $`b = 2^\ell n` with $`m` and $`n` odd. Then
$`a^2 = 2^{2k} m^2` and $`2b^2 = 2^{2\ell + 1} n^2` with $`m^2` and $`n^2` odd. The exponent in such
a factorization is unique, so the $`2`-adic valuation of $`a^2` is even and that of $`2b^2` is odd.
:::

:::theorem "thm:sqrt-two-nat-constructive" (parent := "grp:sqrt-two") (lean := "IrrationalSqrtTwoNat_Constructive")
The natural-number form {uses "def:sqrt-two-nat"}[] holds, and its proof does not use
`Classical.choice`.
:::

:::proof "thm:sqrt-two-nat-constructive"
Suppose that $`p^2 = 2q^2`. If $`q` is positive, then so is $`p`, and this contradicts
{uses "lem:sqrt-two-constructive-val"}[].
:::

:::theorem "thm:sqrt-two-constructive-apart" (parent := "grp:sqrt-two") (lean := "IrrationalSqrtTwo.Constructive.apart_of_mul_eq, IrrationalSqrtTwo.Constructive.apart_of_sq_eq_two")
Let $`R` be a partially ordered commutative ring in which $`0 < Q` and $`0 < yQ` imply $`0 < y`,
and let $`s \in R` satisfy $`s \geq 0` and $`s^2 = 2`. Let $`a` and $`b` be positive integers, and
let $`x, c \in R` satisfy $`xb = a` and $`3b^2 c = 1`. Then $`c < s - x` or $`c < x - s`. In a
field this says that $`\frac{1}{3b^2} < s - \frac{a}{b}` or $`\frac{1}{3b^2} < \frac{a}{b} - s`.
The proof does not use `Classical.choice`. The form in a field does, because from Lean v4.37
every statement about a field does.
:::

:::proof "thm:sqrt-two-constructive-apart"
Write $`P = s + x`. Since $`xb = a` is positive, so is $`x`, and since $`s` is nonnegative, $`P` is
positive. Since $`s^2 = 2`, we have $`(s - x) \cdot b^2 P = 2b^2 - a^2`, which is a nonzero integer
by {uses "lem:sqrt-two-constructive-val"}[]. Also $`2s < 3`, as $`(3 - 2s)(3 + 2s) = 1`. In each
case below we find $`y`, either $`s - x` or $`x - s`, and a positive $`Q \in R` with
$`(y - c) Q > 0`, so that $`c < y` by the hypothesis on $`R`. We split on whether $`2a \leq 3b`,
which is a question about natural numbers. The order on $`R` is not assumed to be total or
decidable, so the proof cannot compare $`x` with an element of $`R` such as $`3 - s`. If
$`2a \leq 3b`, then $`P < 3`, as $`(3 - P) \cdot 2b = (3 - 2s) b + (3b - 2a)`. Let
$`y = \pm (s - x)`, with the sign of $`2b^2 - a^2`, so that $`y b^2 P = n` for a positive integer
$`n`. Then $`(y - c) \cdot 3b^2 P = 3n - P > 0`. In a field, this is the chain of inequalities
$`y = \frac{n}{b^2 P} \geq \frac{1}{b^2 P} > \frac{1}{3b^2}`. If $`3b < 2a`, then
$`6ab \geq 9b^2 + 2`, so $`(x - s - c) \cdot 6b^2 = 6ab - 6sb^2 - 2 \geq (3 - 2s) \cdot 3b^2 > 0`.
In a field, this is $`x - s > x - \frac{3}{2} \geq \frac{1}{2b} \geq \frac{1}{3b^2}`.
This is the proof in the section "Constructive proof" of
[Wikipedia's article on the square root of 2](https://en.wikipedia.org/wiki/Square_root_of_2#Constructive_proof),
as discussed in [this Math StackExchange question](https://math.stackexchange.com/q/1589603).
:::

:::theorem "thm:sqrt-two-constructive" (parent := "grp:sqrt-two") (lean := "IrrationalSqrtTwo_Constructive") (proofColor := "#bae6fd")
$`\sqrt{2}` is irrational.
:::

:::proof "thm:sqrt-two-constructive"
This proof establishes the irrationality of $`\sqrt{2}` {uses "def:sqrt-two"}[]
directly, without the natural-number reduction.
By {uses "thm:sqrt-two-constructive-apart"}[] with $`R = \mathbb{R}` and $`s = \sqrt{2}`, a positive
rational $`a/b` satisfies $`|\sqrt{2} - a/b| \geq \frac{1}{3b^2} > 0`, so it is not $`\sqrt{2}`.
:::
