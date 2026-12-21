import Verso
import VersoManual
import VersoBlueprint
import DifferentProofsBlueprint.ProofColor
import DifferentProofs.InfinitudeOfPrimes.Basic
import DifferentProofs.InfinitudeOfPrimes.Constructive
import DifferentProofs.InfinitudeOfPrimes.Defs
import DifferentProofs.InfinitudeOfPrimes.Dirichlet
import DifferentProofs.InfinitudeOfPrimes.Erdos
import DifferentProofs.InfinitudeOfPrimes.Euclid
import DifferentProofs.InfinitudeOfPrimes.Euler
import DifferentProofs.InfinitudeOfPrimes.Furstenberg
import DifferentProofs.InfinitudeOfPrimes.Goldbach
import DifferentProofs.InfinitudeOfPrimes.Kolmogorov
import DifferentProofs.InfinitudeOfPrimes.Mersenne
import DifferentProofs.InfinitudeOfPrimes.Saidak
import DifferentProofs.InfinitudeOfPrimes.Wunderlich
import DifferentProofs.InfinitudeOfPrimes.Zeta

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option linter.hashCommand false
set_option linter.style.longLine false

#doc (Manual) "Infinitude of Primes" =>

:::group "grp:inf-primes"
Infinitude of primes.
:::

:::definition "def:inf-primes" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes")
There are infinitely many prime numbers.
:::

:::definition "def:inf-primes-large" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes'")
For any natural number $`n`, there exists a prime number greater than $`n`.
:::

# Two forms of the statement
%%%
number := false
%%%

:::theorem "thm:inf-primes-iff" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_iff_InfinitudeOfPrimes'")
The formulations {uses "def:inf-primes"}[] and {uses "def:inf-primes-large"}[]
are equivalent.
:::

:::proof "thm:inf-primes-iff"
Specialize the general characterization of infinite subsets of a locally finite
linear order to the set of natural primes.
:::

# Euclid's proof

:::theorem "thm:inf-primes-euclid-prod-primes" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_Euclid'") (proofColor := "#fed7aa")
There are infinitely many prime numbers. This proof uses the product of the
finite set of all primes and proves {uses "def:inf-primes"}[].
:::

:::proof "thm:inf-primes-euclid-prod-primes"
If the set of primes were finite, a prime divisor of one plus their product
would already lie in the set, and therefore divide both the product and the
product plus one.
:::

# Euclid's proof with factorials

A variant of Euclid's proof uses $`n! + 1` instead of the product of all primes.

:::theorem "thm:inf-primes-euclid-factorial" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_Euclid") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-euclid-factorial"
If all primes were bounded by $`n`, a prime divisor of $`n! + 1` would both
divide $`n!` and divide $`n! + 1`, hence divide $`1`, impossible; so the primes
are infinite {uses "def:inf-primes"}[].
:::

# Constructive proof with factorials

Another variant of Euclid's proof also uses $`n! + 1`, and depends only on the axiom `propext`, which the statement
already forces.

:::lemma_ "lem:inf-primes-constructive-gt" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Constructive.exists_prime_gt")
For any natural number $`n`, there exists a prime number greater than $`n`, as in
{uses "def:inf-primes-large"}[].
:::

:::proof "lem:inf-primes-constructive-gt"
Every $`m \geq 2` has a prime factor: search the numbers below $`m` for a divisor other than $`1`.
If there is none, then $`m` is prime, and otherwise we use strong induction on that divisor. A prime
factor $`p` of $`n! + 1` is greater than $`n`, since otherwise $`p` would divide $`n!`, and hence
$`1`.
:::

:::theorem "thm:inf-primes-constructive" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_Constructive") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-constructive"
A finite set of natural numbers is bounded, by way of its equivalence with some
$`\{0, \dots, n - 1\}`, so by {uses "lem:inf-primes-constructive-gt"}[] the set of primes is not
finite {uses "def:inf-primes"}[].
:::

# Goldbach's proof

This proof is by Goldbach, using Fermat numbers $`F_n = 2^{2^n} + 1` and their pairwise coprimality.

:::definition "def:fermat-number" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Goldbach.Fermat")
The $`n`-th Fermat number is $`F_n = 2^{2^n} + 1`.
:::

:::lemma_ "lem:fermat-ge-two" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Goldbach.Fermat_gt_two")
For all natural numbers $`n`, the Fermat number $`F_n` is at least $`2`.
This is about {uses "def:fermat-number"}[].
:::

:::proof "lem:fermat-ge-two"
Since $`2^{2^n} \ge 1`, adding one gives $`F_n \ge 2`.
:::

:::lemma_ "lem:fermat-odd" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Goldbach.Fermat_odd")
Every Fermat number is odd. This is about {uses "def:fermat-number"}[].
:::

:::proof "lem:fermat-odd"
The exponent $`2^n` is positive, so $`2^{2^n}` is even and
$`2^{2^n}+1` is odd.
:::

:::lemma_ "lem:fermat-recurrence" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Goldbach.Fermat_recurrence")
For all $`n`, the Fermat numbers satisfy
$`F_{n+1} = \prod_{k=0}^{n} F_k + 2`. This uses
{uses "def:fermat-number"}[].
:::

:::proof "lem:fermat-recurrence"
Inductively prove that $`\prod_{k<n} F_k = F_n - 2`, then rewrite the next
product using the difference-of-squares identity.
:::

:::lemma_ "lem:fermat-coprime" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Goldbach.Fermat_coprime")
For all $`n`, $`F_{n+1}` is coprime to $`\prod_{k=0}^{n} F_k`.
This depends on {uses "lem:fermat-recurrence"}[] and {uses "lem:fermat-odd"}[].
:::

:::proof "lem:fermat-coprime"
The recurrence writes $`F_{n+1}` as the product plus $`2`. The product is odd,
so the only possible common divisor with $`2` is $`1`.
:::

:::lemma_ "lem:fermat-pairwise-coprime" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Goldbach.Fermat_pairwise_coprime")
Distinct Fermat numbers are coprime. This follows from
{uses "lem:fermat-coprime"}[].
:::

:::proof "lem:fermat-pairwise-coprime"
For $`m<n`, the number $`F_m` divides the product of the earlier Fermat
numbers, which is coprime to $`F_n`.
:::

:::theorem "thm:inf-primes-goldbach" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_Goldbach") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-goldbach"
Each Fermat number has a prime divisor. Pairwise coprimality
{uses "lem:fermat-pairwise-coprime"}[] makes the chosen prime divisors pairwise
distinct, producing infinitely many primes.
:::

# Euler's proof

This proof is by Euler, using the divergence of the harmonic series and the Euler product formula.

:::theorem "thm:harmonic-unbounded" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Euler.harmonic_unbounded")
The harmonic series is unbounded.
:::

:::proof "thm:harmonic-unbounded"
Use the inequality $`\log(n+1) \le H_n` and the fact that the logarithm is
unbounded.
:::

:::theorem "thm:euler-prod-ge-harmonic" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Euler.prod_prime_div_prime_sub_one_ge_harmonic")
The finite Euler product over primes at most $`n` is at least the $`n`-th
harmonic number.
:::

:::proof "thm:euler-prod-ge-harmonic"
Expand each factor $`p/(p-1)` as a finite geometric sum. The resulting product
contains terms corresponding to reciprocals of positive integers up to $`n`.
:::

:::theorem "thm:inf-primes-euler" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_Euler") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-euler"
If there were only finitely many primes, the Euler product over all of them
would be fixed. But the product over primes below a sufficiently large bound
{uses "thm:euler-prod-ge-harmonic"}[] dominates arbitrarily large harmonic sums
{uses "thm:harmonic-unbounded"}[], a contradiction.
:::

# Saidak's proof

This proof is by Saidak, using the sequence $`a_0 = 2` and $`a_{n+1} = a_n(a_n+1)`.

:::definition "def:saidak-sequence" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Saidak.a")
Saidak's sequence is defined by $`a_0 = 2` and
$`a_{n+1} = a_n(a_n+1)`.
:::

:::lemma_ "lem:saidak-ge-two" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Saidak.a_ge_two")
Every term of Saidak's sequence is at least $`2`. This is about
{uses "def:saidak-sequence"}[].
:::

:::proof "lem:saidak-ge-two"
The base case is $`2`; the inductive step multiplies two positive factors and
stays at least $`2`.
:::

:::lemma_ "lem:saidak-primeFactors-card" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Saidak.a_primeFactors_card_ge")
For every $`n`, the term $`a_n` has at least $`n+1` distinct prime divisors.
This uses {uses "def:saidak-sequence"}[] and {uses "lem:saidak-ge-two"}[].
:::

:::proof "lem:saidak-primeFactors-card"
Consecutive numbers $`a_n` and $`a_n+1` are coprime, so the prime factors of
$`a_{n+1}` split as a disjoint union of the prime factors of the two factors.
:::

:::theorem "thm:inf-primes-saidak" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_Saidak") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-saidak"
If only finitely many primes existed, the number of prime factors of any
$`a_n` would be bounded by that finite set, contradicting the previous lemma
{uses "lem:saidak-primeFactors-card"}[] for large $`n`.
:::

# Wunderlich's proof

This proof is by Wunderlich, using Fibonacci numbers, their coprimality, and the fact that $`F_{37}` has three distinct prime factors.

:::lemma_ "lem:fib-37-factorization" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Wunderlich.fib_37")
The Fibonacci number $`F_{37}` factors as $`73 \cdot 149 \cdot 2221`.
:::

:::proof "lem:fib-37-factorization"
This is a direct computation.
:::

:::lemma_ "lem:fib-prime-ge-two" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Wunderlich.fib_prime_ge_two")
For any odd prime $`p`, the Fibonacci number $`F_p` is at least $`2`.
:::

:::proof "lem:fib-prime-ge-two"
An odd prime is at least $`3`, and the Fibonacci sequence is monotone, so
$`F_p \ge F_3 = 2`.
:::

:::lemma_ "lem:fib-coprime-distinct-primes" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Wunderlich.fib_coprime_of_distinct_primes")
If $`p` and $`q` are distinct primes, then $`F_p` and $`F_q` are coprime.
:::

:::proof "lem:fib-coprime-distinct-primes"
Distinct primes are coprime, and
$`\gcd(F_m,F_n) = F_{\gcd(m,n)}` reduces the result to $`F_1=1`.
:::

:::theorem "thm:inf-primes-wunderlich" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_Wunderlich") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-wunderlich"
Assuming finitely many primes, look at Fibonacci numbers indexed by odd primes,
each at least $`2` {uses "lem:fib-prime-ge-two"}[]. They are pairwise coprime
{uses "lem:fib-coprime-distinct-primes"}[], but $`F_{37}` already has three
distinct prime factors {uses "lem:fib-37-factorization"}[], contradicting the
finite counting bound.
:::

# Proof by Mersenne numbers

This proof uses Mersenne numbers: a prime divisor of $`2^p - 1` is larger than $`p`.

:::lemma_ "lem:prime-dvd-mersenne" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Mersenne.lt_of_prime_dvd_mersenne")
If $`q` is prime and divides $`2^p - 1` for a prime $`p`, then $`p < q`.
:::

:::proof "lem:prime-dvd-mersenne"
The number $`2^p - 1` is odd, so $`q` is odd and $`2` is invertible modulo
$`q`. From the divisibility, $`2^p = 1` in $`\mathbb{Z}/q\mathbb{Z}`, and since
$`2 \ne 1`, the order of $`2` is $`p`. Lagrange's theorem in the multiplicative
group of $`\mathbb{Z}/q\mathbb{Z}` then gives $`p \mid q - 1`, hence $`p < q`.
:::

:::theorem "thm:inf-primes-mersenne" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_Mersenne") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-mersenne"
Assume that $`p` is the largest prime. The Mersenne number $`2^p - 1` is greater
than $`1`, so it has a prime divisor $`q`. By
{uses "lem:prime-dvd-mersenne"}[], $`p < q`, contradicting the maximality of
$`p`.
:::

# Proof by primes congruent to 1 modulo 4

This proof shows a stronger result: there are infinitely many primes congruent to $`1` modulo $`4`.

:::theorem "thm:inf-primes-cong-one-four" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_cong_one_four")
There are infinitely many primes congruent to $`1` modulo $`4`.
:::

:::proof "thm:inf-primes-cong-one-four"
Assume that there are only finitely many such primes.
Let $`P` be the product of all such primes and consider $`N = 4P^2 + 1`.
If we choose a prime factor $`q` of $`N`, then $`(2P)^2 \equiv -1 \pmod{q}`. Hence $`-1` is a square modulo $`q`, so $`q \equiv 1 \pmod{4}`, which contradicts
the assumption that $`P` is the product of all such primes.
:::

:::theorem "thm:inf-primes-from-one-four" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_from_one_four") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-from-one-four"
This follows from {uses "thm:inf-primes-cong-one-four"}[].
:::

# Proof by primes congruent to 3 modulo 4

This proof shows a stronger result: there are infinitely many primes congruent to $`3` modulo $`4`.

:::lemma_ "lem:nat-three-mod-four-div-of-prime-three-mod-four" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Dirichlet.nat_three_mod_four_div_of_prime_three_mod_four")
If a natural number is congruent to $`3` modulo $`4`, then it has a prime factor that is congruent to $`3` modulo $`4`.
:::

:::proof "lem:nat-three-mod-four-div-of-prime-three-mod-four"
If every prime factor of $`n` were congruent to $`1` modulo $`4`, then $`n` would be congruent to $`1` modulo $`4`, contradicting the assumption.
:::

:::theorem "thm:inf-primes-cong-three-four" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_cong_three_four")
There are infinitely many primes congruent to $`3` modulo $`4`.
:::

:::proof "thm:inf-primes-cong-three-four"
Assume that there are only finitely many such primes.
Let $`P` be the product of all such primes and consider $`N = 4P - 1`.
Since $`N \equiv 3 \pmod{4}`, it has a prime factor $`q` with $`q \equiv 3 \pmod{4}`
{uses "lem:nat-three-mod-four-div-of-prime-three-mod-four"}[], which contradicts the assumption that $`P` is the product of all such primes.
:::

:::theorem "thm:inf-primes-from-three-four" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_from_three_four") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-from-three-four"
This follows from {uses "thm:inf-primes-cong-three-four"}[].
:::

# Proof by the irrationality of π²

This proof combines the Euler product for $`\zeta(2)` with the irrationality of $`\pi^2`.

:::theorem "thm:irrational-pi-sq" (parent := "grp:inf-primes") (lean := "irrational_pi_sq")
Niven's theorem: $`\pi^2` is irrational.
:::

:::proof "thm:irrational-pi-sq"
Set $`I_n = \int_0^1 (x-x^2)^n \sin(\pi x)\,dx`. Since $`(x-x^2)^n` vanishes at both endpoints,
integrating by parts twice gives
$`\pi^2 I_{n+2} = 2(n+2)(2n+3) I_{n+1} - (n+2)(n+1) I_n`.
Suppose $`\pi^2 = a/b` with $`a`, $`b` integers and $`b > 0`. The recursion then shows that the
integers defined by $`A_0 = 2`, $`A_1 = 4b` and $`A_{n+2} = 2(2n+3) b A_{n+1} - ab A_n` satisfy
$`A_n \cdot n! = b^n \pi^{2n+1} I_n`. This is Niven's assertion that
$`\pi \int_0^1 a^n x^n (1-x)^n \sin(\pi x)/n!\,dx` is an integer, which he reads off from the
auxiliary function $`g = b^n \sum_k (-1)^k \pi^{2n-2k} f^{(2k)}` for $`f(x) = x^n(1-x)^n/n!`;
the telescoping property of $`g` is exactly the recursion above.
The integrand of $`I_n` is positive on $`(0,1)`, so each $`A_n` is a positive integer and
$`A_n \ge 1`. But $`0 \le x - x^2 \le 1/4` and $`\sin(\pi x) \le 1` on $`[0,1]` give
$`I_n \le 4^{-n}`, hence $`A_n \le \pi (a/4)^n / n!`, which tends to $`0`. Contradiction.
:::

:::theorem "thm:inf-primes-zeta" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_Zeta") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-zeta"
If there were only finitely many primes, the partial Euler products
$`\prod_{p < n} (1 - p^{-2})^{-1}` would be constant for large $`n`, so Euler's product formula
$`\zeta(2) = \prod_p (1 - p^{-2})^{-1}` would exhibit $`\zeta(2)` as a finite product of
rational numbers, hence as a rational number. But $`\zeta(2) = \pi^2/6` and $`\pi^2` is
irrational {uses "thm:irrational-pi-sq"}[], a contradiction.
:::

# Erdős's proof

This proof is by Erdős, who counts the integers up to $`n` by writing each of them as a
square times a squarefree number.

:::lemma_ "lem:erdos-counting-bound" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Erdos.le_two_pow_primeCounting_mul_sqrt")
For every natural number $`n`, we have $`n \le 2^{\pi(n)} \lfloor \sqrt{n} \rfloor`, where
$`\pi(n)` is the number of primes at most $`n`.
:::

:::proof "lem:erdos-counting-bound"
Every integer $`m` with $`1 \le m \le n` is $`b^2 a` with $`a` squarefree and $`b \ge 1`. Being
squarefree, $`a` is the product of the primes in a set $`s` of primes at most $`n`, and
$`b^2 \le m \le n` gives $`b \le \lfloor \sqrt{n} \rfloor`. So each of the $`n` integers in
$`[1, n]` is $`b^2 \prod_{p \in s} p` for one of the $`2^{\pi(n)}` sets $`s` and one of the
$`\lfloor \sqrt{n} \rfloor` values of $`b`.
:::

:::lemma_ "lem:erdos-log-bound" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Erdos.le_four_pow_primeCounting")
For every natural number $`n`, we have $`n \le 4^{\pi(n)}`, that is,
$`\pi(n) \ge \log_2(n) / 2`.
:::

:::proof "lem:erdos-log-bound"
Squaring the counting bound {uses "lem:erdos-counting-bound"}[] and using
$`\lfloor \sqrt{n} \rfloor^2 \le n` gives
$`n^2 \le 4^{\pi(n)} \lfloor \sqrt{n} \rfloor^2 \le 4^{\pi(n)} n`; divide by $`n`.
:::

:::theorem "thm:inf-primes-erdos" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_Erdos") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-erdos"
The lower bound $`\pi(n) \ge \log_2(n) / 2` {uses "lem:erdos-log-bound"}[] is unbounded in $`n`.
If there were only $`k` primes, then $`\pi(n) \le k` for every $`n`, and $`n = 4^k + 1` would
contradict $`n \le 4^{\pi(n)}`.
:::

# Chaitin's proof by Kolmogorov complexity

This proof, an argument of Chaitin presented in Topic 9 of Schöning and Pruim's Gems of
Theoretical Computer Science, uses Kolmogorov complexity: if there were only finitely many primes,
every number would have a description much shorter than its length.

:::definition "def:kolmogorov-complexity" (parent := "grp:inf-primes") (lean := "KolmogorovComplexity.complexity")
For a partial function $`D` from bit strings to a set $`X`, the Kolmogorov complexity $`K_D(x)` of
$`x \in X` is the length of a shortest bit string $`p` with $`D(p) = x`, and $`\infty` if there is
none.
:::

:::lemma_ "lem:kolmogorov-incompressible" (parent := "grp:inf-primes") (lean := "KolmogorovComplexity.exists_le_complexity")
For every partial function $`D` from bit strings to natural numbers and every $`L`, some $`n` with
$`2^L \le n < 2^{L+1}` has $`K_D(n) \ge L` {uses "def:kolmogorov-complexity"}[].
:::

:::proof "lem:kolmogorov-incompressible"
There are only $`2^L - 1` bit strings of length less than $`L`, so $`D` sends them to at most
$`2^L - 1` numbers, while the interval contains $`2^L` numbers.
:::

:::definition "def:kolmogorov-universal" (parent := "grp:inf-primes") (lean := "KolmogorovComplexity.universal")
The universal decompressor $`U` reads a program $`1^e 0 q` by running the $`e`-th partial
recursive function, in a fixed enumeration, on the number that $`q` represents in bijective base
$`2`.
:::

:::lemma_ "lem:kolmogorov-universal-partrec" (parent := "grp:inf-primes") (lean := "KolmogorovComplexity.partrec_universal")
The universal decompressor {uses "def:kolmogorov-universal"}[] is partial recursive.
:::

:::proof "lem:kolmogorov-universal-partrec"
Splitting a program at its first $`0` and decoding both parts is primitive recursive, and running
the $`e`-th partial recursive function on an input is partial recursive in $`e` and the input.
:::

:::lemma_ "lem:kolmogorov-invariance" (parent := "grp:inf-primes") (lean := "Computable.exists_complexity_universal_le")
For every computable function $`f` to the natural numbers, there is a constant $`c` with
$`K_U(f(a)) \le \lfloor \log_2(\#a + 1) \rfloor + c` for all $`a`, where $`\#a` is the natural
number that codes $`a` {uses "def:kolmogorov-complexity"}[].
:::

:::proof "lem:kolmogorov-invariance"
Let $`e` be an index of $`f`, read as a function of $`\#a`. The program $`1^e 0 q`, where $`q`
represents $`\#a` in bijective base $`2`, has length $`e + 1 + \lfloor \log_2(\#a + 1) \rfloor`,
and $`U` sends it to $`f(a)` {uses "def:kolmogorov-universal"}[].
:::

:::definition "def:kolmogorov-unfactor" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Kolmogorov.unfactor")
For a list of primes $`p_1, \dots, p_k`, the function $`\mathrm{unfactor}` sends a list of
exponents $`n_1, \dots, n_k` to $`p_1^{n_1} \cdots p_k^{n_k}`.
:::

:::lemma_ "lem:kolmogorov-unfactor-primrec" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Kolmogorov.primrec_unfactor")
The function {uses "def:kolmogorov-unfactor"}[] is primitive recursive.
:::

:::proof "lem:kolmogorov-unfactor-primrec"
It is a fold over the list of exponents, whose step multiplies the product so far by the next prime
to the next exponent.
:::

:::lemma_ "lem:kolmogorov-unfactor-map" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Kolmogorov.unfactor_map")
For every function $`f`, the function {uses "def:kolmogorov-unfactor"}[] sends the exponents
$`f(p_1), \dots, f(p_k)` to $`p_1^{f(p_1)} \cdots p_k^{f(p_k)}`.
:::

:::proof "lem:kolmogorov-unfactor-map"
Induction on the list of primes.
:::

:::lemma_ "lem:kolmogorov-unfactor-factorization" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Kolmogorov.unfactor_map_factorization")
Let $`n \ne 0`, and let $`p_1, \dots, p_k` be distinct numbers among which are all the prime
factors of $`n`. If $`n_i` is the exponent of $`p_i` in $`n`, then
{uses "def:kolmogorov-unfactor"}[] sends $`n_1, \dots, n_k` to $`n`.
:::

:::proof "lem:kolmogorov-unfactor-factorization"
By {uses "lem:kolmogorov-unfactor-map"}[], the result is $`p_1^{n_1} \cdots p_k^{n_k}`. This is
the prime factorization of $`n`, with an extra factor $`p_i^0 = 1` for each $`p_i` that does not
divide $`n`.
:::

:::lemma_ "lem:kolmogorov-encode-bound" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Kolmogorov.encode_add_two_le")
If $`B \ge 2` and $`n_1, \dots, n_k \le B - 2`, then the code of the list $`[n_1, \dots, n_k]` is at
most $`B^{2^k} - 2`.
:::

:::proof "lem:kolmogorov-encode-bound"
The code of the list with head $`n` and tail $`l` is $`\langle n, \#l \rangle + 1`, where the pairing
function satisfies $`\langle a, b \rangle < (\max(a, b) + 1)^2`. We induct on $`k`: with
$`X = B^{2^k}`, if $`n \le B - 2 \le X - 2` and $`\#l \le X - 2`, then the code is at most
$`(X - 1)^2 \le X^2 - 2`.
:::

:::theorem "thm:inf-primes-kolmogorov" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_Kolmogorov") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-kolmogorov"
Suppose that $`p_1, \dots, p_k` are all the primes. Rebuilding a number from its exponents is
computable {uses "lem:kolmogorov-unfactor-primrec"}[], so there is a constant $`c` with
$`K_U(\mathrm{unfactor}(l)) \le \lfloor \log_2(\#l + 1) \rfloor + c` for every list $`l` of exponents
{uses "lem:kolmogorov-invariance"}[]. Let $`j = 2k + c + 2`. Then
$`2^j = 2^k \cdot 2^{k + c + 2} \ge 2^k \cdot 2(k + c + 2) = j 2^k + (c + 2) 2^k`, so
$`L = j 2^k + c` satisfies $`L + 2 \le 2^j`. Take $`n` with $`2^L \le n < 2^{L+1}` and
$`K_U(n) \ge L` {uses "lem:kolmogorov-incompressible"}[]. Since the $`p_i` are all the primes,
$`n = \mathrm{unfactor}(l)` for the list $`l` of the exponents $`n_i` of $`p_i` in $`n`
{uses "lem:kolmogorov-unfactor-factorization"}[]. Each exponent satisfies
$`2^{n_i} \le p_i^{n_i} \le n < 2^{L+1}`, so $`n_i \le L \le 2^j - 2`, and therefore
$`\#l + 2 \le 2^{j 2^k}` {uses "lem:kolmogorov-encode-bound"}[]. Then
$`\lfloor \log_2(\#l + 1) \rfloor < j 2^k`, so $`K_U(n) < j 2^k + c = L`, a contradiction.
:::

# Furstenberg's topological proof

This proof is by Furstenberg, who puts a topology on the integers in which arithmetic
progressions are both open and closed.

:::definition "def:furstenberg-topology" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Furstenberg.furstenbergTopology")
Call a set $`U \subseteq \mathbb{Z}` open if for every $`a \in U` there is $`m \ne 0` with
$`a + m\mathbb{Z} \subseteq U`. These sets form a topology on $`\mathbb{Z}`: the whole of
$`\mathbb{Z}` is open, a union of open sets is open, and for open $`U, V` and $`a \in U \cap V`
with $`a + m\mathbb{Z} \subseteq U` and $`a + m'\mathbb{Z} \subseteq V`, we have
$`a + mm'\mathbb{Z} \subseteq U \cap V`.
:::

:::definition "def:furstenberg-progression" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Furstenberg.arithmeticProgression")
For integers $`a` and $`m`, let $`S(a, m) = a + m\mathbb{Z} = \{a + mn : n \in \mathbb{Z}\}`.
:::

:::lemma_ "lem:furstenberg-open-infinite" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Furstenberg.infinite_of_nonempty_of_isOpen")
Every nonempty open set in {uses "def:furstenberg-topology"}[] is infinite.
:::

:::proof "lem:furstenberg-open-infinite"
A nonempty open set contains some $`a`, hence a progression $`a + m\mathbb{Z}` with $`m \ne 0`,
and $`n \mapsto a + mn` is injective.
:::

:::lemma_ "lem:furstenberg-progression-open" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Furstenberg.arithmeticProgression_isOpen")
For $`m \ne 0`, the progression {uses "def:furstenberg-progression"}[] $`S(a, m)` is open in
{uses "def:furstenberg-topology"}[].
:::

:::proof "lem:furstenberg-progression-open"
If $`x = a + mk`, then $`x + m\mathbb{Z} = S(a, m)`.
:::

:::lemma_ "lem:furstenberg-progression-closed" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Furstenberg.arithmeticProgression_isClosed")
For $`m \ne 0`, the progression {uses "def:furstenberg-progression"}[] $`S(a, m)` is closed in
{uses "def:furstenberg-topology"}[].
:::

:::proof "lem:furstenberg-progression-closed"
Its complement is the union of the other residue classes modulo $`m`, which are open as in
{uses "lem:furstenberg-progression-open"}[]. Concretely, if $`x \notin S(a, m)`, then
$`x + m\mathbb{Z}` misses $`S(a, m)`: from $`x + mn = a + mk` we would get
$`x = a + m(k - n)`.
:::

:::lemma_ "lem:furstenberg-cover" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes.Furstenberg.compl_neg_one_one_eq_iUnion")
We have $`\mathbb{Z} \setminus \{-1, 1\} = \bigcup_{p \text{ prime}} S(0, p)`, with
{uses "def:furstenberg-progression"}[].
:::

:::proof "lem:furstenberg-cover"
An integer $`x \ne \pm 1` has $`|x| \ne 1`, so $`|x|` has a prime divisor $`p`, and
$`x \in S(0, p)`. Conversely, a prime $`p` does not divide $`\pm 1`.
:::

:::theorem "thm:inf-primes-furstenberg" (parent := "grp:inf-primes") (lean := "InfinitudeOfPrimes_Furstenberg") (proofColor := "#fed7aa")
There are infinitely many prime numbers.
:::

:::proof "thm:inf-primes-furstenberg"
Suppose there were only finitely many primes. Each $`S(0, p)` is closed
{uses "lem:furstenberg-progression-closed"}[], so the finite union
$`\bigcup_{p} S(0, p) = \mathbb{Z} \setminus \{-1, 1\}` is closed
{uses "lem:furstenberg-cover"}[]. Then $`\{-1, 1\}` is open, nonempty and finite, which
contradicts {uses "lem:furstenberg-open-infinite"}[].
:::
