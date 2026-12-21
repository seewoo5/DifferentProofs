module

public import DifferentProofs.InfinitudeOfPrimes.Defs
public import DifferentProofsForMathlib.Computability.KolmogorovComplexity
public import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.Linarith

/-!
# The infinitude of primes via Kolmogorov complexity

This file formalizes the proof that there are infinitely many primes that opens Topic 9,
*Lower Bounds via Kolmogorov Complexity*, of U. Schöning and R. Pruim, *Gems of Theoretical
Computer Science* (Springer, 1998), pp. 77–78. The argument is due to G. J. Chaitin (1979).

Suppose `p₁, …, p_k` are all the primes, and choose `n` whose Kolmogorov complexity is at least
its length, `K(n) ≥ log n`. By unique factorization `n = p₁ ^ n₁ ⋯ p_k ^ n_k`, so the exponents
`n₁, …, n_k`, coded as a bit string, describe `n`: a fixed program rebuilds `n` from them. Each
`nᵢ` is at most `log n`, so this description has length `O(log log n)`, which is less than
`log n` once `n` is large. The book leaves this estimate to the reader as Exercise 9.1.

The Kolmogorov complexity `K(n)` is `KolmogorovComplexity.complexity universal n`, from
`DifferentProofsForMathlib.Computability.KolmogorovComplexity`. Its two properties that the proof
uses are proved there: an incompressible `n` exists (`exists_le_complexity`), and a program that
rebuilds `n` from a description `d` gives `K(n) ≤ log₂ (d + 1) + c`
(`Computable.exists_complexity_universal_le`).

## Formalization notes

* The book measures `K(bin(n))`, the complexity of the binary representation of `n`; here
  the universal decompressor outputs natural numbers, and `K(n)` is measured directly.
* "Once `n` is large" is made explicit. With `k` primes and the constant `c` of the program
  that rebuilds `n`, put `j = 2 * k + c + 2` and `L = j * 2 ^ k + c`, and take `n` with `L + 1`
  binary digits and `K(n) ≥ L`. Each exponent is then at most `L ≤ 2 ^ j - 2`, so the
  description has fewer than `j * 2 ^ k` bits, and `K(n) < j * 2 ^ k + c = L`.
* The program that rebuilds `n` is `unfactor ps`, where `ps` lists the primes; it is primitive
  recursive (`primrec_unfactor`), and `unfactor_map_factorization` says that it inverts the
  factorization.
* The exponents are coded by mathlib's `Encodable (List ℕ)`, then written in binary. This code
  has length `O(2 ^ k · log log n)` (`encode_add_two_le`), not the `O(k log log n)` of a careful
  code. Since `k` is fixed, it is still `O(log log n)`, which is all the argument needs.
* The second half of the topic, a weak prime number theorem `π(n) ≥ n / log² n` for infinitely
  many `n`, is not formalized here.
-/

@[expose] public section

open Encodable KolmogorovComplexity

namespace InfinitudeOfPrimes.Kolmogorov

/-- The program of Exercise 9.1. From the exponents `es = [n₁, …, n_k]`, it rebuilds
`p₁ ^ n₁ * ⋯ * p_k ^ n_k`, where `ps = [p₁, …, p_k]`. It runs through `es`, keeping the primes
not used yet and the product so far. -/
def unfactor (ps es : List ℕ) : ℕ :=
  (es.foldl (fun s e ↦ (s.1.tail, s.2 * s.1.headI ^ e)) (ps, 1)).2

/-- The program `unfactor ps` is primitive recursive. -/
theorem primrec_unfactor (ps : List ℕ) : Primrec (unfactor ps) := by
  have hpow : Primrec₂ fun a b : ℕ ↦ a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h : Primrec₂ fun (_ : List ℕ) (se : (List ℕ × ℕ) × ℕ) ↦
      (se.1.1.tail, se.1.2 * se.1.1.headI ^ se.2) :=
    (Primrec.pair (Primrec.list_tail.comp (Primrec.fst.comp (Primrec.fst.comp .snd)))
      (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp .snd))
        (hpow.comp (Primrec.list_headI.comp (Primrec.fst.comp (Primrec.fst.comp .snd)))
          (Primrec.snd.comp .snd)))).to₂
  exact (Primrec.snd.comp (Primrec.list_foldl .id (.const (ps, 1)) h)).of_eq fun _ ↦ rfl

/-- The exponents determine the number: `unfactor ps` rebuilds `∏ p ^ f p` from the exponents
`f p`, for `p` running through `ps`. -/
theorem unfactor_map (ps : List ℕ) (f : ℕ → ℕ) :
    unfactor ps (ps.map f) = (ps.map fun p ↦ p ^ f p).prod := by
  suffices ∀ a, (ps.map f).foldl (fun s e ↦ (s.1.tail, s.2 * s.1.headI ^ e)) (ps, a) =
      ([], a * (ps.map fun p ↦ p ^ f p).prod) by
    rw [unfactor, this, one_mul]
  induction ps with
  | nil => simp only [List.map_nil, List.foldl_nil, List.prod_nil, mul_one, implies_true]
  | cons p ps ih =>
    simp only [List.map_cons, List.foldl_cons, List.tail_cons, List.headI_cons, ih, mul_assoc,
      List.prod_cons, implies_true]

/-- A nonzero `n` is rebuilt from its exponents at the elements of a finite set `s` that contains
its prime factors: the elements of `s` that do not divide `n` have exponent `0`. -/
theorem unfactor_map_factorization {s : Finset ℕ} {n : ℕ} (hn : n ≠ 0)
    (hs : n.primeFactors ⊆ s) : unfactor s.toList (s.toList.map n.factorization) = n := by
  rw [unfactor_map, Finset.prod_map_toList, ← Finsupp.prod_of_support_subset _
    (Nat.support_factorization n ▸ hs) _ fun _ _ ↦ pow_zero _,
    Nat.prod_factorization_pow_eq_self hn]

/-- A list of `k` numbers, each at most `B - 2`, has a code at most `B ^ 2 ^ k - 2`. The code of
`e :: es` is `Nat.pair e (encode es) + 1`, so each entry at most squares the bound. -/
theorem encode_add_two_le {B : ℕ} (hB : 2 ≤ B) {es : List ℕ} (hes : ∀ e ∈ es, e + 2 ≤ B) :
    encode es + 2 ≤ B ^ 2 ^ es.length := by
  induction es with
  | nil => simpa only [encode_list_nil, zero_add, List.length_nil, pow_zero, pow_one] using hB
  | cons e es ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hes
    have hX := ih hes.2
    have hBX : B ≤ B ^ 2 ^ es.length := Nat.le_self_pow (pow_ne_zero _ two_ne_zero) B
    have hpair := Nat.pair_lt_max_add_one_sq e (encode es)
    have hmax : max e (encode es) + 2 ≤ B ^ 2 ^ es.length := by lia
    rw [encode_list_cons, encode_nat, List.length_cons, pow_succ, pow_mul, Nat.succ_eq_add_one]
    generalize max e (encode es) = M at hpair hmax
    generalize B ^ 2 ^ es.length = X at hmax ⊢
    nlinarith [Nat.mul_le_mul hmax hmax]

end InfinitudeOfPrimes.Kolmogorov

open InfinitudeOfPrimes.Kolmogorov in
/-- **The infinitude of primes**, by Kolmogorov complexity. If there were only finitely many
primes, every number would be described by its few, small exponents, but some numbers cannot be
described in fewer bits than their length. -/
theorem InfinitudeOfPrimes_Kolmogorov : InfinitudeOfPrimes := fun hfin ↦ by
  -- `ps` lists the `k` primes, and rebuilding a number from its exponents costs a constant `c`.
  set ps := hfin.toFinset.toList
  obtain ⟨c, hc⟩ := (primrec_unfactor ps).to_comp.exists_complexity_universal_le
  set k := ps.length
  -- Choose `j` with `j * 2 ^ k + c + 2 ≤ 2 ^ j`.
  set j := 2 * k + c + 2 with hj
  have hjk : j * 2 ^ k + c + 2 ≤ 2 ^ j := by
    have h₁ : 2 * (k + c + 2) ≤ 2 ^ (k + c + 2) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 Nat.lt_two_pow_self
    have h₂ : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hj, show 2 * k + c + 2 = k + (k + c + 2) by lia, pow_add]
    nlinarith [Nat.mul_le_mul_left (2 ^ k) h₁, Nat.mul_le_mul_right (c + 2) h₂]
  -- An incompressible `n` with `L + 1` binary digits, where `L = j * 2 ^ k + c`.
  obtain ⟨n, hn, hn', hK⟩ := exists_le_complexity universal (j * 2 ^ k + c)
  have hn0 : n ≠ 0 := (Nat.two_pow_pos _).trans_le hn |>.ne'
  -- The exponents of `n` describe `n`.
  have hrebuild : unfactor ps (ps.map n.factorization) = n :=
    unfactor_map_factorization hn0 fun p hp ↦
      hfin.mem_toFinset.2 (Nat.prime_of_mem_primeFactors hp)
  -- Each exponent is at most `L ≤ 2 ^ j - 2`, since `2 ^ nᵢ ≤ pᵢ ^ nᵢ ≤ n < 2 ^ (L + 1)`.
  have hexp : ∀ p ∈ ps, n.factorization p + 2 ≤ 2 ^ j := by
    intro p hp
    have hp' : p.Prime := hfin.mem_toFinset.1 (Finset.mem_toList.1 hp)
    have h₁ : 2 ^ n.factorization p ≤ n :=
      (Nat.pow_le_pow_left hp'.two_le _).trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p))
    have h₂ := (Nat.pow_lt_pow_iff_right one_lt_two).1 (h₁.trans_lt hn')
    lia
  -- So the description is shorter than `j * 2 ^ k` (Exercise 9.1), contradicting `K(n) ≥ L`.
  have hshort : Nat.log 2 (encode (ps.map n.factorization) + 1) < j * 2 ^ k := by
    have := encode_add_two_le (by lia) (List.forall_mem_map.2 hexp)
    rw [List.length_map, ← pow_mul] at this
    exact Nat.log_lt_of_lt_pow (by lia) (by lia)
  have hlong := hK.trans (hrebuild ▸ hc (ps.map n.factorization))
  norm_cast at hlong
  lia
