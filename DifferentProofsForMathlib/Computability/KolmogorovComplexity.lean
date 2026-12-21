/-
Copyright (c) 2026 Seewoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Seewoo Lee
-/
module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Kolmogorov complexity

A *decompressor* is a partial function `D : List Bool →. α` from bit strings, the programs, to
objects. The (plain) Kolmogorov complexity `complexity D x` of `x` with respect to `D` is the
length of a shortest program `p` with `x ∈ D p`, or `⊤` if there is none.

We build a universal decompressor `universal : List Bool →. ℕ` from mathlib's enumeration
`Nat.Partrec.Code` of the partial recursive functions: the program `true ^ e ++ false :: q` runs
the code `ofNat Code e` on the number whose bijective base-2 numeral is `q`. It is partial
recursive (`partrec_universal`), and every partial recursive function raises complexity by at
most a constant (`exists_complexity_universal_le`). This is the form of the invariance theorem
that the applications of Kolmogorov complexity use.

## Main definitions

* `KolmogorovComplexity.ofBits`, `KolmogorovComplexity.toBits`: the bijection between bit strings
  and natural numbers given by bijective base-2 numerals. A string of length `ℓ` corresponds to a
  number `n` with `Nat.log 2 (n + 1) = ℓ`.
* `KolmogorovComplexity.complexity D x`: the Kolmogorov complexity of `x` with respect to `D`.
* `KolmogorovComplexity.universal`: the universal decompressor.

## Main results

* `KolmogorovComplexity.exists_le_complexity`: incompressibility. For every decompressor `D` and
  every `L`, some `x` with `2 ^ L ≤ x < 2 ^ (L + 1)` has `L ≤ complexity D x`.
* `KolmogorovComplexity.partrec_universal`: the universal decompressor is partial recursive.
* `KolmogorovComplexity.exists_complexity_universal_le`: if `f : ℕ →. ℕ` is partial recursive,
  there is a constant `c` with `complexity universal x ≤ Nat.log 2 (y + 1) + c` whenever
  `x ∈ f y`. `Partrec.exists_complexity_universal_le` and
  `Computable.exists_complexity_universal_le` state the same for functions on a `Primcodable`
  type, with `y = encode a`.

Mathlib has no Kolmogorov complexity yet. This file would go to
`Mathlib/Computability/KolmogorovComplexity.lean`.

## References

* M. Li and P. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*.
* U. Schöning and R. Pruim, *Gems of Theoretical Computer Science*, Topics 8 and 9.
-/

@[expose] public section

open Encodable Denumerable Nat.Partrec

namespace KolmogorovComplexity

/-! ### Bit strings as natural numbers -/

/-- The bijective base-2 numeral of a bit string, least significant digit first: `[] ↦ 0` and
`b :: p ↦ 2 * ofBits p + 1 + b`. It sends the strings of length `ℓ` onto the numbers `n` with
`2 ^ ℓ ≤ n + 1 < 2 ^ (ℓ + 1)`. -/
def ofBits (p : List Bool) : ℕ :=
  p.foldr (fun b n ↦ 2 * n + 1 + b.toNat) 0

@[simp] theorem ofBits_nil : ofBits [] = 0 := rfl

@[simp] theorem ofBits_cons (b : Bool) (p : List Bool) :
    ofBits (b :: p) = 2 * ofBits p + 1 + b.toNat := rfl

/-- The bit string whose bijective base-2 numeral is `n`, the inverse of `ofBits`. -/
def toBits : ℕ → List Bool
  | 0 => []
  | n + 1 => n.bodd :: toBits n.div2
decreasing_by rw [Nat.div2_val]; lia

@[simp] theorem toBits_zero : toBits 0 = [] := by rw [toBits]

theorem toBits_succ (n : ℕ) : toBits (n + 1) = n.bodd :: toBits n.div2 := by rw [toBits]

@[simp] theorem ofBits_toBits (n : ℕ) : ofBits (toBits n) = n := by
  induction n using toBits.induct with
  | case1 => rw [toBits_zero, ofBits_nil]
  | case2 n ih =>
    rw [toBits_succ, ofBits_cons, ih]
    have := Nat.bodd_add_div2 n
    lia

@[simp] theorem toBits_ofBits (p : List Bool) : toBits (ofBits p) = p := by
  induction p with
  | nil => rw [ofBits_nil, toBits_zero]
  | cons b p ih =>
    rw [ofBits_cons, add_right_comm, ← Nat.bit_val, toBits_succ, Nat.bodd_bit, Nat.div2_bit, ih]

theorem ofBits_injective : Function.Injective ofBits :=
  Function.LeftInverse.injective toBits_ofBits

theorem length_toBits (n : ℕ) : (toBits n).length = Nat.log 2 (n + 1) := by
  induction n using toBits.induct with
  | case1 => rw [toBits_zero, List.length_nil, zero_add, Nat.log_one_right]
  | case2 n ih =>
    rw [toBits_succ, List.length_cons, ih, Nat.div2_val,
      Nat.log_of_one_lt_of_le (n := n + 1 + 1) one_lt_two (by lia)]
    congr 2
    lia

theorem length_eq_log (p : List Bool) : p.length = Nat.log 2 (ofBits p + 1) := by
  rw [← length_toBits, toBits_ofBits]

theorem ofBits_add_one_lt (p : List Bool) : ofBits p + 1 < 2 ^ (p.length + 1) := by
  rw [length_eq_log]
  exact Nat.lt_pow_succ_log_self one_lt_two _

theorem primrec_ofBits : Primrec ofBits := by
  have h : Primrec₂ fun (_ : List Bool) (bn : Bool × ℕ) ↦ 2 * bn.2 + 1 + bn.1.toNat :=
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_double.comp (Primrec.snd.comp .snd)) (.const 1))
      (Primrec.cond (Primrec.fst.comp .snd) (.const 1) (.const 0))).to₂
  exact (Primrec.list_foldr .id (.const 0) h).of_eq fun _ ↦ rfl

/-! ### Kolmogorov complexity -/

variable {α : Type*}

/-- The Kolmogorov complexity of `x` with respect to the decompressor `D`: the length of a
shortest program `p` with `x ∈ D p`, or `⊤` if there is none. -/
noncomputable def complexity (D : List Bool →. α) (x : α) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : x ∈ D p), (p.length : ℕ∞)

theorem complexity_le {D : List Bool →. α} {x : α} {p : List Bool} (h : x ∈ D p) :
    complexity D x ≤ p.length :=
  iInf₂_le p h

theorem exists_mem_of_complexity_lt {D : List Bool →. α} {x : α} {n : ℕ}
    (h : complexity D x < n) : ∃ p, x ∈ D p ∧ p.length < n := by
  obtain ⟨p, hp⟩ := iInf_lt_iff.1 h
  obtain ⟨hx, hlt⟩ := iInf_lt_iff.1 hp
  exact ⟨p, hx, by exact_mod_cast hlt⟩

/-- **Incompressibility.** There are only `2 ^ L - 1` programs shorter than `L`, and each
describes at most one object, so any `2 ^ L` objects include one of complexity at least `L`. -/
theorem exists_le_complexity_of_le_card (D : List Bool →. α) {s : Finset α} {L : ℕ}
    (hs : 2 ^ L ≤ s.card) : ∃ x ∈ s, (L : ℕ∞) ≤ complexity D x := by
  by_contra! h
  choose! p hp using fun x hx ↦ exists_mem_of_complexity_lt (h x hx)
  have hcard := Finset.card_le_card_of_injOn (fun x ↦ ofBits (p x)) (s := s)
    (t := .range (2 ^ L - 1)) (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_
  · rw [Finset.card_range] at hcard
    have := Nat.one_le_two_pow (n := L)
    lia
  · have h₁ := ofBits_add_one_lt (p x)
    have h₂ := Nat.pow_le_pow_right two_pos (hp x hx).2
    simp only [Finset.coe_range, Set.mem_Iio]
    lia
  · exact Part.mem_unique (hp x hx).1 (ofBits_injective hxy ▸ (hp y hy).1)

/-- **Incompressibility.** Among the `2 ^ L` numbers with `L + 1` binary digits, one has
complexity at least `L`. -/
theorem exists_le_complexity (D : List Bool →. ℕ) (L : ℕ) :
    ∃ x, 2 ^ L ≤ x ∧ x < 2 ^ (L + 1) ∧ (L : ℕ∞) ≤ complexity D x := by
  obtain ⟨x, hx, hK⟩ := exists_le_complexity_of_le_card D (s := .Ico (2 ^ L) (2 ^ (L + 1)))
    (L := L) (by rw [Nat.card_Ico, pow_succ]; lia)
  exact ⟨x, (Finset.mem_Ico.1 hx).1, (Finset.mem_Ico.1 hx).2, hK⟩

/-! ### The universal decompressor -/

/-- The universal decompressor. A program starts with `e` copies of `true` and a `false`, and the
rest `q` is the input: it runs the code `ofNat Code e` on `ofBits q`. -/
def universal (p : List Bool) : Part ℕ :=
  (ofNat Code (p.findIdx (! ·))).eval (ofBits (p.drop (p.findIdx (! ·) + 1)))

theorem universal_replicate_append (e : ℕ) (q : List Bool) :
    universal (.replicate e true ++ false :: q) = (ofNat Code e).eval (ofBits q) := by
  have h : (List.replicate e true ++ false :: q).findIdx (! ·) = e ∧
      (List.replicate e true ++ false :: q).drop (e + 1) = q := by
    induction e with
    | zero => exact ⟨rfl, rfl⟩
    | succ e ih =>
      simp only [List.replicate_succ, List.cons_append, List.findIdx_cons, List.drop_succ_cons]
      exact ⟨by rw [ih.1]; rfl, ih.2⟩
  rw [universal, h.1, h.2]

theorem partrec_universal : Partrec universal := by
  have h : Primrec fun p : List Bool ↦ p.findIdx (! ·) :=
    Primrec.list_findIdx .id (Primrec.not.comp .snd).to₂
  exact Code.eval_part.comp ((Primrec.ofNat Code).comp h).to_comp
    (primrec_ofBits.comp (Primrec.list_drop.comp (Primrec.succ.comp h) .id)).to_comp

/-- **Invariance.** A partial recursive function raises complexity by at most a constant: its
output on `y` has a program of length `Nat.log 2 (y + 1) + c`. -/
theorem exists_complexity_universal_le {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ c : ℕ, ∀ y, ∀ x ∈ f y, complexity universal x ≤ ↑(Nat.log 2 (y + 1) + c) := by
  obtain ⟨code, rfl⟩ := Code.exists_code.1 hf
  refine ⟨encode code + 1, fun y x hx ↦ (complexity_le (p := .replicate (encode code) true ++
    false :: toBits y) ?_).trans ?_⟩
  · rwa [universal_replicate_append, ofNat_encode, ofBits_toBits]
  · simp only [List.length_append, List.length_replicate, List.length_cons, length_toBits]
    exact_mod_cast (by lia)

/-- **Invariance** for a partial recursive function on a `Primcodable` type. -/
theorem _root_.Partrec.exists_complexity_universal_le [Primcodable α] {f : α →. ℕ}
    (hf : Partrec f) :
    ∃ c : ℕ, ∀ a, ∀ x ∈ f a, complexity universal x ≤ ↑(Nat.log 2 (encode a + 1) + c) := by
  obtain ⟨c, hc⟩ := KolmogorovComplexity.exists_complexity_universal_le hf
  refine ⟨c, fun a x hx ↦ hc (encode a) x ?_⟩
  rw [encodek]
  exact Part.mem_bind (Part.mem_coe.2 rfl) (Part.mem_map encode hx)

/-- **Invariance** for a computable function on a `Primcodable` type. -/
theorem _root_.Computable.exists_complexity_universal_le [Primcodable α] {f : α → ℕ}
    (hf : Computable f) :
    ∃ c : ℕ, ∀ a, complexity universal (f a) ≤ ↑(Nat.log 2 (encode a + 1) + c) := by
  obtain ⟨c, hc⟩ := hf.partrec.exists_complexity_universal_le
  exact ⟨c, fun a ↦ hc a (f a) (Part.mem_some _)⟩

end KolmogorovComplexity
