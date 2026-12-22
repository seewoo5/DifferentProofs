module

public import DifferentProofs.ModularGroup.Basic
import Mathlib.Tactic.Positivity

/-!
# The modular group is a free product by positivity

We prove that `PSL(2, ℤ) = SL(2, ℤ) / {±I}` is isomorphic to the free product `C₂ ∗ C₃`,
adapting the second proof in B. Sury's
[Free groups - basics](https://www.isibang.ac.in/~sury/aisiit.pdf#page=20)
(AIS, IIT Bombay, May 2010, pp. 19–20).

Let `S = !![0, -1; 1, 0]` and `T = !![1, 1; 0, 1]`. Write `B` and `C` for the images of
`S` and `T S` in `PSL(2, ℤ)`. Since `S² = (T S)³ = -I`, we have `B² = C³ = 1`. Thus sending
the generators of `C₂` and `C₃` to `B` and `C` defines a homomorphism `C₂ ∗ C₃ → PSL(2, ℤ)`.
It is surjective because `S` and `T` generate `SL(2, ℤ)` and their images are `B` and `C B`
(`lift_toPSL_surjective` in `Basic.lean`).

## Turning a reduced word into a product of shears

For injectivity we must show that every nonempty reduced word has nontrivial image.
Write its letters as `B`, `C` and `C⁻¹`. Since the factors alternate, each occurrence of
`C` or `C⁻¹` is followed by `B` unless it is the last letter. This suggests grouping
the letters into pairs. Sury uses the order-three generator represented by `S T`. With
our choice `T S`, each pair is represented by a shear in `SL(2, ℤ)`.

* `C B` is represented by `T = !![1, 1; 0, 1]`, since `(T S) S = -T`.
* `C⁻¹ B` is represented by `(T S)⁻¹ S = !![1, 0; 1, 1]`.

To deal with unpaired letters, prepend `B` if the word starts with `B`, and append `B`
if it ends with `C` or `C⁻¹`. Prepending cancels the initial `B` and appending completes a pair.
For example, the word `w = B C B C⁻¹` needs both adjustments, giving
`B w B = (B B) (C B) (C⁻¹ B) = (C B) (C⁻¹ B)`.

This adjustment respects the induction on nonempty reduced words in `word_positive`.
When two words are joined, a boundary of the form `C^{±1} | B` inserts two copies of
`B` if we adjust the two words separately. They cancel by `B² = 1`. At a boundary
`B | C^{±1}` neither word inserts a letter at the join. In both cases we can multiply
the representatives obtained by induction to represent the adjusted whole word.

## Why the original word cannot represent the identity

Both shears have nonnegative entries and positive diagonal. These properties persist
under multiplication, as does a positive entry in either off-diagonal position.
For example, the upper-right entry of `M N` is `M₀₀ N₀₁ + M₀₁ N₁₁`, which is positive
if either `N₀₁` or `M₀₁` is positive. Thus even the single letter `B`, which adjusts to
`I`, gives a positive diagonal. If either endpoint is `C` or `C⁻¹`, we also have at least
one shear and hence a positive off-diagonal entry (`Positive.mul`).

Now suppose the original word represents the identity. There are two cases (`word_ne_one`).

* If the endpoints come from different factors, we insert zero or two copies of `B`.
  The adjusted word still represents the identity, so its matrix is `±I`. But one endpoint
  comes from `C₃`, so a positive off-diagonal entry rules this out.
* If the endpoints come from the same factor, we insert exactly one `B`. The adjusted
  word then represents `B`, so its matrix is `±S`, whose diagonal is zero. This contradicts
  positivity of the diagonal.

Only the empty reduced word can therefore lie in the kernel, proving injectivity.
-/

@[expose] public section

open Matrix SpecialLinearGroup Monoid.CoprodI
open scoped MatrixGroups Monoid.Coprod

namespace ModularGroup.Positivity

/-- A nonnegative matrix with positive diagonal, with a positive off-diagonal entry
whenever either endpoint lies in the order-three factor. -/
def Positive (i j : Bool) (M : SL(2, ℤ)) : Prop :=
  0 < M 0 0 ∧ 0 ≤ M 0 1 ∧ 0 ≤ M 1 0 ∧ 0 < M 1 1 ∧
    (i = true ∨ j = true → 0 < M 0 1 ∨ 0 < M 1 0)

lemma Positive.mul {i j k l : Bool} {M N : SL(2, ℤ)}
    (hM : Positive i j M) (hN : Positive k l N) : Positive i l (M * N) := by
  obtain ⟨ha, hb, hc, hd, h⟩ := hM
  obtain ⟨he, hf, hg, hh, h'⟩ := hN
  simp only [Positive, coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨by positivity, by positivity, by positivity, by positivity, ?_⟩
  rintro (hi | hl)
  · rcases h (.inl hi) with hb' | hc'
    · left; positivity
    · right; positivity
  · rcases h' (.inr hl) with hf' | hg'
    · left; positivity
    · right; positivity

lemma B_mul_B : B * B = 1 := by rw [← sq, B_sq]

/-- Padding the ends of a reduced word gives a product of nonnegative shears. -/
lemma word_positive {i j} (w : NeWord Cyc i j) :
    ∃ M : SL(2, ℤ), Positive i j M ∧
      (if i then 1 else B) * lift toPSL w.prod * (if j then B else 1) = ↑M := by
  induction w with
  | @singleton i x hx =>
    cases i
    · obtain rfl : x = .ofAdd 1 := by revert x; decide
      exact ⟨1, by unfold Positive; decide, by simp; rw [toPSL_false_one, B_mul_B]⟩
    · obtain rfl | rfl : x = .ofAdd 1 ∨ x = .ofAdd 2 := by revert x; decide
      · exact ⟨T, by unfold Positive; decide, by simp; rw [toPSL_true_one, C_mul_B]⟩
      · refine ⟨(T * S)⁻¹ * S, by unfold Positive; decide, ?_⟩
        simp
        rw [toPSL_true_two]
        simp [C, QuotientGroup.mk_mul]
  | @append i j k l u hjk v hu hv =>
    obtain ⟨M, hM, hM_eq⟩ := hu
    obtain ⟨N, hN, hN_eq⟩ := hv
    refine ⟨M * N, hM.mul hN, ?_⟩
    have join : (if j then B else 1) * (if k then 1 else B) = 1 := by
      cases j <;> cases k <;> first | contradiction | simp [B_mul_B]
    rw [NeWord.append_prod, map_mul, QuotientGroup.mk_mul, ← hM_eq, ← hN_eq]
    simp only [mul_assoc]
    rw [← mul_assoc (if j then B else 1), join, one_mul]

lemma offDiag_zero {M : SL(2, ℤ)} (h : (M : PSL(2, ℤ)) = 1) :
    M 0 1 = 0 ∧ M 1 0 = 0 := by
  obtain ⟨r, _, hr⟩ := mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp h)
  rw [← hr]
  simp [Matrix.intCast_apply]

lemma word_ne_one {i j} (w : NeWord Cyc i j) : lift toPSL w.prod ≠ 1 := by
  intro hw
  obtain ⟨M, ⟨ha, _, _, _, h⟩, heq⟩ := word_positive w
  have hB : (M : PSL(2, ℤ)) ≠ B := by
    intro hm
    have hz := (offDiag_zero (M := M * S) (by rw [QuotientGroup.mk_mul, hm, B_mul_B])).1
    simp [Matrix.mul_apply, Fin.sum_univ_two, coe_S] at hz
    exact ha.ne' hz
  cases i <;> cases j <;> simp [hw, B_mul_B] at heq
  all_goals first
    | exact hB heq.symm
    | obtain ⟨hn, hn'⟩ := offDiag_zero heq.symm
      simp [hn, hn'] at h

theorem lift_toPSL_injective : Function.Injective (lift toPSL) := by
  classical
  apply (injective_iff_map_eq_one (lift toPSL)).mpr
  rw [Word.equiv.forall_congr_left]
  intro w hw
  by_cases h : w = Word.empty
  · subst w; exact Word.prod_empty
  obtain ⟨i, j, v, rfl⟩ := NeWord.of_word w h
  exact (word_ne_one v hw).elim

end ModularGroup.Positivity

/-- The modular group is a free product, by positivity of products of shears. -/
theorem ModularGroupFreeProduct_Positivity : ModularGroupFreeProduct := by
  open ModularGroup in
    exact ⟨(MulEquiv.ofBijective _ ⟨Positivity.lift_toPSL_injective,
      lift_toPSL_surjective⟩).symm.trans boolEquivCoprod⟩
