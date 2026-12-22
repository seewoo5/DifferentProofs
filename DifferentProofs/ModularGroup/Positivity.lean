module

public import DifferentProofs.ModularGroup.Basic
import Mathlib.Tactic.Positivity

/-!
# The modular group is a free product by positivity

We adapt the second proof in B. Sury's
[Free groups - basics](https://www.isibang.ac.in/~sury/aisiit.pdf#page=20)
(AIS, IIT Bombay, May 2010, pp. 19–20). Sury takes the order-three generator to be the
image of `S T`. With our choice `C = T S`, the two shears are `C B` and `C⁻¹ B`.

Complete each letter from the order-three factor to a shear by appending `B`, and cancel
each letter from the order-two factor by prepending `B`. At a reduced concatenation the
two inserted factors at the join multiply to one, so only the endpoints matter.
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
